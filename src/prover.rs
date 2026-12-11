//! Key generation, proving and verification for chains of state transitions.
//!
//! This is the Rust counterpart of Coda's `prover.ml`: [`Prover::extend`] is
//! `extend_blockchain`, which runs `Tick.prove` on the step circuit and then
//! `Tock.prove` on the wrap circuit, and [`Verifier::verify`] is
//! `Tock.verify` against the wrap key and the state's instance.

use crate::{
    cycle::{tick_to_tock, Tick, TickFr, Tock, TockFr},
    error::Error,
    groth16::{self, Proof, ProvingKey, VerifyingKey},
    machine::StateMachine,
    step::{self, StepCircuit},
    wrap::WrapCircuit,
};
use ark_ec::{pairing::Pairing, AffineRepr};
use ark_ff::Zero;
use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystem};
use ark_serialize::{
    CanonicalDeserialize, CanonicalSerialize, Compress, SerializationError, Validate,
};
use ark_std::rand::{CryptoRng, RngCore};
use std::io::{Read, Write};

/// A state together with a proof that it was reached from genesis.
///
/// The genesis state needs no proof. Every other state carries a wrap proof:
/// three group elements, 190 bytes compressed, however long the chain.
#[derive(Clone, Debug, PartialEq)]
pub struct Chain<S> {
    /// The current state.
    pub state: S,
    /// Wrap proof for `state`; `None` only at genesis.
    pub proof: Option<Proof<Tock>>,
}

impl<S: CanonicalSerialize + CanonicalDeserialize> Chain<S> {
    /// Encodes the state and proof (compressed points).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.state
            .serialize_compressed(&mut out)
            .expect("writing to a Vec cannot fail");
        self.proof
            .serialize_compressed(&mut out)
            .expect("writing to a Vec cannot fail");
        out
    }

    /// Decodes [`Chain::to_bytes`] output, checking that every point is in its
    /// prime-order subgroup.
    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        let state = S::deserialize_compressed(&mut bytes)?;
        let proof = Option::<Proof<Tock>>::deserialize_compressed(&mut bytes)?;
        if !bytes.is_empty() {
            return Err(Error::Serialization(SerializationError::InvalidData));
        }
        Ok(Self { state, proof })
    }
}

/// Header of key files written by [`Prover::write_keys`].
const KEYS_MAGIC: &[u8; 8] = b"rg16key1";

/// Size in bytes of a compressed wrap proof.
pub fn proof_size() -> usize {
    placeholder_proof::<Tock>().serialized_size(Compress::Yes)
}

/// Proving keys for a state machine, and the means to extend chains.
pub struct Prover<M: StateMachine> {
    machine: M,
    step_pk: ProvingKey<Tick>,
    step_vk: VerifyingKey<Tick>,
    wrap_pk: ProvingKey<Tock>,
    wrap_vk: VerifyingKey<Tock>,
    wrap_vk_digest: TickFr,
}

impl<M: StateMachine> Prover<M> {
    /// Generates step and wrap keys for `machine`.
    ///
    /// The step keys come first: the wrap circuit embeds the step verifying
    /// key, while the step circuit takes the wrap verifying key as a witness.
    pub fn setup<R: RngCore + CryptoRng>(machine: M, rng: &mut R) -> Result<Self, Error> {
        let placeholder_vk = placeholder_wrap_vk();
        let step = StepCircuit {
            machine: &machine,
            wrap_vk: &placeholder_vk,
            prev_state: machine.genesis(),
            prev_proof: placeholder_proof(),
            block: machine.blank_block(),
            instance: TickFr::zero(),
        };
        let (step_pk, step_vk) = groth16::setup::<Tick, _, _>(step, rng)?;

        let wrap = WrapCircuit {
            step_vk: &step_vk,
            step_proof: placeholder_proof(),
            input: TockFr::zero(),
        };
        let (wrap_pk, wrap_vk) = groth16::setup::<Tock, _, _>(wrap, rng)?;

        let wrap_vk_digest = step::vk_digest(&wrap_vk);
        Ok(Self {
            machine,
            step_pk,
            step_vk,
            wrap_pk,
            wrap_vk,
            wrap_vk_digest,
        })
    }

    /// The state machine.
    pub fn machine(&self) -> &M {
        &self.machine
    }

    /// The step verifying key (on Tick).
    pub fn step_vk(&self) -> &VerifyingKey<Tick> {
        &self.step_vk
    }

    /// The wrap verifying key (on Tock): all a verifier needs.
    pub fn wrap_vk(&self) -> &VerifyingKey<Tock> {
        &self.wrap_vk
    }

    /// A verifier for chains this prover produces.
    pub fn verifier(&self) -> Verifier<M>
    where
        M: Clone,
    {
        Verifier::new(self.machine.clone(), self.wrap_vk.clone())
    }

    /// The chain at genesis.
    pub fn genesis(&self) -> Chain<M::State> {
        Chain {
            state: self.machine.genesis(),
            proof: None,
        }
    }

    /// Extends `chain` by `block`, producing a step proof and wrapping it.
    ///
    /// Fails with [`Error::InvalidBlock`] if the block is not a valid
    /// transition, [`Error::InvalidProof`] if `chain`'s proof does not verify,
    /// and [`Error::MissingProof`] if `chain` has no proof but is not at
    /// genesis.
    pub fn extend<R: RngCore + CryptoRng>(
        &self,
        chain: &Chain<M::State>,
        block: &M::Block,
        rng: &mut R,
    ) -> Result<Chain<M::State>, Error> {
        let (step, next) = self.step_circuit(chain, block)?;
        let instance = step.instance;
        let step_proof = groth16::prove(&self.step_pk, step, rng)?;
        debug_assert!(groth16::verify(&self.step_vk, &[instance], &step_proof));

        let wrap = WrapCircuit {
            step_vk: &self.step_vk,
            step_proof,
            input: tick_to_tock(instance),
        };
        let proof = groth16::prove(&self.wrap_pk, wrap, rng)?;
        Ok(Chain {
            state: next,
            proof: Some(proof),
        })
    }

    /// Checks the step circuit for extending `chain` by `block` without
    /// proving anything (Coda's `Check` proof level), and returns the path of
    /// the first unsatisfied constraint, if any.
    ///
    /// After the native checks [`Prover::extend`] also makes, the circuit
    /// should always be satisfied. If it is not, the state machine's
    /// [`apply`](StateMachine::apply) and [`apply_var`](StateMachine::apply_var)
    /// disagree, and the returned path points at where.
    pub fn check_step(
        &self,
        chain: &Chain<M::State>,
        block: &M::Block,
    ) -> Result<Option<String>, Error> {
        let (step, _) = self.step_circuit(chain, block)?;
        unsatisfied(step)
    }

    /// Writes the proving and verifying keys, uncompressed, after a header
    /// that identifies the state machine by its encoded genesis state.
    pub fn write_keys<W: Write>(&self, mut w: W) -> Result<(), Error> {
        w.write_all(KEYS_MAGIC).map_err(SerializationError::from)?;
        self.machine
            .encode(&self.machine.genesis())
            .serialize_uncompressed(&mut w)?;
        self.step_pk.serialize_uncompressed(&mut w)?;
        self.step_vk.serialize_uncompressed(&mut w)?;
        self.wrap_pk.serialize_uncompressed(&mut w)?;
        self.wrap_vk.serialize_uncompressed(&mut w)?;
        Ok(())
    }

    /// Reads keys written by [`Prover::write_keys`].
    ///
    /// Fails with [`Error::KeyMismatch`] if the keys were generated for a
    /// state machine with a different genesis state. Points are not
    /// re-validated, so only read keys from a trusted source.
    pub fn read_keys<Rd: Read>(machine: M, mut r: Rd) -> Result<Self, Error> {
        let mut magic = [0u8; KEYS_MAGIC.len()];
        r.read_exact(&mut magic).map_err(SerializationError::from)?;
        if &magic != KEYS_MAGIC {
            return Err(Error::Serialization(SerializationError::InvalidData));
        }
        let genesis = Vec::<TickFr>::deserialize_uncompressed(&mut r)?;
        if genesis != machine.encode(&machine.genesis()) {
            return Err(Error::KeyMismatch);
        }
        let (c, v) = (Compress::No, Validate::No);
        let step_pk = ProvingKey::<Tick>::deserialize_with_mode(&mut r, c, v)?;
        let step_vk = VerifyingKey::<Tick>::deserialize_with_mode(&mut r, c, v)?;
        let wrap_pk = ProvingKey::<Tock>::deserialize_with_mode(&mut r, c, v)?;
        let wrap_vk = VerifyingKey::<Tock>::deserialize_with_mode(&mut r, c, v)?;
        let wrap_vk_digest = step::vk_digest(&wrap_vk);
        Ok(Self {
            machine,
            step_pk,
            step_vk,
            wrap_pk,
            wrap_vk,
            wrap_vk_digest,
        })
    }

    /// Builds the step circuit for extending `chain` by `block`, after
    /// checking natively that the chain verifies and the block applies, so
    /// that no time is spent proving an unsatisfiable circuit.
    fn step_circuit<'a>(
        &'a self,
        chain: &Chain<M::State>,
        block: &M::Block,
    ) -> Result<(StepCircuit<'a, M>, M::State), Error> {
        let prev_proof = match &chain.proof {
            Some(proof) => {
                let prev = step::instance(self.wrap_vk_digest, &self.machine.encode(&chain.state));
                if !groth16::verify(&self.wrap_vk, &[tick_to_tock(prev)], proof) {
                    return Err(Error::InvalidProof);
                }
                proof.clone()
            }
            None if chain.state == self.machine.genesis() => placeholder_proof(),
            None => return Err(Error::MissingProof),
        };
        let next = self.machine.apply(&chain.state, block)?;
        let instance = step::instance(self.wrap_vk_digest, &self.machine.encode(&next));
        let circuit = StepCircuit {
            machine: &self.machine,
            wrap_vk: &self.wrap_vk,
            prev_state: chain.state.clone(),
            prev_proof,
            block: block.clone(),
            instance,
        };
        Ok((circuit, next))
    }
}

/// Checks chains against a wrap verifying key.
#[derive(Clone, Debug)]
pub struct Verifier<M> {
    machine: M,
    wrap_vk: VerifyingKey<Tock>,
    wrap_vk_digest: TickFr,
}

impl<M: StateMachine> Verifier<M> {
    /// A verifier for `machine` with the given wrap verifying key.
    pub fn new(machine: M, wrap_vk: VerifyingKey<Tock>) -> Self {
        let wrap_vk_digest = step::vk_digest(&wrap_vk);
        Self {
            machine,
            wrap_vk,
            wrap_vk_digest,
        }
    }

    /// The wrap verifying key.
    pub fn wrap_vk(&self) -> &VerifyingKey<Tock> {
        &self.wrap_vk
    }

    /// Accepts `chain` if its proof shows its state was reached from genesis
    /// by valid transitions. Costs one hash and one pairing-product check.
    pub fn verify(&self, chain: &Chain<M::State>) -> Result<(), Error> {
        let Some(proof) = &chain.proof else {
            return if chain.state == self.machine.genesis() {
                Ok(())
            } else {
                Err(Error::MissingProof)
            };
        };
        let instance = step::instance(self.wrap_vk_digest, &self.machine.encode(&chain.state));
        if groth16::verify(&self.wrap_vk, &[tick_to_tock(instance)], proof) {
            Ok(())
        } else {
            Err(Error::InvalidProof)
        }
    }
}

/// Synthesises `circuit` with its witness and returns the first unsatisfied
/// constraint, if any.
pub fn unsatisfied<F: ark_ff::PrimeField, C: ConstraintSynthesizer<F>>(
    circuit: C,
) -> Result<Option<String>, Error> {
    let cs = ConstraintSystem::<F>::new_ref();
    circuit.generate_constraints(cs.clone())?;
    Ok(cs.which_is_unsatisfied()?)
}

/// A proof made of generators: well-formed but proving nothing. Fills the
/// previous-proof slot in the base case and during key generation.
pub(crate) fn placeholder_proof<E: Pairing>() -> Proof<E> {
    Proof {
        a: E::G1Affine::generator(),
        b: E::G2Affine::generator(),
        c: E::G1Affine::generator(),
    }
}

/// A wrap key with the right shape (one public input), used only to lay out
/// the step circuit during key generation.
fn placeholder_wrap_vk() -> VerifyingKey<Tock> {
    let g1 = <Tock as Pairing>::G1Affine::generator();
    let g2 = <Tock as Pairing>::G2Affine::generator();
    VerifyingKey {
        alpha_beta: Tock::pairing(g1, g2),
        delta_g2: g2,
        query: vec![g1, g1],
    }
}
