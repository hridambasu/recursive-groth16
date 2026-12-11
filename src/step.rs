//! The step circuit, over [`TickFr`] and proven on [`Tick`](crate::Tick).
//!
//! Public input: the instance `x = H_inst(vk_digest, encode(next_state))`.
//!
//! Witness: the wrap verifying key, the previous state, the previous wrap
//! proof and the block.
//!
//! The circuit enforces:
//!
//! 1. `vk_digest = H_vk(wrap_vk)`, so the instance pins down the wrap key;
//! 2. `next_state = apply(prev_state, block)`;
//! 3. `x = H_inst(vk_digest, encode(next_state))`;
//! 4. either `prev_state` is the genesis state (the base case), or the
//!    previous wrap proof verifies under `wrap_vk` for the instance
//!    `H_inst(vk_digest, encode(prev_state))`.
//!
//! This is `Keys.Step.main` from Coda's `prover.ml`, with the blockchain's
//! consensus and ledger checks replaced by a [`StateMachine`].
//!
//! The wrap key is a witness rather than a constant because it does not exist
//! yet when the step circuit's keys are generated: the wrap circuit embeds the
//! step key, so the step key has to come first. Committing to the wrap key in
//! the public input closes the loop.

use crate::{
    cycle::{TickFr, Tock},
    groth16::{
        constraints::{self as gadget, ProofVar, VerifyingKeyVar},
        Proof, VerifyingKey,
    },
    hash::{hash, hash_var, Domain},
    machine::StateMachine,
};
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    convert::ToBitsGadget,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
};
use ark_relations::{
    gr1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError},
    ns,
};

/// Digest of a wrap verifying key, as committed to by step instances.
pub fn vk_digest(wrap_vk: &VerifyingKey<Tock>) -> TickFr {
    hash(Domain::VerifyingKey, &wrap_vk.to_field_elements())
}

/// The step instance for an encoded state.
pub fn instance(vk_digest: TickFr, encoded_state: &[TickFr]) -> TickFr {
    let mut inputs = vec![vk_digest];
    inputs.extend_from_slice(encoded_state);
    hash(Domain::Instance, &inputs)
}

fn instance_var(
    vk_digest: &FpVar<TickFr>,
    encoded_state: &[FpVar<TickFr>],
) -> Result<FpVar<TickFr>, SynthesisError> {
    let mut inputs = vec![vk_digest.clone()];
    inputs.extend_from_slice(encoded_state);
    hash_var(Domain::Instance, &inputs)
}

/// One step of the chain. See the [module documentation](self).
pub struct StepCircuit<'a, M: StateMachine> {
    /// The state machine.
    pub machine: &'a M,
    /// The wrap verifying key.
    pub wrap_vk: &'a VerifyingKey<Tock>,
    /// The state being extended.
    pub prev_state: M::State,
    /// Wrap proof for `prev_state`; ignored (but still allocated) when
    /// `prev_state` is the genesis state.
    pub prev_proof: Proof<Tock>,
    /// The block applied to `prev_state`.
    pub block: M::Block,
    /// The public input: the instance of the next state.
    pub instance: TickFr,
}

impl<M: StateMachine> ConstraintSynthesizer<TickFr> for StepCircuit<'_, M> {
    fn generate_constraints(self, cs: ConstraintSystemRef<TickFr>) -> Result<(), SynthesisError> {
        let instance = FpVar::new_input(ns!(cs, "instance"), || Ok(self.instance))?;

        let wrap_vk =
            VerifyingKeyVar::<Tock>::new_witness(ns!(cs, "wrap_vk"), || Ok(self.wrap_vk))?;
        let vk_digest = hash_var(Domain::VerifyingKey, &wrap_vk.to_field_elements()?)?;

        let prev = self
            .machine
            .encode(&self.prev_state)
            .into_iter()
            .map(|x| FpVar::new_witness(ns!(cs, "prev_state"), || Ok(x)))
            .collect::<Result<Vec<_>, _>>()?;
        let next = self.machine.apply_var(cs.clone(), &prev, &self.block)?;
        instance_var(&vk_digest, &next)?.enforce_equal(&instance)?;

        let genesis = self.machine.encode(&self.machine.genesis());
        let is_base_case = Boolean::kary_and(
            &prev
                .iter()
                .zip(genesis)
                .map(|(p, g)| p.is_eq(&FpVar::constant(g)))
                .collect::<Result<Vec<_>, _>>()?,
        )?;

        let prev_instance = instance_var(&vk_digest, &prev)?;
        let prev_proof =
            ProofVar::<Tock>::new_witness(ns!(cs, "prev_proof"), || Ok(&self.prev_proof))?;
        // The canonical bits of a Tick scalar are a valid Tock scalar, since
        // the Tick modulus is the smaller one.
        let prev_proof_ok = gadget::verify(&wrap_vk, &[prev_instance.to_bits_le()?], &prev_proof)?;

        (prev_proof_ok | is_base_case).enforce_equal(&Boolean::TRUE)
    }
}
