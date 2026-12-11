//! Groth16 with `γ = 1` ("gammaless" Groth16), natively and in-circuit.
//!
//! A Groth16 verifier checks
//!
//! ```text
//! e(A, B) = e(α, β) · e(Σ xᵢ·Lᵢ, [γ]₂) · e(C, [δ]₂)
//! ```
//!
//! where the `Lᵢ` are the verifying key's input commitments. Setting `γ = 1`
//! turns `[γ]₂` into the fixed G2 generator. Inside a circuit that verifies
//! another proof this matters: the generator is a constant, so its Miller-loop
//! line coefficients are constants too, and the key shrinks to
//! `(e(α, β), [δ]₂, L₀..Lₙ)`. Coda's recursive verifier used exactly this
//! variant; see `docs/DESIGN.md` for why it stays sound here.
//!
//! Key generation and proving reuse `ark-groth16` with `γ` fixed to one and
//! the standard generators. Verification is implemented here, natively in
//! [`verify`] and in-circuit in [`constraints::verify`].

pub mod constraints;

use ark_ec::{
    pairing::{Pairing, PairingOutput},
    AffineRepr, CurveGroup, PrimeGroup, VariableBaseMSM,
};
use ark_ff::{Field, One, ToConstraintField, UniformRand};
use ark_groth16::Groth16;
use ark_relations::gr1cs::{ConstraintSynthesizer, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Valid};
use ark_std::rand::{CryptoRng, RngCore};

/// A Groth16 proof `(A, B, C)`.
pub type Proof<E> = ark_groth16::Proof<E>;

/// A Groth16 proving key generated with `γ = 1`.
pub type ProvingKey<E> = ark_groth16::ProvingKey<E>;

/// The prime subfield of `E`'s base field: the field that circuits verifying
/// `E`-proofs are written over.
pub type ConstraintF<E> = <<E as Pairing>::BaseField as Field>::BasePrimeField;

/// Verifying key of gammaless Groth16.
#[derive(Clone, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct VerifyingKey<E: Pairing> {
    /// `e(α, β)`, precomputed.
    pub alpha_beta: PairingOutput<E>,
    /// `[δ]₂`.
    pub delta_g2: E::G2Affine,
    /// `Lᵢ = [β·uᵢ(τ) + α·vᵢ(τ) + wᵢ(τ)]₁` for the constant `1` and every
    /// public input, in order. (Standard Groth16 divides these by `γ`.)
    pub query: Vec<E::G1Affine>,
}

impl<E: Pairing> VerifyingKey<E> {
    /// Number of public inputs the key expects.
    pub fn num_inputs(&self) -> usize {
        self.query.len() - 1
    }

    /// Encodes the key as elements of the field circuits over `E`'s base field
    /// work in: `(x, y, is_infinity)` for every `Lᵢ`, then for `[δ]₂`, then the
    /// coordinates of `e(α, β)`. [`constraints::VerifyingKeyVar::to_field_elements`]
    /// produces the same sequence in-circuit, which lets a circuit commit to a
    /// key it receives as a witness.
    pub fn to_field_elements(&self) -> Vec<ConstraintF<E>>
    where
        E::G1Affine: ToConstraintField<ConstraintF<E>>,
        E::G2Affine: ToConstraintField<ConstraintF<E>>,
        E::TargetField: ToConstraintField<ConstraintF<E>>,
    {
        let mut out = Vec::new();
        for l in &self.query {
            out.extend(l.to_field_elements().expect("points encode"));
        }
        out.extend(self.delta_g2.to_field_elements().expect("points encode"));
        out.extend(
            self.alpha_beta
                .0
                .to_field_elements()
                .expect("field elements encode"),
        );
        out
    }
}

/// Generates keys for `circuit` with `γ = 1` and the standard generators.
pub fn setup<E, C, R>(
    circuit: C,
    rng: &mut R,
) -> Result<(ProvingKey<E>, VerifyingKey<E>), SynthesisError>
where
    E: Pairing,
    C: ConstraintSynthesizer<E::ScalarField>,
    R: RngCore + CryptoRng,
{
    let alpha = E::ScalarField::rand(rng);
    let beta = E::ScalarField::rand(rng);
    let delta = E::ScalarField::rand(rng);
    let pk = Groth16::<E>::generate_parameters_with_qap(
        circuit,
        alpha,
        beta,
        E::ScalarField::one(),
        delta,
        E::G1::generator(),
        E::G2::generator(),
        rng,
    )?;
    debug_assert_eq!(pk.vk.gamma_g2, E::G2Affine::generator());
    let vk = VerifyingKey {
        alpha_beta: E::pairing(pk.vk.alpha_g1, pk.vk.beta_g2),
        delta_g2: pk.vk.delta_g2,
        query: pk.vk.gamma_abc_g1.clone(),
    };
    Ok((pk, vk))
}

/// Proves `circuit` under `pk`.
pub fn prove<E, C, R>(
    pk: &ProvingKey<E>,
    circuit: C,
    rng: &mut R,
) -> Result<Proof<E>, SynthesisError>
where
    E: Pairing,
    C: ConstraintSynthesizer<E::ScalarField>,
    R: RngCore + CryptoRng,
{
    Groth16::<E>::create_random_proof_with_reduction(circuit, pk, rng)
}

/// Verifies `proof` for the public `inputs`.
///
/// Returns `false` for a wrong number of inputs, or if a proof element is not
/// a point of the prime-order subgroup.
pub fn verify<E: Pairing>(
    vk: &VerifyingKey<E>,
    inputs: &[E::ScalarField],
    proof: &Proof<E>,
) -> bool {
    if inputs.len() != vk.num_inputs() {
        return false;
    }
    if proof.a.check().is_err() || proof.b.check().is_err() || proof.c.check().is_err() {
        return false;
    }
    let acc = vk.query[0].into_group() + E::G1::msm_unchecked(&vk.query[1..], inputs);
    let ml = E::multi_miller_loop(
        [
            proof.a,
            (-acc).into_affine(),
            (-proof.c.into_group()).into_affine(),
        ],
        [proof.b, E::G2Affine::generator(), vk.delta_g2],
    );
    E::final_exponentiation(ml).is_some_and(|out| out == vk.alpha_beta)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cycle::{Tick, Tock};
    use ark_r1cs_std::{alloc::AllocVar, eq::EqGadget, fields::fp::FpVar};
    use ark_relations::gr1cs::ConstraintSystemRef;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// `x = a · b` with `x` public.
    #[derive(Clone)]
    struct Product<F> {
        a: F,
        b: F,
    }

    impl<F: ark_ff::PrimeField> ConstraintSynthesizer<F> for Product<F> {
        fn generate_constraints(self, cs: ConstraintSystemRef<F>) -> Result<(), SynthesisError> {
            let x = FpVar::new_input(cs.clone(), || Ok(self.a * self.b))?;
            let a = FpVar::new_witness(cs.clone(), || Ok(self.a))?;
            let b = FpVar::new_witness(cs, || Ok(self.b))?;
            (a * b).enforce_equal(&x)
        }
    }

    fn roundtrip<E: Pairing>() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        let (a, b) = (E::ScalarField::from(6u64), E::ScalarField::from(7u64));
        let (pk, vk) = setup::<E, _, _>(Product { a, b }, &mut rng).unwrap();
        assert_eq!(pk.vk.gamma_g2, E::G2Affine::generator());

        let proof = prove(&pk, Product { a, b }, &mut rng).unwrap();
        let x = a * b;
        assert!(verify(&vk, &[x], &proof));
        // The standard verifier agrees, since [γ]₂ is just the generator.
        assert!(Groth16::<E>::verify_proof(
            &ark_groth16::prepare_verifying_key(&pk.vk),
            &proof,
            &[x]
        )
        .unwrap());

        assert!(!verify(&vk, &[x + E::ScalarField::one()], &proof));
        assert!(!verify(&vk, &[], &proof));
        let mut forged = proof.clone();
        forged.c = (forged.c + E::G1Affine::generator()).into_affine();
        assert!(!verify(&vk, &[x], &forged));
    }

    #[test]
    fn tick_roundtrip() {
        roundtrip::<Tick>();
    }

    #[test]
    fn tock_roundtrip() {
        roundtrip::<Tock>();
    }

    #[test]
    fn keys_serialize() {
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        let c = Product {
            a: crate::TockFr::from(3u64),
            b: crate::TockFr::from(5u64),
        };
        let (_, vk) = setup::<Tock, _, _>(c, &mut rng).unwrap();
        let mut bytes = Vec::new();
        vk.serialize_compressed(&mut bytes).unwrap();
        assert_eq!(
            VerifyingKey::<Tock>::deserialize_compressed(&*bytes).unwrap(),
            vk
        );
    }
}
