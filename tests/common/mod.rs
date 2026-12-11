//! Helpers shared by the integration tests.
#![allow(dead_code)]

use ark_ec::{pairing::Pairing, AffineRepr};
use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::fp::FpVar};
use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use recursive_groth16::groth16::Proof;

/// Deterministic randomness for reproducible tests.
pub fn rng(seed: u64) -> ChaCha20Rng {
    ChaCha20Rng::seed_from_u64(seed)
}

/// A one-input circuit that accepts any input: `w = x` with `x` public.
/// Its keys stand in for real step or wrap keys when testing the other circuit.
#[derive(Clone, Copy)]
pub struct Echo<F>(pub F);

impl<F: PrimeField> ConstraintSynthesizer<F> for Echo<F> {
    fn generate_constraints(self, cs: ConstraintSystemRef<F>) -> Result<(), SynthesisError> {
        let x = FpVar::new_input(cs.clone(), || Ok(self.0))?;
        let w = FpVar::new_witness(cs, || Ok(self.0))?;
        w.enforce_equal(&x)
    }
}

/// Allocates the little-endian bits of a scalar as witnesses.
pub fn bits_of<S: PrimeField, F: PrimeField>(cs: ConstraintSystemRef<F>, x: S) -> Vec<Boolean<F>> {
    x.into_bigint()
        .to_bits_le()
        .into_iter()
        .take(S::MODULUS_BIT_SIZE as usize)
        .map(|b| Boolean::new_witness(cs.clone(), || Ok(b)).unwrap())
        .collect()
}

/// A proof made of generators, which proves nothing.
pub fn generator_proof<E: Pairing>() -> Proof<E> {
    Proof {
        a: E::G1Affine::generator(),
        b: E::G2Affine::generator(),
        c: E::G1Affine::generator(),
    }
}
