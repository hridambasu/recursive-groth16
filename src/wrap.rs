//! The wrap circuit, over [`TockFr`] and proven on [`Tock`](crate::Tock).
//!
//! Public input: the step instance `x`, re-encoded as the [`TockFr`] element
//! with the same integer value (see [`tick_to_tock`](crate::cycle::tick_to_tock)).
//!
//! Witness: a step proof.
//!
//! The circuit enforces that the input is below the Tick modulus, so it is
//! the canonical encoding of a Tick scalar, and that the step proof verifies
//! for it under the step verifying key, which is a constant of the circuit.
//!
//! Wrapping moves the statement back to the curve whose proofs the step
//! circuit can verify. A wrap proof for `x` is what the next step consumes,
//! and what a verifier checks. Coda's `prover.ml` does the same with
//! `Tock.prove ... Wrap.main` after every `Tick.prove`.

use crate::{
    cycle::{Tick, TickFr, TockFr},
    groth16::{
        constraints::{self as gadget, ProofVar, VerifyingKeyVar},
        Proof, VerifyingKey,
    },
};
use ark_ff::{Field, PrimeField};
use ark_r1cs_std::{
    alloc::AllocVar, boolean::Boolean, convert::ToBitsGadget, eq::EqGadget, fields::fp::FpVar,
};
use ark_relations::{
    gr1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError},
    ns,
};

/// Wraps a step proof. See the [module documentation](self).
pub struct WrapCircuit<'a> {
    /// The step verifying key, embedded as a constant.
    pub step_vk: &'a VerifyingKey<Tick>,
    /// The step proof being wrapped.
    pub step_proof: Proof<Tick>,
    /// The public input: the step instance, as a Tock scalar.
    pub input: TockFr,
}

impl ConstraintSynthesizer<TockFr> for WrapCircuit<'_> {
    fn generate_constraints(self, cs: ConstraintSystemRef<TockFr>) -> Result<(), SynthesisError> {
        let input = FpVar::new_input(ns!(cs, "input"), || Ok(self.input))?;
        let bits = input.to_bits_le()?;
        let tick_max = (-TickFr::ONE).into_bigint();
        let open_run = Boolean::enforce_smaller_or_equal_than_le(&bits, tick_max)?;
        // r_tick - 1 is even, so the comparison ends on a zero bit and leaves
        // no run of ones for the caller to handle.
        assert!(open_run.is_empty());

        let step_vk = VerifyingKeyVar::<Tick>::new_constant(cs.clone(), self.step_vk)?;
        let step_proof =
            ProofVar::<Tick>::new_witness(ns!(cs, "step_proof"), || Ok(&self.step_proof))?;
        gadget::verify(&step_vk, &[bits], &step_proof)?.enforce_equal(&Boolean::TRUE)
    }
}
