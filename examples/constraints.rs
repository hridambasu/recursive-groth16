//! Prints the size of the step and wrap circuits and of their main parts.
//!
//! ```text
//! cargo run --release --example constraints
//! ```

use ark_ec::{pairing::Pairing, AffineRepr};
use ark_ff::{Field, PrimeField};
use ark_r1cs_std::{alloc::AllocVar, boolean::Boolean, fields::fp::FpVar};
use ark_relations::gr1cs::{
    ConstraintSynthesizer, ConstraintSystem, ConstraintSystemRef, SynthesisError, SynthesisMode,
};
use recursive_groth16::{
    groth16::{
        constraints::{verify, ProofVar, RecursionCurve, VerifyingKeyVar},
        ConstraintF, Proof, VerifyingKey,
    },
    hash::{hash_var, Domain},
    step::StepCircuit,
    wrap::WrapCircuit,
    PowChain, StateMachine, Tick, TickFr, Tock, TockFr,
};

/// Counts the constraints `f` generates, without computing a witness.
fn count<F: PrimeField>(
    f: impl FnOnce(ConstraintSystemRef<F>) -> Result<(), SynthesisError>,
) -> usize {
    let cs = ConstraintSystem::<F>::new_ref();
    cs.set_mode(SynthesisMode::Setup);
    f(cs.clone()).expect("synthesis");
    cs.finalize();
    cs.num_constraints()
}

fn placeholder_vk<E: Pairing>() -> VerifyingKey<E> {
    let (g1, g2) = (E::G1Affine::generator(), E::G2Affine::generator());
    VerifyingKey {
        alpha_beta: E::pairing(g1, g2),
        delta_g2: g2,
        query: vec![g1, g1],
    }
}

fn placeholder_proof<E: Pairing>() -> Proof<E> {
    Proof {
        a: E::G1Affine::generator(),
        b: E::G2Affine::generator(),
        c: E::G1Affine::generator(),
    }
}

/// Size of the verifier gadget, with the key as a witness or a constant.
fn verifier<E: RecursionCurve>(witness_key: bool) -> usize {
    count::<ConstraintF<E>>(|cs| {
        let vk = placeholder_vk::<E>();
        let vk = if witness_key {
            VerifyingKeyVar::<E>::new_witness(cs.clone(), || Ok(&vk))?
        } else {
            VerifyingKeyVar::<E>::new_constant(cs.clone(), &vk)?
        };
        let proof = ProofVar::<E>::new_witness(cs.clone(), || Ok(placeholder_proof::<E>()))?;
        let bits = (0..E::ScalarField::MODULUS_BIT_SIZE)
            .map(|_| Boolean::new_witness(cs.clone(), || Ok(false)))
            .collect::<Result<Vec<_>, _>>()?;
        verify(&vk, &[bits], &proof).map(|_| ())
    })
}

/// Size of the checked allocation of one proof (A, B, C).
fn proof_allocation<E: RecursionCurve>() -> usize {
    count::<ConstraintF<E>>(|cs| {
        ProofVar::<E>::new_witness(cs, || Ok(placeholder_proof::<E>())).map(|_| ())
    })
}

fn main() {
    let machine = PowChain::new(16);
    let wrap_vk = placeholder_vk::<Tock>();
    let step = count::<TickFr>(|cs| {
        StepCircuit {
            machine: &machine,
            wrap_vk: &wrap_vk,
            prev_state: machine.genesis(),
            prev_proof: placeholder_proof(),
            block: machine.blank_block(),
            instance: TickFr::ONE,
        }
        .generate_constraints(cs)
    });
    let step_vk = placeholder_vk::<Tick>();
    let wrap = count::<TockFr>(|cs| {
        WrapCircuit {
            step_vk: &step_vk,
            step_proof: placeholder_proof(),
            input: TockFr::ONE,
        }
        .generate_constraints(cs)
    });
    let poseidon = count::<TickFr>(|cs| {
        let xs = (0..4)
            .map(|_| FpVar::new_witness(cs.clone(), || Ok(TickFr::ONE)))
            .collect::<Result<Vec<_>, _>>()?;
        hash_var(Domain::Instance, &xs).map(|_| ())
    });
    let transition = count::<TickFr>(|cs| {
        let prev = (0..2)
            .map(|_| FpVar::new_witness(cs.clone(), || Ok(TickFr::ONE)))
            .collect::<Result<Vec<_>, _>>()?;
        machine
            .apply_var(cs, &prev, &machine.blank_block())
            .map(|_| ())
    });

    println!("step circuit (over Tick Fr, proven on MNT4-298)      {step:>8}");
    println!(
        "  verifier for Tock proofs, key as witness           {:>8}",
        verifier::<Tock>(true)
    );
    println!(
        "    of which: checked allocation of (A, B, C)        {:>8}",
        proof_allocation::<Tock>()
    );
    println!("  PoW transition (one Poseidon + target check)       {transition:>8}");
    println!("  Poseidon, 4 inputs + tag                           {poseidon:>8}");
    println!("wrap circuit (over Tock Fr, proven on MNT6-298)      {wrap:>8}");
    println!(
        "  verifier for Tick proofs, key as constant          {:>8}",
        verifier::<Tick>(false)
    );
    println!(
        "    of which: checked allocation of (A, B, C)        {:>8}",
        proof_allocation::<Tick>()
    );
}
