//! The in-circuit gammaless Groth16 verifier, in both directions of the cycle.

mod common;

use ark_ec::{
    pairing::Pairing,
    short_weierstrass::{Affine, SWCurveConfig},
    AffineRepr, CurveGroup,
};
use ark_ff::{AdditiveGroup, Field, UniformRand};
use ark_r1cs_std::{alloc::AllocVar, GR1CSVar};
use ark_relations::gr1cs::{ConstraintSystem, SynthesisError};
use common::{bits_of, generator_proof, rng, Echo};
use recursive_groth16::{
    groth16::{
        self,
        constraints::{verify, ProofVar, RecursionCurve, VerifyingKeyVar},
        ConstraintF, Proof, VerifyingKey,
    },
    hash::{hash, hash_var, Domain},
    Tick, TickFr, Tock,
};

/// Runs the gadget on `(vk, input, proof)` in a fresh circuit and returns
/// `Some(result)` if the constraints are satisfied, `None` if they are not.
fn run<E: RecursionCurve>(
    vk: &VerifyingKey<E>,
    input: E::ScalarField,
    proof: &Proof<E>,
    constant_key: bool,
) -> Option<bool> {
    let cs = ConstraintSystem::<ConstraintF<E>>::new_ref();
    let vk = if constant_key {
        VerifyingKeyVar::<E>::new_constant(cs.clone(), vk)
    } else {
        VerifyingKeyVar::<E>::new_witness(cs.clone(), || Ok(vk))
    }
    .unwrap();
    let proof = ProofVar::<E>::new_witness(cs.clone(), || Ok(proof)).unwrap();
    let ok = verify(&vk, &[bits_of(cs.clone(), input)], &proof).unwrap();
    cs.is_satisfied().unwrap().then(|| ok.value().unwrap())
}

fn keys_and_proof<E: Pairing>(seed: u64) -> (VerifyingKey<E>, E::ScalarField, Proof<E>) {
    let mut rng = rng(seed);
    let (pk, vk) = groth16::setup::<E, _, _>(Echo(E::ScalarField::ONE), &mut rng).unwrap();
    let x = E::ScalarField::rand(&mut rng);
    let proof = groth16::prove(&pk, Echo(x), &mut rng).unwrap();
    assert!(groth16::verify(&vk, &[x], &proof));
    (vk, x, proof)
}

/// A point on G2's curve that is not in the prime-order subgroup.
fn g2_point_outside_subgroup<P: SWCurveConfig>(seed: u64) -> Affine<P> {
    let mut rng = rng(seed);
    loop {
        let x = P::BaseField::rand(&mut rng);
        if let Some(p) = Affine::<P>::get_point_from_x_unchecked(x, false) {
            if !p.is_in_correct_subgroup_assuming_on_curve() {
                return p;
            }
        }
    }
}

fn honest_and_dishonest<E: RecursionCurve>(constant_key: bool, seed: u64) {
    let (vk, x, proof) = keys_and_proof::<E>(seed);
    assert_eq!(run(&vk, x, &proof, constant_key), Some(true));

    // Wrong input: the constraints hold and the gadget answers `false`.
    assert_eq!(
        run(&vk, x + E::ScalarField::ONE, &proof, constant_key),
        Some(false)
    );

    // Tampered proof elements.
    let mut bad = proof.clone();
    bad.c = (bad.c + E::G1Affine::generator()).into_affine();
    assert_eq!(run(&vk, x, &bad, constant_key), Some(false));
    let mut bad = proof.clone();
    bad.a = (bad.a.into_group().double()).into_affine();
    assert_eq!(run(&vk, x, &bad, constant_key), Some(false));

    // A well-formed proof of nothing.
    assert_eq!(
        run(&vk, x, &generator_proof::<E>(), constant_key),
        Some(false)
    );
}

#[test]
fn verifies_tock_proofs_over_tick_fr() {
    honest_and_dishonest::<Tock>(false, 10);
}

#[test]
fn verifies_tick_proofs_over_tock_fr() {
    honest_and_dishonest::<Tick>(true, 11);
}

#[test]
fn constant_and_witness_keys_agree() {
    let (vk, x, proof) = keys_and_proof::<Tock>(12);
    assert_eq!(run(&vk, x, &proof, true), Some(true));
    let (vk, x, proof) = keys_and_proof::<Tick>(13);
    assert_eq!(run(&vk, x, &proof, false), Some(true));
}

fn rejects_b_outside_subgroup<E, P>(seed: u64)
where
    E: RecursionCurve<G2Affine = Affine<P>>,
    P: SWCurveConfig,
{
    let (vk, x, mut proof) = keys_and_proof::<E>(seed);
    proof.b = g2_point_outside_subgroup::<P>(seed);
    assert!(proof.b.is_on_curve());
    // The native verifier refuses it, and the circuit cannot be satisfied.
    assert!(!groth16::verify(&vk, &[x], &proof));
    assert_eq!(run(&vk, x, &proof, false), None);
}

#[test]
fn rejects_tock_b_outside_subgroup() {
    rejects_b_outside_subgroup::<Tock, ark_mnt6_298::g2::Config>(20);
}

#[test]
fn rejects_tick_b_outside_subgroup() {
    rejects_b_outside_subgroup::<Tick, ark_mnt4_298::g2::Config>(21);
}

#[test]
fn rejects_points_off_the_curve() {
    let (vk, x, mut proof) = keys_and_proof::<Tock>(30);
    let (px, py) = proof.a.xy().unwrap();
    proof.a = Affine::new_unchecked(px, py + ark_mnt6_298::Fq::ONE);
    assert_eq!(run(&vk, x, &proof, false), None);
}

#[test]
fn rejects_the_identity() {
    let (vk, _, mut proof) = keys_and_proof::<Tock>(31);
    proof.c = Affine::identity();
    let cs = ConstraintSystem::<TickFr>::new_ref();
    let _ = VerifyingKeyVar::<Tock>::new_witness(cs.clone(), || Ok(&vk)).unwrap();
    assert!(matches!(
        ProofVar::<Tock>::new_witness(cs, || Ok(&proof)),
        Err(SynthesisError::Unsatisfiable)
    ));
}

#[test]
fn key_digest_matches_in_circuit() {
    let (vk, _, _) = keys_and_proof::<Tock>(40);
    let cs = ConstraintSystem::<TickFr>::new_ref();
    let vk_var = VerifyingKeyVar::<Tock>::new_witness(cs.clone(), || Ok(&vk)).unwrap();
    let elements = vk_var.to_field_elements().unwrap();
    assert_eq!(elements.value().unwrap(), vk.to_field_elements());
    assert_eq!(
        hash_var(Domain::VerifyingKey, &elements)
            .unwrap()
            .value()
            .unwrap(),
        hash(Domain::VerifyingKey, &vk.to_field_elements())
    );
    assert!(cs.is_satisfied().unwrap());
    // Two coordinates per G1 point plus a flag, 2·3 + 1 for [δ]₂, 6 for e(α, β).
    assert_eq!(elements.len(), 2 * 3 + 7 + 6);
}
