//! The step and wrap circuits, checked for satisfiability without proving.
//!
//! Each circuit verifies proofs made under the other circuit's key. Those keys
//! are expensive to generate, so these tests use keys of a trivial one-input
//! circuit instead: the step circuit takes the wrap key as a witness, and the
//! wrap circuit takes the step key as a parameter, so any key with one public
//! input fits.

mod common;

use ark_ff::{BigInteger, Field, PrimeField};
use common::{generator_proof, rng, Echo};
use recursive_groth16::{
    groth16::{self, Proof, ProvingKey, VerifyingKey},
    prover::unsatisfied,
    step::{self, StepCircuit},
    tick_to_tock,
    wrap::WrapCircuit,
    PowBlock, PowChain, PowState, StateMachine, Tick, TickFr, Tock, TockFr,
};

struct StandInWrap {
    pk: ProvingKey<Tock>,
    vk: VerifyingKey<Tock>,
    digest: TickFr,
}

impl StandInWrap {
    fn new(seed: u64) -> Self {
        let (pk, vk) = groth16::setup::<Tock, _, _>(Echo(TockFr::ONE), &mut rng(seed)).unwrap();
        let digest = step::vk_digest(&vk);
        Self { pk, vk, digest }
    }

    /// A wrap proof for `state`, as the real wrap circuit would produce.
    fn prove(&self, machine: &PowChain, state: &PowState) -> Proof<Tock> {
        let x = step::instance(self.digest, &machine.encode(state));
        groth16::prove(&self.pk, Echo(tick_to_tock(x)), &mut rng(99)).unwrap()
    }
}

fn step<'a>(
    machine: &'a PowChain,
    wrap: &'a StandInWrap,
    prev_state: PowState,
    prev_proof: Proof<Tock>,
    block: PowBlock,
) -> StepCircuit<'a, PowChain> {
    let next = machine.apply(&prev_state, &block).unwrap();
    StepCircuit {
        machine,
        wrap_vk: &wrap.vk,
        prev_state,
        prev_proof,
        block,
        instance: step::instance(wrap.digest, &machine.encode(&next)),
    }
}

fn satisfied<C: ark_relations::gr1cs::ConstraintSynthesizer<F>, F: PrimeField>(c: C) -> bool {
    unsatisfied(c).unwrap().is_none()
}

#[test]
fn step_base_case() {
    let machine = PowChain::new(6);
    let wrap = StandInWrap::new(1);
    let genesis = machine.genesis();
    let block = machine.mine(&genesis, TickFr::from(1u64));
    assert!(satisfied(step(
        &machine,
        &wrap,
        genesis,
        generator_proof(),
        block
    )));
}

#[test]
fn step_with_previous_proof() {
    let machine = PowChain::new(6);
    let wrap = StandInWrap::new(2);
    let s1 = machine
        .apply(
            &machine.genesis(),
            &machine.mine(&machine.genesis(), TickFr::from(1u64)),
        )
        .unwrap();
    let block = machine.mine(&s1, TickFr::from(2u64));
    assert!(satisfied(step(
        &machine,
        &wrap,
        s1,
        wrap.prove(&machine, &s1),
        block
    )));
}

#[test]
fn step_rejects_a_missing_or_mismatched_previous_proof() {
    let machine = PowChain::new(6);
    let wrap = StandInWrap::new(3);
    let genesis = machine.genesis();
    let s1 = machine
        .apply(&genesis, &machine.mine(&genesis, TickFr::from(1u64)))
        .unwrap();
    let s2 = machine
        .apply(&s1, &machine.mine(&s1, TickFr::from(2u64)))
        .unwrap();
    let block = machine.mine(&s2, TickFr::from(3u64));

    // No proof at all for a non-genesis state.
    assert!(!satisfied(step(
        &machine,
        &wrap,
        s2,
        generator_proof(),
        block
    )));
    // A valid proof, but for a different state.
    assert!(!satisfied(step(
        &machine,
        &wrap,
        s2,
        wrap.prove(&machine, &s1),
        block
    )));
    // A forged state at height 0 that is not the genesis state.
    let fake_genesis = PowState {
        height: 0,
        head: TickFr::from(42u64),
    };
    let block = machine.mine(&fake_genesis, TickFr::from(4u64));
    assert!(!satisfied(step(
        &machine,
        &wrap,
        fake_genesis,
        generator_proof(),
        block
    )));
}

#[test]
fn step_rejects_a_wrong_instance() {
    let machine = PowChain::new(6);
    let wrap = StandInWrap::new(4);
    let genesis = machine.genesis();
    let block = machine.mine(&genesis, TickFr::from(1u64));

    let mut c = step(&machine, &wrap, genesis, generator_proof(), block);
    c.instance += TickFr::ONE;
    assert!(!satisfied(c));

    // The instance must commit to the wrap key actually used.
    let other = StandInWrap::new(5);
    let mut c = step(&machine, &wrap, genesis, generator_proof(), block);
    c.wrap_vk = &other.vk;
    assert!(!satisfied(c));
}

#[test]
fn step_rejects_a_block_below_target() {
    let machine = PowChain::new(10);
    let wrap = StandInWrap::new(6);
    let genesis = machine.genesis();
    let good = machine.mine(&genesis, TickFr::from(1u64));
    let bad = (0..)
        .map(|nonce| PowBlock { nonce, ..good })
        .find(|b| !machine.meets_target(machine.header_hash(&genesis, b)))
        .unwrap();
    let next = PowState {
        height: 1,
        head: machine.header_hash(&genesis, &bad),
    };
    let c = StepCircuit {
        machine: &machine,
        wrap_vk: &wrap.vk,
        prev_state: genesis,
        prev_proof: generator_proof(),
        block: bad,
        instance: step::instance(wrap.digest, &machine.encode(&next)),
    };
    assert!(!satisfied(c));
}

struct StandInStep {
    pk: ProvingKey<Tick>,
    vk: VerifyingKey<Tick>,
}

impl StandInStep {
    fn new(seed: u64) -> Self {
        let (pk, vk) = groth16::setup::<Tick, _, _>(Echo(TickFr::ONE), &mut rng(seed)).unwrap();
        Self { pk, vk }
    }

    fn prove(&self, x: TickFr) -> Proof<Tick> {
        groth16::prove(&self.pk, Echo(x), &mut rng(98)).unwrap()
    }
}

#[test]
fn wrap_accepts_a_valid_step_proof() {
    let s = StandInStep::new(7);
    let x = TickFr::from(123456789u64);
    let c = WrapCircuit {
        step_vk: &s.vk,
        step_proof: s.prove(x),
        input: tick_to_tock(x),
    };
    assert!(satisfied(c));
}

#[test]
fn wrap_rejects_a_wrong_input_or_proof() {
    let s = StandInStep::new(8);
    let x = TickFr::from(5u64);
    let c = WrapCircuit {
        step_vk: &s.vk,
        step_proof: s.prove(x),
        input: tick_to_tock(x + TickFr::ONE),
    };
    assert!(!satisfied(c));
    let c = WrapCircuit {
        step_vk: &s.vk,
        step_proof: generator_proof(),
        input: tick_to_tock(x),
    };
    assert!(!satisfied(c));
}

#[test]
fn wrap_rejects_a_non_canonical_input() {
    // x + r_tick is a valid Tock scalar whose bits reduce to x modulo r_tick,
    // so the step proof for x would verify for it. The range check stops it.
    let s = StandInStep::new(9);
    let x = TickFr::from(5u64);
    let mut shifted = TickFr::MODULUS;
    shifted.add_with_carry(&x.into_bigint());
    let input = TockFr::from_bigint(shifted).expect("x + r_tick is below r_tock");
    let c = WrapCircuit {
        step_vk: &s.vk,
        step_proof: s.prove(x),
        input,
    };
    assert!(!satisfied(c));
}

/// The soundness argument for γ = 1 (docs/DESIGN.md) needs a row of the QAP
/// evaluation domain where every public-input polynomial vanishes. Padding
/// rows are such rows, so check that both circuits leave some.
#[test]
fn both_circuits_leave_padding_rows() {
    use ark_relations::gr1cs::{ConstraintSynthesizer, ConstraintSystem, SynthesisMode};

    fn rows<F: PrimeField>(c: impl ConstraintSynthesizer<F>) -> (usize, usize) {
        let cs = ConstraintSystem::<F>::new_ref();
        cs.set_mode(SynthesisMode::Setup);
        c.generate_constraints(cs.clone()).unwrap();
        cs.finalize();
        let used = cs.num_constraints() + cs.num_instance_variables();
        (used, used.next_power_of_two())
    }

    let machine = PowChain::new(16);
    let wrap = StandInWrap::new(10);
    let genesis = machine.genesis();
    let (used, domain) = rows(StepCircuit {
        machine: &machine,
        wrap_vk: &wrap.vk,
        prev_state: genesis,
        prev_proof: generator_proof(),
        block: machine.blank_block(),
        instance: TickFr::ONE,
    });
    assert!(used < domain, "step circuit fills its domain: {used}");

    let step = StandInStep::new(11);
    let (used, domain) = rows(WrapCircuit {
        step_vk: &step.vk,
        step_proof: generator_proof(),
        input: TockFr::ONE,
    });
    assert!(used < domain, "wrap circuit fills its domain: {used}");
}
