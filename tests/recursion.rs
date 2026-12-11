//! End-to-end recursion with real step and wrap keys.
//!
//! Key generation takes a few seconds, so all tests share one prover.

mod common;

use common::rng;
use recursive_groth16::{Chain, Error, PowBlock, PowChain, PowState, Prover, TickFr, Verifier};
use std::sync::OnceLock;

const DIFFICULTY: u32 = 4;

fn prover() -> &'static Prover<PowChain> {
    static PROVER: OnceLock<Prover<PowChain>> = OnceLock::new();
    PROVER.get_or_init(|| Prover::setup(PowChain::new(DIFFICULTY), &mut rng(1)).unwrap())
}

/// The chain after `n` blocks, with the chain after each block.
fn chain_of(n: u64) -> Vec<Chain<PowState>> {
    static CHAINS: OnceLock<Vec<Chain<PowState>>> = OnceLock::new();
    let chains = CHAINS.get_or_init(|| {
        let p = prover();
        let mut out = vec![p.genesis()];
        for i in 1..=3u64 {
            let last = out.last().unwrap();
            let block = p.machine().mine(&last.state, TickFr::from(i));
            out.push(p.extend(last, &block, &mut rng(100 + i)).unwrap());
        }
        out
    });
    chains[..=n as usize].to_vec()
}

#[test]
fn every_prefix_of_the_chain_verifies() {
    let verifier = prover().verifier();
    for (height, chain) in chain_of(3).iter().enumerate() {
        assert_eq!(chain.state.height, height as u64);
        assert_eq!(chain.proof.is_some(), height > 0);
        verifier.verify(chain).unwrap();
        assert!(prover().machine().meets_target(chain.state.head) || height == 0);
    }
}

#[test]
fn proofs_are_bound_to_their_states() {
    let verifier = prover().verifier();
    let chains = chain_of(3);
    let (c2, c3) = (&chains[2], &chains[3]);

    let swapped = Chain {
        state: c3.state,
        proof: c2.proof.clone(),
    };
    assert!(matches!(
        verifier.verify(&swapped),
        Err(Error::InvalidProof)
    ));

    let mut taller = c3.clone();
    taller.state.height += 1;
    assert!(matches!(verifier.verify(&taller), Err(Error::InvalidProof)));

    let unproven = Chain {
        state: c3.state,
        proof: None,
    };
    assert!(matches!(
        verifier.verify(&unproven),
        Err(Error::MissingProof)
    ));
}

#[test]
fn proofs_do_not_verify_under_other_keys() {
    // Same state machine, independent key generation.
    let other = Prover::setup(PowChain::new(DIFFICULTY), &mut rng(2)).unwrap();
    let chain = &chain_of(1)[1];
    assert!(matches!(
        other.verifier().verify(chain),
        Err(Error::InvalidProof)
    ));
    // Nor can the other prover build on it.
    let block = other.machine().mine(&chain.state, TickFr::from(9u64));
    assert!(matches!(
        other.extend(chain, &block, &mut rng(3)),
        Err(Error::InvalidProof)
    ));
}

#[test]
fn extending_requires_a_valid_chain_and_block() {
    let p = prover();
    let chains = chain_of(2);
    let tip = &chains[2];

    let good = p.machine().mine(&tip.state, TickFr::from(7u64));
    let bad = (0..)
        .map(|nonce| PowBlock { nonce, ..good })
        .find(|b| {
            !p.machine()
                .meets_target(p.machine().header_hash(&tip.state, b))
        })
        .unwrap();
    assert!(matches!(
        p.extend(tip, &bad, &mut rng(4)),
        Err(Error::InvalidBlock(_))
    ));

    let unproven = Chain {
        state: tip.state,
        proof: None,
    };
    assert!(matches!(
        p.extend(&unproven, &good, &mut rng(5)),
        Err(Error::MissingProof)
    ));

    let mismatched = Chain {
        state: tip.state,
        proof: chains[1].proof.clone(),
    };
    assert!(matches!(
        p.extend(&mismatched, &good, &mut rng(6)),
        Err(Error::InvalidProof)
    ));

    // The check-only path agrees with the native checks.
    assert_eq!(p.check_step(tip, &good).unwrap(), None);
}

#[test]
fn chains_round_trip_through_bytes() {
    let verifier = prover().verifier();
    let chain = &chain_of(2)[2];
    let bytes = chain.to_bytes();
    assert_eq!(bytes.len(), 8 + 38 + 1 + recursive_groth16::proof_size());
    let decoded = Chain::<PowState>::from_bytes(&bytes).unwrap();
    assert_eq!(&decoded, chain);
    verifier.verify(&decoded).unwrap();

    assert!(Chain::<PowState>::from_bytes(&bytes[..bytes.len() - 1]).is_err());
    let mut long = bytes.clone();
    long.push(0);
    assert!(Chain::<PowState>::from_bytes(&long).is_err());

    let genesis = &chain_of(0)[0];
    assert_eq!(
        &Chain::<PowState>::from_bytes(&genesis.to_bytes()).unwrap(),
        genesis
    );
}

#[test]
fn keys_round_trip_and_name_their_machine() {
    let p = prover();
    let mut bytes = Vec::new();
    p.write_keys(&mut bytes).unwrap();

    let restored = Prover::read_keys(PowChain::new(DIFFICULTY), &bytes[..]).unwrap();
    assert_eq!(restored.wrap_vk(), p.wrap_vk());
    assert_eq!(restored.step_vk(), p.step_vk());
    // A verifier needs only the machine and the wrap key.
    let verifier = Verifier::new(PowChain::new(DIFFICULTY), restored.wrap_vk().clone());
    verifier.verify(&chain_of(1)[1]).unwrap();

    assert!(matches!(
        Prover::read_keys(PowChain::new(DIFFICULTY + 1), &bytes[..]),
        Err(Error::KeyMismatch)
    ));
    assert!(Prover::read_keys(PowChain::new(DIFFICULTY), &bytes[1..]).is_err());
}

#[test]
fn restored_keys_extend_the_chain() {
    let p = prover();
    let mut bytes = Vec::new();
    p.write_keys(&mut bytes).unwrap();
    let restored = Prover::read_keys(PowChain::new(DIFFICULTY), &bytes[..]).unwrap();

    let tip = &chain_of(3)[3];
    let block = restored.machine().mine(&tip.state, TickFr::from(4u64));
    let next = restored.extend(tip, &block, &mut rng(7)).unwrap();
    assert_eq!(next.state.height, 4);
    p.verifier().verify(&next).unwrap();
}
