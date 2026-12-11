//! A proof-of-work chain: the state machine used by the examples and tests.
//!
//! The state is `(height, head)`, where `head` is the hash of the latest block
//! header. A block carries a `payload` (any field element, standing in for a
//! commitment to the block's contents) and a `nonce`. Its header hash is
//!
//! ```text
//! H_header(head, height + 1, payload, nonce)
//! ```
//!
//! and the block is valid when that hash, read as a 298-bit integer, has at
//! least `difficulty` leading zero bits. A recursive proof for a state then
//! shows, in 190 bytes, that a chain of that height links back to genesis and
//! that every block in it met the difficulty target: a miniature of the light
//! client Coda built for its own (proof-of-stake) chain.

use crate::{
    cycle::TickFr,
    error::Error,
    hash::{hash, hash_var, Domain},
    machine::StateMachine,
};
use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{alloc::AllocVar, fields::fp::FpVar};
use ark_relations::{
    gr1cs::{ConstraintSystemRef, SynthesisError},
    ns,
};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};

/// Bit length of [`TickFr`] elements.
const FIELD_BITS: u32 = TickFr::MODULUS_BIT_SIZE;

/// The most leading zero bits a target can demand.
pub const MAX_DIFFICULTY: u32 = 64;

/// A proof-of-work chain with a fixed difficulty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PowChain {
    difficulty: u32,
}

/// State of a [`PowChain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct PowState {
    /// Number of blocks since genesis.
    pub height: u64,
    /// Hash of the latest block header, or the genesis value at height 0.
    pub head: TickFr,
}

/// A block of a [`PowChain`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct PowBlock {
    /// The block's contents, as a field element.
    pub payload: TickFr,
    /// The proof-of-work nonce.
    pub nonce: u64,
}

impl PowChain {
    /// A chain whose block header hashes need `difficulty` leading zero bits.
    ///
    /// # Panics
    ///
    /// If `difficulty` exceeds [`MAX_DIFFICULTY`].
    pub fn new(difficulty: u32) -> Self {
        assert!(
            difficulty <= MAX_DIFFICULTY,
            "difficulty must be at most {MAX_DIFFICULTY}"
        );
        Self { difficulty }
    }

    /// The number of leading zero bits a header hash needs.
    pub fn difficulty(&self) -> u32 {
        self.difficulty
    }

    /// The header hash `block` would have on top of `state`.
    pub fn header_hash(&self, state: &PowState, block: &PowBlock) -> TickFr {
        hash(
            Domain::BlockHeader,
            &[
                state.head,
                TickFr::from(state.height + 1),
                block.payload,
                TickFr::from(block.nonce),
            ],
        )
    }

    /// Whether `h` has enough leading zero bits.
    pub fn meets_target(&self, h: TickFr) -> bool {
        h.into_bigint().num_bits() <= FIELD_BITS - self.difficulty
    }

    /// Searches nonces from zero until the block meets the target. Expected
    /// work: `2^difficulty` hashes.
    pub fn mine(&self, state: &PowState, payload: TickFr) -> PowBlock {
        (0..=u64::MAX)
            .map(|nonce| PowBlock { payload, nonce })
            .find(|block| self.meets_target(self.header_hash(state, block)))
            .expect("a nonce exists")
    }
}

impl StateMachine for PowChain {
    type State = PowState;
    type Block = PowBlock;

    fn genesis(&self) -> PowState {
        PowState {
            height: 0,
            head: hash(Domain::Genesis, &[TickFr::from(self.difficulty)]),
        }
    }

    fn apply(&self, state: &PowState, block: &PowBlock) -> Result<PowState, Error> {
        let height = state
            .height
            .checked_add(1)
            .ok_or_else(|| Error::InvalidBlock("height overflow".into()))?;
        let head = self.header_hash(state, block);
        if !self.meets_target(head) {
            return Err(Error::InvalidBlock(format!(
                "header hash has fewer than {} leading zero bits",
                self.difficulty
            )));
        }
        Ok(PowState { height, head })
    }

    fn encode(&self, state: &PowState) -> Vec<TickFr> {
        vec![TickFr::from(state.height), state.head]
    }

    fn blank_block(&self) -> PowBlock {
        PowBlock {
            payload: TickFr::from(0u64),
            nonce: 0,
        }
    }

    fn apply_var(
        &self,
        cs: ConstraintSystemRef<TickFr>,
        prev: &[FpVar<TickFr>],
        block: &PowBlock,
    ) -> Result<Vec<FpVar<TickFr>>, SynthesisError> {
        let [height, head] = prev else {
            return Err(SynthesisError::Unsatisfiable);
        };
        let payload = FpVar::new_witness(ns!(cs, "payload"), || Ok(block.payload))?;
        let nonce = FpVar::new_witness(ns!(cs, "nonce"), || Ok(TickFr::from(block.nonce)))?;
        let height = height + TickFr::from(1u64);
        let header = hash_var(
            Domain::BlockHeader,
            &[head.clone(), height.clone(), payload, nonce],
        )?;
        if self.difficulty > 0 {
            // Enforces that `header` fits in its low `FIELD_BITS - difficulty`
            // bits, i.e. that its top `difficulty` bits are zero.
            let _ =
                header.to_bits_le_with_top_bits_zero((FIELD_BITS - self.difficulty) as usize)?;
        }
        Ok(vec![height, header])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::Field;
    use ark_r1cs_std::GR1CSVar;
    use ark_relations::gr1cs::ConstraintSystem;

    fn circuit_step(chain: &PowChain, state: &PowState, block: &PowBlock) -> (Vec<TickFr>, bool) {
        let cs = ConstraintSystem::<TickFr>::new_ref();
        let prev = chain
            .encode(state)
            .into_iter()
            .map(|x| FpVar::new_witness(cs.clone(), || Ok(x)))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        let next = chain.apply_var(cs.clone(), &prev, block).unwrap();
        let values = next.iter().map(|v| v.value().unwrap()).collect();
        (values, cs.is_satisfied().unwrap())
    }

    #[test]
    fn mined_blocks_apply_natively_and_in_circuit() {
        let chain = PowChain::new(8);
        let mut state = chain.genesis();
        for i in 0..3u64 {
            let block = chain.mine(&state, TickFr::from(100 + i));
            let next = chain.apply(&state, &block).unwrap();
            assert_eq!(next.height, i + 1);
            let (encoded, satisfied) = circuit_step(&chain, &state, &block);
            assert!(satisfied);
            assert_eq!(encoded, chain.encode(&next));
            state = next;
        }
    }

    #[test]
    fn blocks_below_target_are_rejected() {
        let chain = PowChain::new(10);
        let state = chain.genesis();
        let good = chain.mine(&state, TickFr::from(1u64));
        // Find a nonce that misses the target.
        let bad = (0..)
            .map(|nonce| PowBlock { nonce, ..good })
            .find(|b| !chain.meets_target(chain.header_hash(&state, b)))
            .unwrap();
        assert!(matches!(
            chain.apply(&state, &bad),
            Err(Error::InvalidBlock(_))
        ));
        assert!(!circuit_step(&chain, &state, &bad).1);
    }

    #[test]
    fn target_boundary() {
        let chain = PowChain::new(3);
        // 2^(298 - 3) - 1 is the largest hash with 3 leading zero bits.
        let bound = TickFr::from(2u64).pow([u64::from(FIELD_BITS - 3)]);
        assert!(chain.meets_target(bound - TickFr::from(1u64)));
        assert!(!chain.meets_target(bound));
    }

    #[test]
    fn difficulty_zero_accepts_any_block() {
        let chain = PowChain::new(0);
        let state = chain.genesis();
        let block = PowBlock {
            payload: TickFr::from(5u64),
            nonce: 12345,
        };
        assert!(chain.apply(&state, &block).is_ok());
        assert!(circuit_step(&chain, &state, &block).1);
    }

    #[test]
    fn genesis_depends_on_difficulty() {
        assert_ne!(PowChain::new(4).genesis(), PowChain::new(5).genesis());
    }
}
