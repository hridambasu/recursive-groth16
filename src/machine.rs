//! The state machine a chain of proofs runs.
//!
//! A recursive proof attests that a state was reached from the machine's
//! genesis by a sequence of valid transitions. The machine describes those
//! transitions twice, natively and as constraints over [`TickFr`], and the two
//! descriptions must agree.

use crate::{cycle::TickFr, error::Error};
use ark_r1cs_std::fields::fp::FpVar;
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use core::fmt::Debug;

/// A deterministic state machine with an in-circuit transition function.
///
/// States are committed to through [`StateMachine::encode`], which must return
/// the same number of field elements for every state. Two states with the
/// same encoding are treated as the same state.
pub trait StateMachine {
    /// The state proofs attest to.
    type State: Clone + Debug + PartialEq + CanonicalSerialize + CanonicalDeserialize;
    /// The data a transition consumes, kept private by the proof.
    type Block: Clone + Debug;

    /// The state every chain starts from.
    fn genesis(&self) -> Self::State;

    /// Applies `block` to `state`, or explains why it cannot be applied.
    fn apply(&self, state: &Self::State, block: &Self::Block) -> Result<Self::State, Error>;

    /// Encodes a state as a fixed number of field elements.
    fn encode(&self, state: &Self::State) -> Vec<TickFr>;

    /// A block of the right shape, used to lay out the circuit during key
    /// generation. Its value is never used.
    fn blank_block(&self) -> Self::Block;

    /// In-circuit transition: allocates `block` as a witness, enforces that
    /// it is valid for the encoded state `prev`, and returns the encoding of
    /// the next state.
    fn apply_var(
        &self,
        cs: ConstraintSystemRef<TickFr>,
        prev: &[FpVar<TickFr>],
        block: &Self::Block,
    ) -> Result<Vec<FpVar<TickFr>>, SynthesisError>;
}
