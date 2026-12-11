//! Errors returned by the prover and verifier.

use ark_relations::gr1cs::SynthesisError;
use ark_serialize::SerializationError;
use core::fmt;

/// Everything that can go wrong when extending or checking a chain.
#[derive(Debug)]
pub enum Error {
    /// The block is not a valid transition from the current state.
    InvalidBlock(String),
    /// A chain without a proof must be at the genesis state.
    MissingProof,
    /// The proof does not verify against the state it is attached to.
    InvalidProof,
    /// Synthesising or proving a circuit failed.
    Synthesis(SynthesisError),
    /// Encoding or decoding keys or proofs failed.
    Serialization(SerializationError),
    /// The keys were generated for a different state machine.
    KeyMismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidBlock(why) => write!(f, "invalid block: {why}"),
            Self::MissingProof => write!(f, "only the genesis state may come without a proof"),
            Self::InvalidProof => write!(f, "the proof does not verify for this state"),
            Self::Synthesis(e) => write!(f, "circuit synthesis failed: {e}"),
            Self::Serialization(e) => write!(f, "serialization failed: {e}"),
            Self::KeyMismatch => write!(f, "the keys belong to a different state machine"),
        }
    }
}

impl std::error::Error for Error {}

impl From<SynthesisError> for Error {
    fn from(e: SynthesisError) -> Self {
        Self::Synthesis(e)
    }
}

impl From<SerializationError> for Error {
    fn from(e: SerializationError) -> Self {
        Self::Serialization(e)
    }
}
