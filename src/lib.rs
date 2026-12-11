//! Recursive Groth16 proofs over the MNT4-298 / MNT6-298 cycle.
//!
//! A chain of state transitions is proven one step at a time, and each new
//! proof also verifies the previous one, so a single constant-size proof
//! attests to the whole history. This is the construction Coda (now Mina)
//! used for its succinct blockchain, rebuilt on [arkworks]:
//!
//! * a **step** circuit over [`TickFr`], proven on [`Tick`] (MNT4-298), checks
//!   one transition of a [`StateMachine`] and verifies the previous **wrap**
//!   proof;
//! * a **wrap** circuit over [`TockFr`], proven on [`Tock`] (MNT6-298),
//!   verifies the step proof, turning it back into a proof the next step can
//!   check;
//! * both verify proofs with the in-circuit **gammaless Groth16** verifier in
//!   [`groth16::constraints`].
//!
//! ```no_run
//! use recursive_groth16::{PowChain, Prover, StateMachine, TickFr};
//! use rand::{rngs::OsRng, SeedableRng};
//!
//! let mut rng = rand_chacha::ChaCha20Rng::from_rng(OsRng)?;
//! let prover = Prover::setup(PowChain::new(12), &mut rng)?;
//! let verifier = prover.verifier();
//!
//! let mut chain = prover.genesis();
//! for payload in 1..=3u64 {
//!     let block = prover.machine().mine(&chain.state, TickFr::from(payload));
//!     chain = prover.extend(&chain, &block, &mut rng)?;
//! }
//! verifier.verify(&chain)?; // one 190-byte proof for all three blocks
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! See `docs/DESIGN.md` in the repository for the construction and its
//! security argument.
//!
//! [arkworks]: https://arkworks.rs

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod cycle;
pub mod error;
pub mod groth16;
pub mod hash;
pub mod machine;
pub mod pow;
pub mod prover;
pub mod step;
pub mod wrap;

pub use cycle::{tick_to_tock, Tick, TickFr, Tock, TockFr};
pub use error::Error;
pub use machine::StateMachine;
pub use pow::{PowBlock, PowChain, PowState};
pub use prover::{proof_size, Chain, Prover, Verifier};
