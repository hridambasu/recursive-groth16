# recursive-groth16

[![CI](https://github.com/hridambasu/recursive-groth16/actions/workflows/ci.yml/badge.svg)](https://github.com/hridambasu/recursive-groth16/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Rust](https://img.shields.io/badge/rust-stable-orange.svg)](https://www.rust-lang.org)
[![arkworks](https://img.shields.io/badge/arkworks-0.6-6f42c1.svg)](https://arkworks.rs)

Recursive Groth16 proofs over the MNT4-298 / MNT6-298 cycle of elliptic
curves, in Rust on [arkworks](https://arkworks.rs).

Every proof in a chain checks one state transition **and** verifies the proof
before it. The latest proof alone shows that the current state was reached
from genesis through valid transitions, whatever the length of the chain. This
is the construction Coda (now Mina) used for its succinct blockchain:

- a **step** circuit, proven on *Tick* (MNT4-298), applies one transition and
  verifies the previous wrap proof;
- a **wrap** circuit, proven on *Tock* (MNT6-298), verifies the step proof, so
  the next step can check it in turn;
- both use an in-circuit **gammaless Groth16** verifier with full validity
  checks on proof elements.

The included example is a proof-of-work chain: one 190-byte proof shows that
a chain of height *n* links back to genesis and that every block met the
difficulty target.

| | |
|---|---|
| Proof size | **190 bytes**, constant |
| Verification | **≈ 6 ms**: one hash and one pairing-product check |
| Proving, per block | ≈ 5 s on 2 CPU cores (step 3.4 s + wrap 1.6 s) |
| Circuit sizes | step 66,397 constraints, wrap 22,898 |

## How it works

```mermaid
flowchart LR
    G([genesis]) -->|block 1| S1["step proof · Tick<br/>applies block 1<br/>(base case)"]
    S1 --> W1["wrap proof · Tock<br/>verifies step proof"]
    W1 -->|block 2| S2["step proof · Tick<br/>applies block 2,<br/>verifies wrap proof"]
    S2 --> W2["wrap proof · Tock"]
    W2 -->|block 3| S3["…"]
    W2 -.-> V{{"verifier:<br/>wrap key + state"}}
```

MNT4-298 and MNT6-298 form a *cycle*: each curve's scalar field is the other's
base field. A circuit over one curve's scalar field can therefore do the other
curve's group arithmetic natively, and in particular verify its proofs.

| | step circuit | wrap circuit |
|---|---|---|
| written over | Fr(MNT4) = Fq(MNT6) | Fr(MNT6) = Fq(MNT4) |
| proven on | Tick (MNT4-298) | Tock (MNT6-298) |
| public input | `x = H(vk_digest, state)` | the same `x`, as a Tock scalar |
| enforces | `state = apply(prev, block)`, and the previous wrap proof verifies for `prev` (or `prev` is genesis) | the step proof verifies for `x` |

A few details make this work:

- **The wrap key is a witness, bound by a hash.** The wrap circuit embeds the
  step key, so step keys must exist first; the step circuit therefore takes
  the wrap key as a witness and commits to it through `vk_digest`, which is
  part of every instance.
- **Gammaless Groth16.** Keys are generated with `γ = 1`, so `[γ]₂` is the
  fixed G2 generator and the verifier's key is `(e(α, β), [δ]₂, L₀..Lₙ)`. The
  in-circuit verifier does one Miller loop over three pairs and one final
  exponentiation, as in Coda's `groth16_ver.ml`.
- **Validity checks.** Proof elements are checked to be on the curve and, for
  B, in the prime-order subgroup. `ark-r1cs-std` 0.6 skips that subgroup check
  for the G2 groups of both MNT-298 curves, so this crate adds its own.
- **Cross-field public input.** A wrap proof carries the step instance as the
  Tock scalar with the same integer value, and the wrap circuit range-checks
  it below the Tick modulus.

[`docs/DESIGN.md`](docs/DESIGN.md) gives the full statements, the soundness
argument for `γ = 1`, and the cost breakdown.

## Quick start

```sh
cargo run --release --example pow_chain -- --blocks 3 --difficulty 12
```

```text
proof-of-work chain: 3 blocks, 12 leading zero bits per header (2 threads)
keys      generated in 6.53 s
block   1 mined in 0.08 s (nonce 487), proved in 4.91 s, verified in 5.6 ms
block   2 mined in 0.62 s (nonce 3874), proved in 4.91 s, verified in 5.9 ms
block   3 mined in 0.04 s (nonce 240), proved in 4.87 s, verified in 5.8 ms
chain at height 3 has a 190-byte proof (serialized with its state: 237 bytes)
forged states (wrong height, wrong head) are rejected
```

Pass `--keys FILE` to cache the keys (48 MB) between runs. To print the
circuit sizes:

```sh
cargo run --release --example constraints
```

## Using the library

```rust
use rand::{rngs::OsRng, SeedableRng};
use recursive_groth16::{PowChain, Prover, TickFr};

let mut rng = rand_chacha::ChaCha20Rng::from_rng(OsRng)?;
let prover = Prover::setup(PowChain::new(12), &mut rng)?;
let verifier = prover.verifier();

let mut chain = prover.genesis();
for payload in 1..=3u64 {
    let block = prover.machine().mine(&chain.state, TickFr::from(payload));
    chain = prover.extend(&chain, &block, &mut rng)?;
}

verifier.verify(&chain)?;           // one proof covers all three blocks
let bytes = chain.to_bytes();       // state + 190-byte proof
```

`Prover::extend` checks natively that the input chain verifies and that the
block applies before it proves anything, and returns `Error::InvalidProof`,
`Error::InvalidBlock` or `Error::MissingProof` otherwise. A `Verifier` needs
only the state machine and the wrap verifying key.

### Your own state machine

Chains can run any deterministic transition function you can express as
constraints. Implement `StateMachine`:

```rust
pub trait StateMachine {
    type State: Clone + Debug + PartialEq + CanonicalSerialize + CanonicalDeserialize;
    type Block: Clone + Debug;

    fn genesis(&self) -> Self::State;
    fn apply(&self, state: &Self::State, block: &Self::Block) -> Result<Self::State, Error>;
    fn encode(&self, state: &Self::State) -> Vec<TickFr>; // fixed length
    fn blank_block(&self) -> Self::Block;                 // shape for key generation
    fn apply_var(
        &self,
        cs: ConstraintSystemRef<TickFr>,
        prev: &[FpVar<TickFr>],
        block: &Self::Block,
    ) -> Result<Vec<FpVar<TickFr>>, SynthesisError>;
}
```

`apply` and `apply_var` must agree. `Prover::check_step` synthesises the step
circuit without proving and names the first unsatisfied constraint, which
finds disagreements quickly. [`src/pow.rs`](src/pow.rs) is a complete example.

## Costs

Measured with `--release` on a 2-core cloud VM:

| | step (Tick, MNT4-298) | wrap (Tock, MNT6-298) |
|---|---:|---:|
| constraints | 66,397 | 22,898 |
| of which: Groth16 verifier | 62,952 (key as witness) | 22,032 (key as constant) |
| of which: checks on A, B, C | 9,718 | 4,487 |
| key generation | 5.0 s | 2.0 s |
| proving | 3.4 s | 1.6 s |

Verifying a chain takes about 6 ms. The proof-of-work transition itself costs
877 constraints (one Poseidon hash and the target check); nearly all of the
step circuit is the recursive verifier.

## Layout

```text
src/
  cycle.rs              Tick/Tock curves and the field re-encoding between them
  groth16/mod.rs        gammaless Groth16: setup, prove, native verify
  groth16/constraints.rs  in-circuit verifier, checked proof allocation
  hash.rs               Poseidon over the Tick scalar field, domain-separated
  machine.rs            the StateMachine trait
  pow.rs                proof-of-work chain (the example state machine)
  step.rs, wrap.rs      the two recursive circuits
  prover.rs             Prover (setup, extend, check), Verifier, Chain
examples/               pow_chain demo, constraint counts
tests/                  gadget, circuit and end-to-end recursion tests
docs/DESIGN.md          construction, soundness notes, costs
```

## Testing

```sh
cargo test --release
```

The suite covers the native and in-circuit verifiers in both directions of
the cycle (honest proofs, wrong inputs, tampered proofs, B outside the
subgroup, points off the curve), the step and wrap circuits against forged
witnesses (missing or mismatched previous proofs, a fake genesis, wrong keys,
blocks below target, non-canonical wrap inputs), and full recursion with real
keys: proof binding, key mismatch, serialization. It takes about 4 minutes on
2 cores, most of it compiling. The tests for the G2 subgroup check and the
wrap range check were confirmed to fail with those checks removed.

## Security notes

This is a research and portfolio project. It has not been audited.

- **Curves.** MNT4-298 and MNT6-298 are well below 128-bit security (their
  pairing target groups are 1,192- and 1,788-bit fields). They are for
  experiments; the 753-bit MNT cycle that Coda used is the conservative
  choice, and moving to it means changing the aliases in `cycle.rs` and the
  Poseidon parameters for that field.
- **Trusted setup.** `Prover::setup` samples the Groth16 trapdoors locally.
  Whoever runs it could forge proofs; a real deployment needs a multi-party
  ceremony.
- **`γ = 1`.** The soundness argument for gammaless Groth16 in
  [`docs/DESIGN.md`](docs/DESIGN.md) is a generic-group sketch, not a
  peer-reviewed proof.

## Background

This repository began in August 2020 with copies of two OCaml files from
Coda's code base: the blockchain prover (`prover.ml`) and the in-circuit
gammaless Groth16 verifier (`groth16_ver.ml`). Those files are
O(1) Labs' work under the Apache-2.0 license and remain in the git history.
The crate here is a new implementation of the same design on arkworks, with a
generic state machine in place of Coda's blockchain logic. The design document
maps each Coda component to its counterpart here.

## License

[MIT](LICENSE)
