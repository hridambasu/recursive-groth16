# Changelog

## 0.1.0 — 2026-12-11

First release of the Rust implementation.

- Gammaless Groth16 (`γ = 1`): key generation and proving on `ark-groth16`,
  a native verifier, and an in-circuit verifier that batches three Miller
  loops into one final exponentiation.
- Checked allocation of proof elements, including a prime-order subgroup
  check for G2 that `ark-r1cs-std` 0.6 omits for the MNT-298 curves.
- Step and wrap circuits over the MNT4-298 / MNT6-298 cycle, with the wrap
  key committed to in every step instance and a range-checked cross-field
  public input.
- `StateMachine` trait, and a proof-of-work chain as the example machine.
- `Prover` (setup, extend, check-only mode, key files), `Verifier`, and
  `Chain` with byte encoding.
- `pow_chain` and `constraints` examples; unit, gadget, circuit and
  end-to-end tests; design notes; CI.

The 2020 history of this repository holds copies of the two Coda OCaml
modules the design follows.
