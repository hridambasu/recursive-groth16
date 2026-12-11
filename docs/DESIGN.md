# Design

This document describes what the step and wrap circuits prove, why the
pieces fit together, and where the costs go. Section references to Coda are
to its 2020 OCaml code base, which this repository started from.

## 1. Goal

Fix a state machine `M` with a genesis state `s₀` and a transition function
`apply`. For a state `s`, a proof `π` should convince a verifier that there
are blocks `b₁ … bₙ` with

```text
s = apply(… apply(apply(s₀, b₁), b₂) …, bₙ)
```

while the proof size and the verifier's work stay constant in `n`. The blocks
themselves stay private. This is incrementally verifiable computation (IVC);
Coda used it to let anyone check its whole blockchain from a few hundred
bytes.

## 2. The curve cycle

| | Tick: MNT4-298 | Tock: MNT6-298 |
|---|---|---|
| base field `q` | 298 bits | 298 bits |
| scalar field `r` | 298 bits | 298 bits |
| embedding degree | 4 | 6 |
| G2 defined over | `Fq²` | `Fq³` |
| G1 cofactor | 1 | 1 |
| G2 cofactor | 298 bits, coprime to `r` | 596 bits, coprime to `r` |

The two curves form a cycle: `Fr(Tick) = Fq(Tock)` and `Fr(Tock) = Fq(Tick)`.
A circuit over `Fr(Tick)` can do Tock's group arithmetic natively, so it can
verify Tock proofs, and vice versa. Also `r_tick < r_tock`, which section 6
uses.

Notation: `H_vk`, `H_inst` and `H_hdr` are Poseidon over `Fr(Tick)` with
distinct domain tags (section 9). `enc(s)` is the state machine's fixed-length
encoding of a state as `Fr(Tick)` elements. `int(x)` is the integer in
`[0, r)` that a field element represents.

## 3. Statements

**Step relation** (over `Fr(Tick)`, proven on Tick). Public input `x`.
Witness: a Tock verifying key `vk_w`, a state `s`, a Tock proof `π`, a block
`b`.

```text
d  = H_vk(vk_w)
s' = apply(s, b)
x  = H_inst(d, enc(s'))
enc(s) = enc(s₀)   or   Verify_Tock(vk_w, int(H_inst(d, enc(s))), π)
```

**Wrap relation** (over `Fr(Tock)`, proven on Tock). Public input `y`.
Witness: a Tick proof `σ`. The step verifying key `vk_step` is a constant.

```text
int(y) < r_tick
Verify_Tick(vk_step, int(y), σ)
```

**Verifier.** Given the wrap key `vk_wrap`, accept `(s, π)` if

```text
Verify_Tock(vk_wrap, int(H_inst(H_vk(vk_wrap), enc(s))), π)
```

or if `π` is absent and `s = s₀`.

**Why this suffices.** Suppose the verifier accepts `(sₙ, πₙ)`, and let
`xₙ = H_inst(H_vk(vk_wrap), enc(sₙ))`. Extracting from the wrap proof gives a
step proof for `xₙ`; extracting from that gives `(vk_w, sₙ₋₁, πₙ₋₁, bₙ)`
satisfying the step relation. Since
`H_inst(H_vk(vk_w), enc(apply(sₙ₋₁, bₙ))) = xₙ`, collision resistance gives
`vk_w = vk_wrap` and `apply(sₙ₋₁, bₙ) = sₙ`. Either `sₙ₋₁ = s₀`, or `πₙ₋₁`
verifies under `vk_wrap` for `sₙ₋₁`, which is the verifier's own check one
level down. Induction recovers the whole chain. (As with every IVC built from
SNARKs, composing extractors `n` times is a heuristic step for unbounded `n`;
it is standard practice, not something this crate improves on.)

## 4. Why the wrap key is a witness

The wrap circuit contains `vk_step` as constants, so the step keys must exist
before the wrap circuit can even be laid out. The step circuit, in turn, needs
`vk_wrap`, which does not exist yet when its keys are generated. Coda broke
the cycle the same way this crate does: the step circuit receives the wrap key
as a **witness** (`wrap_vk` in Coda's step prover state) and commits to it
through `d = H_vk(vk_w)` inside the public input. Section 3 shows why the
commitment makes the witness as good as a constant.

Key generation therefore runs in this order (`Prover::setup`):

1. lay out the step circuit with a placeholder wrap key of the right shape and
   generate Tick keys;
2. lay out the wrap circuit around `vk_step` and generate Tock keys;
3. compute `d = H_vk(vk_wrap)` for proving and verifying.

The step circuit's shape depends only on the wrap key's shape (one public
input), not its value, so the placeholder in step 1 is harmless.

## 5. The base case

The first step has no previous proof. The circuit compares `enc(s)` with the
constant `enc(s₀)`; if they match, the result of verifying `π` is ignored.
The verifier gadget still runs, because the constraint system cannot change
shape, so the prover supplies a well-formed placeholder proof (the group
generators) that simply fails to verify. A state that merely looks like a
genesis (height 0, other head) is not `s₀` and gets no exemption; a test
checks this.

## 6. Moving the instance between fields

The step instance `x` lives in `Fr(Tick)`; the wrap proof needs it as a public
input in `Fr(Tock)`. Because `r_tick < r_tock`, every canonical Tick scalar is
also a canonical Tock scalar, so the wrap input is simply `y` with
`int(y) = int(x)` (`tick_to_tock`).

- **In the step circuit,** the previous instance is decomposed into its
  canonical bits (`int < r_tick`). These bits are the scalar for Tock's G1
  multi-exponentiation, and `int < r_tick < r_tock`, so they encode exactly
  `int(x)` as a Tock scalar.
- **In the wrap circuit,** `y` is decomposed into canonical bits
  (`int(y) < r_tock`) and then range-checked against `r_tick − 1`. Without the
  range check, `y` and `y + r_tick` would both verify the same step proof,
  because Tick's G1 has order `r_tick`. With it, the wrap statement is about a
  single Tick scalar. A test confirms that the range check is what rejects
  `x + r_tick`.

Coda's `Wrap_input.of_tick_field` played the same role.

## 7. Gammaless Groth16

Standard Groth16 verifies

```text
e(A, B) = e(α, β) · e(Σᵢ xᵢ·Lᵢ/γ, [γ]₂) · e(C, [δ]₂),   Lᵢ = [β·uᵢ(τ) + α·vᵢ(τ) + wᵢ(τ)]₁
```

with `x₀ = 1`. Generating keys with `γ = 1` (and the standard generators)
turns `[γ]₂` into the fixed G2 generator. The verifying key shrinks to
`(e(α, β), [δ]₂, L₀ … Lₙ)`, and the check becomes

```text
e(A, B) · e(−Σᵢ xᵢ·Lᵢ, g₂) · e(−C, [δ]₂) = e(α, β)
```

which the gadget computes as **one** Miller loop over three pairs and **one**
final exponentiation. Since `g₂` is a constant, its Miller-loop line
coefficients are constants too and cost nothing; only `B` and `[δ]₂` are
prepared in-circuit (and `[δ]₂` is constant as well in the wrap circuit).
This is the verifier in Coda's `groth16_ver.ml`.

Key generation and proving reuse `ark-groth16` (`generate_parameters_with_qap`
with `γ = 1`), so proofs are ordinary Groth16 proofs; the standard verifier
accepts them too (a test checks this).

### Why `γ = 1` stays sound here

In Groth16's security argument, `γ` keeps the public-input elements
`Lᵢ/γ` (for `i ≤ ℓ`, the public indices) out of `A` and `C`. With `γ = 1`,
the CRS contains the `Lᵢ` themselves, so the question is whether a prover can
now use them. A generic-group sketch says no, given one property of the QAP
that this crate checks.

Write the adversary's `A`, `B`, `C` as linear combinations of the CRS elements
in their groups, with `aᵢ` the coefficient of `Lᵢ` (`i ≤ ℓ`) in `A`, and
`A_α`, `A_β`, `B_β` the coefficients of `α`, `β` in `A` and of `β` in `B`.
Verification is a polynomial identity in the formal variables `α, β, δ, τ`:

```text
A·B = α·β + Σ_{i≤ℓ} xᵢ·Lᵢ + C·δ
```

- Only `A·B` produces `β²` terms, so `B_β · (A_β + Σᵢ aᵢ·uᵢ(τ)) = 0`.
- The `α·β` terms give `B_β · (A_α + Σᵢ aᵢ·vᵢ(τ)) = 1`, so `B_β ≠ 0`.

Hence `Σ_{i≤ℓ} aᵢ·uᵢ` is a constant polynomial, i.e. constant on the whole
evaluation domain. The `ark-groth16` QAP reduction gives each public variable
`j` an extra row where `uⱼ = 1` and every other `uᵢ = 0`, so the constant
equals `aⱼ` for every `j`. On a **padding row**, where every `uᵢ` vanishes,
the sum is 0, so all `aᵢ = 0`. The same argument on the `β·δ` terms shows
that `C` cannot use the `Lᵢ` either. With those coefficients zero, `A` and `C`
are built from exactly the elements available in standard Groth16, and the
rest of Groth's argument applies unchanged.

The padding-row condition holds whenever the number of constraints plus
public inputs is not a power of two. Here the step circuit uses 66,399 of
131,072 rows and the wrap circuit 22,900 of 32,768; the test
`both_circuits_leave_padding_rows` keeps it that way. This is a sketch, not a
peer-reviewed proof; it is the reason the variant is sound here, and Coda's
use of the same variant is the precedent.

## 8. Validity of proof elements

The gadget allocates `A`, `B` and `C` from affine coordinates, so the point at
infinity cannot be represented (honest proofs never contain it).

- **G1** (`A`, `C`): both curves' G1 groups have cofactor 1, so enforcing the
  curve equation puts a point in the prime-order group.
- **G2** (`B`): after the curve equation, the gadget enforces
  `(r − 1)·B = −B`, with a double-and-add over the fixed bits of `r − 1`
  (297 doublings plus 136 or 137 additions). Doubling proves
  `λ·2y = 3x² + a`, which has no solution when `y = 0` on a non-singular
  curve; each addition proves its two x-coordinates differ. So if the
  constraints hold, every step is the true group law and `r·B = O`. Since `r`
  does not divide either G2 cofactor (a unit test checks this), the
  `r`-torsion is exactly the prime-order subgroup. For an honest `B` the
  running multiple before an addition is `2k·B` with `2 ≤ 2k ≤ r − 1`, and an
  addition happens only when `2k ≠ r − 1`, so no exceptional case arises.

**Why not use `ark-r1cs-std`'s own check?** For a witness point it picks
between multiplying by the cofactor and multiplying by `r`, by Hamming weight.
For both MNT-298 G2 groups it picks the `r` path, which ends by comparing the
point with itself and so checks nothing. The tests
`rejects_tick_b_outside_subgroup` and `rejects_tock_b_outside_subgroup` feed a
point of the right curve but outside the subgroup; both fail if this crate's
check is commented out.

Verifying-key points are not subgroup-checked: in the wrap circuit the key is
a constant, and in the step circuit it is a witness bound to the trusted key
by `H_vk` (section 3). The key is still allocated with its curve equations
enforced, which costs little.

The native verifier (`groth16::verify`) also rejects proof elements that fail
arkworks' on-curve and subgroup checks, and `Chain::from_bytes` validates
points while decoding.

## 9. Hashing

Poseidon over `Fr(Tick)`: width 5 (rate 4, capacity 1), S-box `x⁵`
(`gcd(5, r − 1) = 1`, checked by a test), 8 full and 60 partial rounds,
constants from the reference Grain LFSR. These are the Poseidon paper's
round numbers for 128-bit security at this width and S-box; the bound depends
on `min(128, log₂ q)`, which is the same for this 298-bit field as for the
255-bit fields in the paper's tables.

Every hash absorbs a domain tag first, and each domain has a fixed input
length:

| domain | inputs |
|---|---|
| `VerifyingKey` | the wrap key: `(x, y, ∞)` of `L₀`, `L₁`, then `[δ]₂` (7 elements), then `e(α, β)` (6): 19 elements |
| `Instance` | `d`, then `enc(s)` |
| `Genesis` | the proof-of-work difficulty |
| `BlockHeader` | `head`, `height + 1`, `payload`, `nonce` |

`VerifyingKey::to_field_elements` and `VerifyingKeyVar::to_field_elements`
produce the same encoding natively and in-circuit; a test compares them.

## 10. The proof-of-work state machine

State `(height, head)`; block `(payload, nonce)`. The next head is
`H_hdr(head, height + 1, payload, nonce)`, and a block is valid when that
hash, as a 298-bit integer, has at least `difficulty` leading zero bits. The
circuit decomposes the hash into its low `298 − difficulty` bits and enforces
that they recompose to the hash, which is the same condition.

The genesis head is `H_genesis(difficulty)`, so chains, and keys, for
different difficulties are distinct. Key files record the encoded genesis
state, and `Prover::read_keys` refuses keys made for another machine.

## 11. Costs

Constraint counts from `cargo run --release --example constraints`; timings
from a 2-core cloud VM with `--release`.

| | step | wrap |
|---|---:|---:|
| total constraints | 66,397 | 22,898 |
| Groth16 verifier¹ | 62,952 | 22,032 |
| — checks on `A`, `B`, `C` | 9,718 | 4,487 |
| — the rest: input scalar multiplication, preparing `B` and `[δ]₂`, Miller loop, final exponentiation | 53,234 | 17,545 |
| state transition (proof of work) | 877 | — |
| hashing (`H_vk`, two `H_inst`), previous instance's bits, base-case test | 2,568 | — |
| input bits and range check | — | 866 |
| key generation | 5.0 s | 2.0 s |
| proving | 3.4 s | 1.6 s |

¹ Measured on its own, with the input bits allocated as fresh witnesses.

Native verification is one Poseidon hash and a three-pair pairing product,
about 6 ms. A proof is two compressed G1 points and one compressed G2 point
of MNT6-298: 38 + 114 + 38 = 190 bytes. Proving and verifying keys together
take 48 MB uncompressed.

## 12. From Coda's OCaml to this crate

| Coda (2020) | here |
|---|---|
| `prover.ml`: `extend_blockchain` (`Tick.prove` on Step, then `wrap` with `Tock.prove`) | `Prover::extend` |
| `prover.ml`: `verify` (`Tock.verify` against `Wrap_input.of_tick_field (instance_hash state)`) | `Verifier::verify` |
| `Proof_level`: `Full` / `Check` | `Prover::extend` / `Prover::check_step` |
| `Keys.Step.main`, `Keys.Wrap.main` | `StepCircuit`, `WrapCircuit` |
| `Keys.Step.instance_hash` (Pedersen, includes the wrap key) | `step::instance` (Poseidon, includes `H_vk(vk_wrap)`) |
| `Wrap_input.of_tick_field` | `tick_to_tock` plus the wrap circuit's range check |
| `groth16_ver.ml`: `Verification_key {query_base; query; delta; alpha_beta}` | `groth16::VerifyingKey {query, delta_g2, alpha_beta}` |
| `groth16_ver.ml`: `verify` (batched Miller loop, `G2.one` for γ, one final exponentiation) | `groth16::constraints::verify` |
| blockchain state, consensus and ledger checks | the `StateMachine` trait; `PowChain` as the example |
| MNT4/MNT6-753 | MNT4/MNT6-298 |

## 13. Limitations

- **Security level.** MNT4/6-298 are well under 128-bit security; their
  pairing target groups are only 1,192- and 1,788-bit fields. Moving to the
  753-bit cycle means changing the aliases in `src/cycle.rs`, adding
  `RecursionCurve` impls for those curves, and choosing Poseidon parameters
  for the new field.
- **Trusted setup.** Keys come from a single local setup.
- **Not audited.** The soundness argument in section 7 is a sketch.
- **Fixed key shape.** Both circuits have exactly one public input, which the
  placeholder keys and the step circuit's layout assume.
