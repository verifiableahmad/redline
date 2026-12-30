# Redline in Lean

A Lean proof that the interval certifier is sound, stated against an executable spec
of the guard; definitions of what each zero-knowledge claim means; and soundness of the
circuit gadgets over the proof field. The spec is differential-tested against the Rust
implementation. Lean core only (v4.35.0), no Mathlib.

```sh
cd lean && lake build                  # checks every proof and Checks.lean, builds redline-lean
scripts/lean-difftest.sh [GUARD DATA.tsv]...   # from the repo root
```

## Files

| File | What |
|---|---|
| `Redline/Sum.lean` | `sum f n = Σ_{i<n} f i`: monotone, split, constant; `tabulate` |
| `Redline/Model.lean` | the guard over `Int`: `act`, windows, mean pool, head, `logit`, `flags` (docs/PLAN.md §3) |
| `Redline/Bound.lean` | the interval checker, mirroring `Certifier::bound` piece by piece; `radius`; `Certified` |
| `Redline/Soundness.lean` | the theorems |
| `Redline/Parse.lean` | reads `redline-guard v0` files |
| `Redline/Gadgets.lean` | the gadgets over F_p: constraints satisfied imply the integer operation |
| `Redline/Shape.lean` | `Shape`, its range widths, and `WellFormed` (= `Shape::validate`), which gives the gadgets room |
| `Redline/Claims.lean` | `modelOf shape weights`, one `Prop` per claim, and what VALID means |
| `Checks.lean` | axioms of every theorem, pinned; the parser on a hand-written guard |
| `Main.lean` | `redline-lean MODEL VECTORS`: recompute Rust's vectors with the Lean definitions |

## The theorem

```lean
theorem Model.certify_sound {σ : List Nat} {col : Columns} (hcol : col.Valid m σ)
    (hw : 0 < m.width) (x : Bytes) (hx : m.width ≤ x.size) (hflag : m.flags x = true)
    (d : Nat) : Certified m x σ (m.radius col x d)

def Certified (m : Model) (x : Bytes) (σ : List Nat) (d : Nat) : Prop :=
  m.flags x = true ∧ ∀ α : Bytes, α.size ≤ d → (∀ b, b ∈ α → b ∈ σ) → m.flags (x ++ α) = true
```

If the guard flags x, then no suffix over Σ of length at most the reported radius
evades it. The hypotheses are exactly the preconditions `Certifier::new` checks.
It depends on Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound`, and nothing else. `Checks.lean` pins that for every theorem here, so a
`sorry` or a new axiom fails `lake build`. (This README used to say `propext` and
`Quot.sound` only; `omega` brings in `Classical.choice`, and always did.)

Column bounds are a parameter: `Columns.Valid` only asks that `lo ≤ table[c][j][t] ≤ hi` for each t ∈ Σ.
- `certify_sound_exact_columns` instantiates them with the exact min and max, as the Rust checker does.
- The certificate circuit (docs/PLAN.md §4) commits to bounds and checks only those
  inequalities, so its committed bounds are admissible. The theorem covers the checker
  the circuit is designed to compute; that the circuit computes it is proven gadget by
  gadget (below) and tested as a whole, not proven as a whole.

Lemma ladder:
1. `act_mono`
2. `windowAct_inside`, `window_bounds`, `windowLo_suffix`
3. `sum_bounds`, `pool_bounds` (fixed, straddling and inside-suffix windows; floor division)
4. `hidden_bounds`, `head_bounds` (sign split)
5. `bound_sound` (positive lower bound, or fail-closed, means flagged)
6. `radiusFrom_spec`, `certify_sound`

## The claims

`Claims.lean` says what each proof of `redline prove` claims, as a `Prop` about a shape
`s` and a weight vector `w` in commitment order (`weights::values`):
`CertifiedClaim`, `CounterexampleClaim`, `AccuracyClaim`, `VerdictClaim` and
`RecommitClaim`, each about the guard `modelOf s w`.

VALID on commitment id `i` means `Valid commit i claim`: except with the proof system's
soundness error (about 2^-128), there are a well-formed `s`, a full `w` and salts whose
commitment has id `i`, and the claim holds of `(s, w)`. The shape is under the
existential because the id hashes it. Before that fix, `max_len` and the shifts came
from the commitment file, free of the root: the shape-swap forgery of review finding Z1.

`Valid.both`: if the commitment is binding, two valid claims on one id hold of one guard.
That's why a certificate and an accuracy claim can be read together
(`Valid.certified_and_accurate`).

## The gadgets

`Gadgets.lean` models a field element by an integer, and a constraint `a = b` by
congruence mod p = 2^64 − 2^32 + 1 (`Cong`). For each gadget of
`crates/redline-circuit/src/gadgets.rs`, the hypotheses are the constraints it emits,
and the conclusion is the integer operation:

| Lemma | Gadget | Gives |
|---|---|---|
| `bits_sound` | `bits(x, n)` | x stands for an integer in [0, 2^n) |
| `signed_range_sound` | `signed_range(x, n)` | x in [−2^(n−1), 2^(n−1)), and the top bit is [x ≥ 0] |
| `range_sound`, `range_pow_two_sound` | `range(x, 0, d)` | x in [0, d) |
| `floor_shift_sound` | `floor_shift(v, s, qbits)` | q = ⌊V / 2^s⌋, with its sign bit |
| `act_sound` | `act(v, s, qbits)` | the output is `act V s`, the model's clamp |
| `floor_div_sound` | `floor_div(v, d, qbits)` | q = ⌊V / d⌋ and V ≥ 0 |
| `select_sound` | `select(bit, a, b)` | `if bit then a else b` |

Each takes a `room` hypothesis: the gadget's integer values are less than p apart, so
congruence is equality. `Shape.lean` derives every room hypothesis from
`Shape.WellFormed`, which is `Shape::validate` check for check (`conv_room`,
`hidden_room`, `pool_room`). `Claims.lean` bounds the honest pre-activations of a guard
whose weights are in range (`windowPre_bound`, `hiddenPre_bound`), and
`conv_act_sound` puts the pieces together: on a well-formed shape, a satisfied `act`
gadget on a window pre-activation outputs `windowAct`.

## What links Lean to Rust

The theorem is about the Lean definitions. That the Rust code computes the same
functions is *tested*, not proven:
- `redline lean-vectors` exports Rust's logits, verdicts, per-length bounds and radii, on prompts, their short prefixes (padding), random suffixes, and inputs at and one past `max_len` (fail-closed), with bounds at the lengths where they start failing closed;
- it also exports the committed form, the shape and every weight in commitment order;
- `redline-lean` recomputes each vector with the Lean definitions, twice: on the parsed guard file, and on `modelOf shape weights`. The second pins the weight order the claims use to the one Rust commits.

`scripts/lean-difftest.sh` runs 9 random models (widths 1 to 3) and the same 9 saturated (weights scaled up and shifts down, so most activations clamp at 0 or 255), each over Σ = all bytes, printable, or `abc`, plus any guards given. On both deepset guards, every vector agrees, about 1,900 per guard per alphabet.

The link assumes Rust's i64 arithmetic never overflows, since Lean's `Int` can't. For
guards that pass `Model::validate` it doesn't: `PARAM_BOUND` keeps every intermediate
below 2^40 (docs/PLAN.md §3.3). The parser is checked on a hand-written guard whose logits
are worked out by hand (`Checks.lean`), so a wrong parse can't hide behind a matching
wrong Rust writer.

Mutation check (`mutants/55-…` to `70-…`, run by `scripts/mutants.sh`): 16 planted
bugs in the spec, the checker, the shapes, the parser and `modelOf` are all caught.
They recreate the original 19, which weren't kept.
- 14 by `lake build`: dropped bias, wrong window counts, missing sign split, a swapped head side, radius overcount, fail-closed one length early, an over-length input treated as benign, 52-bit weights in `WellFormed`, a misread table, a misread `w1`, and clamp at 254;
- 2 by the differential test: wrong pad byte, and flagging at z = 0.

The proof can't see those two, because each changes the spec without breaking anything the proof uses. The vectors are there to catch exactly that, by pinning the spec to Rust. Clamp at 254 used to be one of them: the checker's proof only needs `act` monotone. The gadget proof now pins the clamp, because the circuit's `act` gadget computes min(·, 255).

## Not covered yet

- The exact DP (`Method::Exact`) and the linear relaxation. Only the interval method is
  proven, and that is the one certificates in zero knowledge use.
- The circuit as a whole. The gadgets are proven one by one; how the circuits wire them
  (window counts, the straddling range, the contiguous radius run) is tested against
  honest witnesses and lying provers, not proven. The missing lemma is
  `Satisfied (ibp s x σ r) w → s.WellFormed → CertifiedClaim s w x σ r`, and likewise
  for the other claims.
- The commitment: `Binding` is assumed of SHA-256 and the Merkle tree, not proven.
- The Ligero argument itself.
