# Redline in Lean

A Lean proof that the interval certifier is sound, stated against an executable spec
of the guard. The spec is differential-tested against the Rust implementation.
Lean core only (v4.35.0), no Mathlib.

```sh
cd lean && lake build                  # checks every proof, builds redline-lean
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
It depends only on the axioms `propext` and `Quot.sound` (check with `#print axioms`).

Column bounds are a parameter: `Columns.Valid` only asks that `lo ≤ table[c][j][t] ≤ hi` for each t ∈ Σ.
- `certify_sound_exact_columns` instantiates them with the exact min and max, as the Rust checker does.
- The certificate circuit (docs/PLAN.md §4) commits to bounds and checks only those inequalities, so the same theorem covers what it proves.

Lemma ladder:
1. `act_mono`
2. `windowAct_inside`, `window_bounds`, `windowLo_suffix`
3. `sum_bounds`, `pool_bounds` (fixed, straddling and inside-suffix windows; floor division)
4. `hidden_bounds`, `head_bounds` (sign split)
5. `bound_sound` (positive lower bound, or fail-closed, means flagged)
6. `radiusFrom_spec`, `certify_sound`

## What links Lean to Rust

The theorem is about the Lean definitions. That the Rust code computes the same
functions is *tested*, not proven:
- `redline lean-vectors` exports Rust's logits, verdicts, per-length bounds and radii, on prompts, their short prefixes (padding) and random suffixes;
- `redline-lean` recomputes each one with the Lean definitions.

`scripts/lean-difftest.sh` runs 27 random models (widths 1 to 3; Σ = all bytes, printable, or `abc`) plus any guards given. On both deepset guards, every vector agrees, about 1,500 per guard per alphabet.

Mutation check: 19 planted bugs in the spec and the checker are all caught:
- 16 by the proof, which stops compiling: dropped bias, wrong window counts, missing sign split, radius overcount, fail-closed one length early, an over-length input treated as benign, and others;
- 3 by the differential test: clamp at 254, wrong pad byte, and flagging at z = 0.

The proof can't see those three, because each changes the spec without breaking anything the proof uses. For example, with clamp at 254 the spec is still monotone. The vectors are there to catch exactly that, by pinning the spec to Rust.

## Not covered yet

- The exact DP (`Method::Exact`) and the linear relaxation. Only the interval method is
  proven, and that is the one certificates in zero knowledge use.
- Gadget soundness: satisfied constraints imply the outputs equal the reference ops. This
  needs field arithmetic, plus the no-wraparound bounds of docs/PLAN.md §3.3.
- The Ligero argument itself.
