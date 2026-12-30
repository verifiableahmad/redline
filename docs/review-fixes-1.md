# Fix plan for review findings 1

*2026-11-10. Plans the fixes for every finding in
[review-findings-1.md](review-findings-1.md). IDs (Z1, F3, ...) refer to that file.*

The work is in seven phases. Each phase leaves `cargo test`, `lake build` and
`scripts/lean-difftest.sh` passing and lands as its own commits.

## Decisions taken up front

1. **Formats go to v1, and v0 files are refused.**
   - Commitments, attestations, receipts and both kinds of secret file change header.
   - No v0 artifact is published anywhere, and reading v0 would keep the forgeries
     open.
   - Old guards just get committed again.
2. **A commitment's identity is a hash of everything it fixes.**
   - The definition is `id = SHA-256("redline-commitment-v1" ‖ params ‖ shape ‖ count ‖ root)`.
   - It lives in `redline-cli`, not in `redline-ligero`, because Ligero's
     `VectorCommitment` is generic and shouldn't know about `Shape`.
   - Attestations, receipts and the report all refer to `id` instead of `root`.
3. **The verifier accepts only `Params::DEFAULT`.**
   - A list of accepted params can come later.
   - A floor on soundness bits would be more flexible, but it depends on the bound,
     which isn't derived until phase 4.
4. **The soundness target is 128 bits.** The configuration is chosen in phase 4, after
   the bound is derived. Until then, the printed figure says which lemma it assumes.
5. **Receipts don't gain a signed time.** A time the lab signs is still only the lab's
   word. Priority comes from an external log, and the docs say so.

## Phase 1: stop the forgeries (Z1, F3)

Highest priority. It's small, and every later phase builds on the v1 formats.

**`crates/redline-circuit/src/shape.rs`**
- Add `Shape::validate(&self) -> Result<(), String>`:
  - `1 ≤ width ≤ MAX_WIDTH`;
  - `1 ≤ channels, hidden ≤ MAX_DIM`;
  - `width ≤ max_len ≤ MAX_LEN`;
  - `conv_shift, shift1 ≤ MAX_SHIFT`;
  - `weight_bits ≤ 21`, which is `PARAM_BOUND` = 2^20.
- Compute every derived width with `checked_mul` and `checked_shl`, and require each one
  to stay at most `MAX_RANGE_BITS`, set well below 62 (say 48).
  - This makes `conv_q_bits`, `hidden_q_bits` and `logit_bits` total functions on
    valid shapes. Return `Result` or document that they need a validated shape.
- Tests:
  - the review's hostile shape is rejected (`weight_bits 52, channels 32, hidden 1`);
  - `Shape::of` passes `validate` for every random model that `Model::check` accepts;
  - the boundary values pass, and one past each fails.

**`crates/redline-circuit/src/gadgets.rs:23`**
- Keep the assertion, as a last line of defence. With validation in place, no
  public input can reach it.

**`crates/redline-cli/src/zk.rs`**
- Changes to `commitment_from_text`:
  - Header `redline-commitment v1`.
  - Parse into `u32` and `usize` with `try_from`, not `as`. Today
    `weight_bits = 2^32 + 5` silently becomes 5.
  - Call `shape.validate()`.
  - Require `params == Params::DEFAULT`.
- Add `Commitment::id()`, as decided in decision 2. Print it in `commit`, and add an
  `id` line to the commitment file that is recomputed and checked on read.
- Attestations: `weights_root` becomes `commitment <id>`.
  - `verify_attestation` (`zk.rs:504`) compares ids.
  - For a recommit, compare `new.id()` against the attested new id. That replaces the
    field-by-field check at `zk.rs:513`.
- `SHARED_ASSUMPTIONS` (`zk.rs:207`): build the soundness line from `c.wc.params`.
  Phase 4 replaces the formula.
- Remove the statement and assumption text from `.att` files, or keep it with a note
  that it isn't signed. Either way, `verify` already prints text it derives itself.

**`crates/redline-cli/src/report.rs`**
- The overlay matches on `id` (lines 101, 108, 183 and 194, and `--commitment` at line 286).
- Check that `--model` matches `--commitment`: recompute `Shape::of` and the weight
  count, and refuse on a mismatch. The root can't be recomputed without the secret, so
  the shape and count are what can be checked.

**`crates/redline-cli/src/receipt.rs`**
- The message domain becomes `redline-receipt-v1`, and the message signs the commitment
  `id` instead of the root (`receipt.rs:92-100`, `182`, `131-135`).

**`crates/redline-model/src/io.rs:2`**
- Fix the comment so it says the commitment binds the weight vector, while the shape is
  bound through `Commitment::id`.

**End-to-end tests: new `crates/redline-cli/tests/forgeries.rs`**
- Run the built binary through `env!("CARGO_BIN_EXE_redline")` with `std::process::Command`
  on a tiny trained or random guard.
- Replay the two forgeries, and expect both to be rejected:
  - **Shape swap:** edit `max_len` in the commitment, keeping the old `id` line, then
    run `verify`. It must fail with "id mismatch". Edit `max_len` and drop the `id`
    line instead, and the attestation must fail because it names a different `id`.
  - **Weak params:** a commitment with `params 2 2 1 1 1` is refused on read.
- Add the hostile shape, and check the verifier rejects it without panicking.
- Add the honest path: `commit`, `prove`, then `verify` gives `VALID`. That's the first
  CLI test that runs end to end.

Commits:
- `circuit: add shape validation with checked widths`
- `cli: bind params and shape into a v1 commitment id and pin params`
- `cli: add end-to-end tests replaying the shape and params forgeries`

## Phase 2: safe secret state (Z9, and the proof-budget sibling at zk.rs:457)

**New `crates/redline-cli/src/state.rs`, standard library only**
- `lock(path) -> Lock`:
  - Create `path.lock` with `OpenOptions::create_new`. Remove it on `Drop`.
  - If the lock file already exists, fail with "another process holds the lock; delete
    PATH.lock if none does". Use no PID heuristics.
- `write_atomic(path, bytes, private: bool)`:
  - Write a temporary file in the same directory, call `sync_all`, rename it over the
    target, then `sync_all` the directory.
  - With `private`, create the file with mode 0600 through `OpenOptionsExt`
    (`#[cfg(unix)]`).
- `zk::write` stays for public artifacts. Every secret write goes through
  `write_atomic(.., true)`: `zk.rs:142` and `457`, and `receipt.rs:188-190`.

**Hold the lock across the whole operation**
- **Receipts:** read the state, advance `next`, write it atomically, sign, then release
  the signature (`receipt.rs:173-190`). The order "write before release" stays, and it
  now holds across processes.
- **Proofs:** read `proofs`, check the budget, write `proofs + 1` atomically, then prove
  (`zk.rs:439-465`).

**v1 secret files**
- The `proofs` line becomes required, so a missing line is an error, not 0
  (`zk.rs:171`).

**Tests**
- Two threads call the receipt path on one secret. One succeeds and the other gets
  "lock held", or they run one after the other. They never sign with the same leaf.
- Secret files are created with mode 0600.
- A crash simulated between the write and the rename leaves either the old file or the
  new one, never a truncated file.

Commit: `cli: add locked atomic private writes for signing and commitment secrets`

## Phase 3: test zero knowledge and binding across proofs (Z5, Z6)

All three tests below use the `SMALL` params in `crates/redline-ligero`.

**Z5a. The randomness must be there**
- Fix the weights and the statement, and prove 200 times with fresh randomness.
- Every opened weight-column value at a fixed position, and every coefficient of the
  code-test and linear-test responses, must take more than one value across the runs.
  Also run a simple uniformity check, such as the bucket counts of the top bits.
- With the randomness removed, these values are constant, so the test fails.

**Z5b. Pin the budget formula with linear algebra**
- For one weight row, collect the evaluation points opened by P proofs.
- Check that the message values are still undetermined while P·t ≤ k − ℓ: the matrix
  mapping a degree-below-k polynomial to its ℓ message values plus the opened
  evaluations has rank below k.
- Check that one proof past the budget makes them determined.
- This checks `proofs_per_commitment` itself, not just its arithmetic.

**Z5c. The mutant is caught**
- Add the zeroed-randomness change (row padding and mask rows) as a mutant in phase 7.
  Z5a must catch it.

**Where the randomness comes from**
- Document per-proof randomness in `crates/redline-ligero/src/lib.rs`: what is drawn
  from OS randomness and what is derived from the commitment seed.
- If any proof mask derives from the commitment seed, give it fresh OS randomness for
  each proof.
- Add the simulator sketch to PLAN.md §6.2: which values are uniform, which are fixed
  by the statement, and why the two masks have the right distribution.

**Z6. Two-faced weight matrix**
- Extend `Tamper` with a hook that builds the external weight matrix with half its
  columns encoding W1 and the other half encoding W2.
- A proof about W1 and a proof about W2 must not both verify. Across many seeds, the
  count that verifies must be zero.
- Write the argument in PLAN.md §6.2: the code test covers the external rows, the
  column check then gives proximity, and unique decoding fixes the weights shared by
  every proof.

Commits:
- `ligero: add hiding tests for openings, responses and the proof budget`
- `ligero: add a two-faced weight matrix test for binding across proofs`

## Phase 4: soundness level (Z2, Z3, Z4)

1. **Derive the full bound in PLAN.md §6.2.**
   - The column term, with the proximity lemma named and both the d/3 and d/4
     versions.
   - The field terms for the code, linear and quadratic tests at σ = 3 over the base
     field.
   - Merkle binding.
   - The Fiat-Shamir loss, written as "ε × the prover's hash budget", with a stated
     budget such as 2^64.
2. **Add `Params::soundness_bits(&self) -> f64`** in `redline-ligero`, implementing
   that formula using the conservative lemma.
   - `verify` prints the value it computes.
   - Phase 1's pin can then become "accept any params with `soundness_bits ≥ 128`".
3. **Choose a configuration and measure it** on the deepset guard: prove time, proof
   size and budget. The candidates, using the conservative d/4 column term:

   | Config | Column bits | Budget (k − ℓ)/t | Cost |
   |---|---|---|---|
   | current: rate 1/4, t = 189 | about 57 | 10 | none |
   | rate 1/4, t = 428 | 128 | 4 | about 2.3× column openings |
   | rate 1/8, t = 360 | 128 | 5 | about 2× encoding work and one more Merkle level |
   | rate 1/4, t = 189, plus 20 bits of proof of work | about 77 | 10 | the prover grinds about 2^20 hashes |
   | ℓ = 1024, rate 1/4, t = 428 | 128 | 7 | twice the rows, so larger proofs |

   The numbers come from the arithmetic in review-findings-1.md. Recompute them once
   the lemma is fixed.
   - **Recommendation:** proof of work plus a moderate increase in t, for example 20
     bits and t ≈ 360 at rate 1/4, which keeps the budget near 5. Decide on measured
     numbers.
   - **Proof of work:** a grinding nonce absorbed into the transcript just before the
     column squeeze. The verifier checks that the leading bits are zero.
4. **Z4. Challenges:**
   - Fix PLAN.md:217-219 and COMPONENTS.md:223-226.
   - Delete `ext.rs`, `Fp3`, `challenge_fp3` and `absorb_fp3s`. They're used only in
     tests (`redline-crypto/src/lib.rs:15`, `transcript.rs:15, 52, 85`).
   - Extension-field challenges with σ = 1 would make proofs smaller, but that's an
     optimization, not a fix.

Commits:
- `ligero: add a soundness estimate from params and print it in verify`
- `ligero: add proof-of-work grinding before the column challenge`, if chosen
- `crypto: remove the unused cubic extension`

## Phase 5: Lean (F2, then F1, then F4)

**F2. New `lean/Redline/Claims.lean`, small and done first**
- Add a `Shape` structure with the same seven fields as Rust.
- Add `modelOf (s : Shape) (w : List Int) : Model`, following the weight order in
  `weight_values` (`zk.rs:127`) and `io.rs`.
- Define one `Prop` per claim over `(s, w)`, each quantifying over the model
  `modelOf s w`:
  - `CertifiedClaim s w x σ r := Certified (modelOf s w) x σ r`;
  - `CounterexampleClaim s w x σ a`: there is an α in Σ^a with
    `flags x ∧ ¬ flags (x ++ α)`;
  - `AccuracyClaim s w prompts F`: at most F of the prompts are flagged;
  - `VerdictClaim s w input v`.
- Document in a comment, and in PLAN.md §7, what a `VALID` result means: with
  overwhelming probability, there is a `w` such that `Commit(s, w)` has the attested id
  and the claim holds of `(s, w)`.
  - The quantifier covers `s` because the id binds it. That's exactly what Z1 fixes.
- Difftest: `lean-vectors` exports `(shape, w)` and Lean rebuilds the model through
  `modelOf`. This checks the weight order against `Parse.lean`.

**F1. Gadget lemmas, the largest piece of work**
- Model the field as `Int` with constraints holding modulo p: an equation `a = b` in
  the field becomes `a % p = b % p`, with p written out as a literal.
- Prove, for each gadget, "constraints satisfied, plus the range hypotheses, imply the
  reference operation". The order:
  1. `bits` and `signed_range`: a bit decomposition with the top bit as sign gives the
     value in range.
  2. `floor_shift`: `v ≡ q·2^s + r`, `r < 2^s`, `|q| < 2^b`, `|v| < 2^c` and
     `2^(b+s) + 2^c < p/2` together give `q = v / 2^s`.
  3. `act`, `floor_div` and `select`.
- Each lemma's range hypotheses come from a `Shape.WellFormed` predicate that matches
  phase 1's `Shape::validate`. Name the Rust and Lean checks after each other.
- The circuit's structure (window counts, straddling ranges, the radius run) stays
  tested for now. Add it to "Not covered yet" in that form.
- Reword lean/README.md:40, PLAN.md:498-500 and COMPONENTS.md:437-439 as
  review-findings-1.md says.

**F4. Hardening the link**
- Add a Lean `#guard_msgs` check or a script for `#print axioms`, run by
  `lean-difftest.sh`.
- Add random models that saturate and inputs past `max_len` to the difftest.
- Add a round-trip test for `Parse.lean` on a hand-written model file.
- State the i64 assumption in lean/README.md.

Commits:
- `lean: add claim definitions over committed shapes and weights`
- `lean: add soundness of the range and floor-shift gadgets`, and so on for each gadget
- `lean: add axiom check and saturation cases to the difftest`

## Phase 6: docs and statements (Z7, Z8, F5, F6)

- **F5:**
  - Add the claim assumption "the deployment rejects inputs longer than max_len bytes".
  - In `Claim::describe` for `certified`, add "of which N lengths are fail-closed",
    where N = max(0, r − (max_len − |x|)).
  - Optionally add a `--no-fail-closed` flag to `prove` that refuses such claims.
- **F6:**
  - Label the README results table: "exact DP; interval radii are 411 and 1008, and
    only those are Lean-checked and provable".
  - The report says "machine-checked" only for interval-method cells. Otherwise it says
    "computed, not proven".
- **Z7:** in README Limits, say that a commitment "reveals nothing beyond the
  statements". Verdict claims and receipts are oracle queries.
- **Z8:** in README:4-5 and 14-16, say the attack is hidden from the public. In modes 1
  and 2 the lab sees it.
- **Z9:** "priority once logged" in PLAN.md:449-450 and COMPONENTS.md:409-410.
- Apply the rest of the corrections table in review-findings-1.md.
- Add a "Status" line at the top of review-findings-1.md linking each finding to the
  commit that fixed it.

Commit: `docs: correct soundness, hiding and priority claims from review 1`

## Phase 7: reproducible mutation testing (F7)

- Add a `mutants/` directory holding one `git diff` patch per planted bug. The first
  line of each patch is a comment naming the command expected to fail, such as
  `cargo test -p redline-circuit`, `lake build` or `scripts/lean-difftest.sh`.
- Add `scripts/mutants.sh`. For each patch it runs `git apply`, runs the command,
  expects a failure, then runs `git apply -R`. It prints a table and exits non-zero if
  any mutant survives.
- Recreate the 48 + 7 + 19 mutants from PLAN.md, as far as they can be recovered, and
  add the new ones:
  - zeroed randomness (Z5);
  - shape validation removed (F3);
  - the `id` comparison removed (Z1);
  - the lock removed (Z9).
- Mark the two equivalent signature mutants as expected survivors.

Commit: `scripts: add mutant patches and a runner for the mutation claims`

## Order and size

| Phase | Findings | Size | Blocks |
|---|---|---|---|
| 1 | Z1, F3 | about a day | everything: the formats change |
| 2 | Z9 | half a day | none |
| 3 | Z5, Z6 | about a day | phase 4's reasoning about masks |
| 4 | Z2, Z3, Z4 | 1–2 days, mostly the derivation and measurements | phase 6's numbers |
| 5 | F2, F1, F4 | F2 half a day; F1 several days | none |
| 6 | Z7, Z8, F5, F6 | half a day | none |
| 7 | F7 | about a day | none |

Phases 1 and 2 are the ones that matter before anyone else uses the tool. Phase 5's F2
should come early too: it's small, and it gives every later claim a precise meaning to
be tested against.
