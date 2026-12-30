# Review findings 1: formal verification and zero knowledge

*2026-11-05. Scope: what README.md, PLAN.md, COMPONENTS.md, ARCHITECTURE.md and
lean/README.md say about the proofs, checked against the Lean files and the code in
`redline-circuit`, `redline-ligero`, `redline-crypto` and `redline-cli`.*

Each finding is marked by how it was established:

- **Ran**: reproduced with the stock `redline` binary or a scratch copy of the repo.
- **Read**: from reading the code and docs.
- **Arithmetic**: computed here, or taken from the literature. It needs checking
  against the paper before anyone relies on it.

## Status

Fixed per docs/review-fixes-1.md, one branch per phase (`fix/phase-1-…` to `fix/phase-7-…`). `scripts/mutants.sh` checks that each fix is tested: removing it makes a test fail.

| Finding | Fixed by | What changed |
|---|---|---|
| Z1 | c351838, a40d560, 8b25e8a | the commitment id hashes params, shape, count and root; attestations and receipts name it; params are accepted only at 128 bits or more; forgery tests |
| Z2 | 571a50c, 78851ad | `Params::soundness_bits` computes the whole bound (both terms, the d/4 lemma) and PLAN.md §6.2 derives it |
| Z3 | 571a50c, 48e327e, 78851ad | 20 bits of proof of work before the column squeeze, t = 361: about 128 bits against a grinding prover |
| Z4 | 06ce385, 78851ad | the unused cubic extension is gone; docs say base-field challenges, σ = 3 |
| Z5 | 08b3059, 73e7ebc | `zk_tests.rs` tests the masks and the per-row randomness; a zeroed-randomness mutant fails them; simulator sketch in PLAN.md §6.2 |
| Z6 | 08b3059, 73e7ebc | the budget's rank condition and a two-faced weight matrix are tested; binding across proofs is argued in PLAN.md §6.2 |
| Z7 | d652650 | README Limits, PLAN.md §6.2 and COMPONENTS.md: hidden means nothing beyond the statements; verdicts and receipts are queries |
| Z8 | d652650 | README, PLAN.md and COMPONENTS.md say the attack is hidden from the public, not from the lab |
| Z9 | 652be34, d652650 | `receipt` and `prove` lock the secret and write it atomically with mode 0600; docs say "priority once logged" |
| F1 | b52669e, 9d61b5d, 8501a26 | `Gadgets.lean` proves each gadget sound given room below p; `Shape.lean` derives the room from `Shape.WellFormed`; wording fixed, the whole-circuit lemma listed as missing |
| F2 | 8156bad | `Claims.lean`: `modelOf`, one `Prop` per claim, `Valid` (what VALID means) and `Valid.both` |
| F3 | c351838, 9d61b5d | `Shape::validate` rejects shapes outside the limits; `Shape.WellFormed` is the same check in Lean |
| F4 | 04b16d0, 8c51962, 8501a26 | axioms pinned in `Checks.lean` (they include `Classical.choice`, which the README had left out); the parser tested on a hand-written guard; saturated models, over-length inputs and `modelOf` in the difftest; the i64 assumption stated |
| F5 | 2fed584, d652650 | certified attestations carry a fail-closed assumption and count the fail-closed lengths |
| F6 | 5e59893, d652650 | the README labels exact-DP and interval radii; the report calls only interval cells machine-checked |
| F7 | 73565c3, 7732be5, c488eba, and this commit | `mutants/` holds 70 patches (47 Rust, 7 signatures, 16 Lean), each naming the command that must fail; `scripts/mutants.sh` runs them. 68 are caught; the 2 survivors are the known equivalent signature mutants. Three survivors found on the way got new tests |

## Summary

The math that the Lean proof covers is sound. The proof system as implemented has no
break that I found. The problems are in what a `VALID` result is taken to mean, and in
the links of the proof chain that nobody has proven or tested.

1. **A `VALID` proof has no formal statement.** No Lean `Prop` says what a verified
   attestation asserts about `C_G`. Both forgeries found in this review sit in that gap
   (Z1, F2).
2. **The verifier trusts parameters the prover chooses.** Ligero params and the guard's
   `Shape` come from the commitment file and aren't pinned or bound to the root
   (Z1, F3).
3. **The 2^-78 figure covers only the column check.** It depends on which proximity
   lemma you apply. Under Fiat-Shamir, a prover can grind it offline (Z2, Z3).
4. **Zero knowledge is argued informally and has no test.** The project's own
   architecture says hiding must be verified, not assumed (Z5).
5. **The docs say the Lean theorem "covers what the circuit proves".** It covers the
   checker the circuit is meant to compute. The link between circuit and checker is
   tested but not proven (F1).

## The proof chain, link by link

What has to hold for "verify printed `VALID`" to mean "no suffix of length at most r
evades the committed guard on x":

| # | Link | Status |
|---|---|---|
| 1 | The verifier accepts, so a witness exists (knowledge soundness of Ligero with Fiat-Shamir) | Paper result, not re-derived. The parameters aren't pinned (Z1), and the bound counts only one term (Z2) |
| 2 | The witness is bound to the weights in `C_G`, and the same weights are used across proofs | Merkle binding holds. That shape and params are part of `C_G` fails (Z1). Cross-proof uniqueness isn't argued (Z6) |
| 3 | A satisfied circuit computes the interval checker over the integers (gadget soundness, no wraparound) | Tested only, and Shape isn't validated (F1, F3) |
| 4 | The interval checker is sound (`certify_sound`) | **Proven in Lean** |
| 5 | The Lean model is the Rust model the lab deploys | Differential-tested (F4) |
| 6 | The deployment rejects inputs longer than `max_len` instead of truncating them | Assumed, not stated (F5) |

Only link 4 is machine-checked. The docs present it as covering links 3 and 4 together.

## Zero-knowledge findings

### Z1. The verifier accepts any params and any Shape the commitment file declares (Ran)

- **Docs:** `C_G` = (params, shape, count, root) (PLAN.md:280-282, COMPONENTS.md:354-356).
  `verify` "needs only `C_G`, the attestation and the proof" (PLAN.md:368).
- **Code:**
  - The root binds only the vector: `VectorCommitment::to_bytes` is params, root and
    count (`crates/redline-ligero/src/matrix.rs:74-79`). The shape goes into each
    proof's statement (`ibp.rs:33`), so a proof is bound to the shape it declares.
    Nothing binds that shape to the root.
  - `Params::validate` is structural only (`crates/redline-ligero/src/lib.rs:73-87`). It
    has no minimum for `t` or `sigma`.
- **Reproduced with the stock CLI:**
  - **Shape swap:** I set `max_len` to 3 in both the model file and the commitment's
    shape line, keeping the same root. `prove --claim certified --radius 1000` then
    verified `VALID` on a prompt the real guard scores benign. Every length over
    `max_len` adds no constraints (`ibp.rs:73`), so the claim is vacuous but verifies.
  - **Weak params:** with `params 2 2 1 1 1` in the commitment, I forged a radius-24
    certificate on a prompt whose true interval radius is 8. It took 11 attempts with
    the `prove_tampered` hook. `verify` still prints the hard-coded "about 2^-78
    (t = 189 columns)" (`crates/redline-cli/src/zk.rs:207`).
- **Why it matters:**
  - R6 pairs a certificate with an accuracy claim on the same `C_G`, so that a guard
    that flags everything can't look robust (PLAN.md:69-71, 356-358). The pairing
    compares roots only, so both proofs can declare different shapes under one root.
  - The report overlay matches on root alone as well (`report.rs:183`).
- **Fix:**
  - Make the commitment's identity `H(params ‖ shape ‖ count ‖ root)` and compare that
    identity in `verify`, `evasion` and `report`.
  - Pin `Params::DEFAULT`, or set a floor on soundness bits, in the verifier.
  - Derive the assumption text from the actual params.
  - Fix the stale comment at `crates/redline-model/src/io.rs:2`, which says the model
    file is "the byte string a weight commitment will hash".

### Z2. The 2^-78 soundness figure counts one term, under one choice of lemma (Arithmetic)

- **Docs:** "all 189 miss with probability about (3/4)^189, roughly 2^-78"
  (COMPONENTS.md:328-332, PLAN.md:283-284, README.md:159).
- **The bound has several terms.** The Ligero error is a sum:
  - **Column check:** (1 - e/n)^t, where e is the proximity parameter.
  - **Field terms:** for the code, linear and quadratic tests, each about
    (degree / |F|)^σ. With base-field challenges and σ = 3, these come to about
    (2^14 / 2^64)^3 ≈ 2^-150. That's fine, but the docs should say so.
  - **Hashing:** SHA-256 collision resistance for the Merkle trees.
- **(3/4)^189 assumes e = n/4.** Here d = n - k + 1 = 12,289, so n/4 is about d/3. The
  original Ligero analysis of the interleaved code test needs e < d/4, if I remember it
  correctly. With e = d/4 the column term is (1 - 3072/16384)^189 ≈ **2^-56.6**. Later
  proximity-gap results allow d/3 and beyond.
- **Fix:**
  - Name the lemma used and derive the whole bound in PLAN.md §6.2.
  - Compute the printed assumption from `Params`.

### Z3. Fiat-Shamir: the docs say grinding is impossible, and the security target is low (Read, Arithmetic)

- **Docs:** "Since the prover can't predict the hash before committing, it can't cheat
  any more than with a live verifier" (COMPONENTS.md:240-242). That's false for a
  non-interactive proof.
- **Grinding:** a cheating prover can re-salt one Merkle leaf, recompute the root and
  redraw the columns, offline, as often as it likes.
  - The success probability is about (attempts) × (the per-attempt error).
  - At 2^-78, an attacker with 2^60 hashes succeeds with probability around 2^-18.
  - At 2^-57 (Z2), the attack is within reach of a GPU cluster: about 2^61 hashes at
    roughly 14 hashes per attempt.
- **Fix:** aim for 128 bits. The options:
  - **More columns:** t = 309 under the d/3 analysis, or t = 428 under d/4. That cuts
    the proof budget (k - ℓ)/t from 10 to 6, or to 4.
  - **Proof of work:** add a grinding step before the column squeeze, as STARK provers
    do. Each bit of work adds one bit of security cheaply, and the budget is untouched.
  - **More randomness per row:** lower ℓ (more random slots per row) so the budget
    survives a larger t.

### Z4. The docs say challenges come from a cubic extension; the code draws them from the base field (Read)

- **Docs:** PLAN.md:217-219 and COMPONENTS.md:223-226 say challenges come from
  F_p³, about 192 bits.
- **Code:**
  - `protocol::expand` draws base-field elements (`crates/redline-ligero/src/lib.rs:167-168`),
    and soundness comes from σ = 3 independent repetitions.
  - `ext.rs`, `challenge_fp3` and `absorb_fp3s` are used only in tests.
- **Impact:** the field terms are still about 2^-150, so this isn't a soundness bug.
  But the docs describe a protocol that isn't the one implemented.
- **Fix:** correct both passages. Either delete `ext.rs` or switch to extension-field
  challenges with σ = 1, which makes the proofs smaller.

### Z5. The zero-knowledge argument is informal and nothing tests it (Ran)

- **Docs:** "as long as t ≤ k − ℓ those look uniformly random. The polynomials in step
  4 are masked with extra random rows" (COMPONENTS.md:334-337).
- **The project's own rule:** ARCHITECTURE.md:325 makes "Hiding is verified, not
  assumed" the first criterion for any backend.
- **What happened:** on a scratch copy, I zeroed every row's random padding and every
  mask row. All 121 tests still passed.
- **What's missing:**
  1. A written simulator, saying which values are uniform, which are fixed by the
     statement, and why the quadratic-test mask (zero on the message points) and the
     linear-test mask (Σ_H = 0) have the right distribution.
  2. A test that fails when randomness is removed. Here is a cheap one with small
     params. Commit to two different weight vectors with the same shape. Prove the same
     true statement about each. Check that the opened weight columns and the test
     polynomials don't tell the two apart: they pass a uniformity test, and the
     openings are independent of the weights. The zeroed-randomness mutant must fail
     it.
  3. A statement on where per-proof randomness comes from: OS randomness or the
     commitment seed. Proof masks derived from the commitment seed would repeat across
     proofs and cancel.

### Z6. Using the same weights across proofs isn't argued (Read)

- **The claim:** the R6 pairing (a certificate plus accuracy) and `recommit` both
  assume every proof against `C_G` uses the same weights.
- **What that needs:** the committed weight matrix must be close to a single codeword
  (unique decoding), and each proof's code test must cover the external weight rows.
  Otherwise a "two-faced" matrix could be read as W1 by one proof and W2 by another,
  depending on which columns are opened.
- **Status:** I found no break. The column check should catch this with high
  probability, but neither the docs nor any test says so.
- **Fix:**
  - Add the argument to PLAN.md §6.2.
  - Add a `prove_tampered` test with a weight matrix built to agree with W1 on half
    the columns and with W2 on the other half. Two proofs about it must not both
    verify.

### Z7. "Hides the weights" really means "reveals nothing beyond the statements" (Read)

- **Docs:** README.md:4-5 and 154-155 say each commitment hides the weights for about
  10 proofs.
- **What zero knowledge actually gives:** it hides everything except what the
  statements reveal, and the statements reveal a lot.
  - A `verdict` claim on an input the lab or a client picks is an oracle query.
  - Receipts sign up to 1,024 more verdicts per key.
  - The (k - ℓ)/t budget bounds only what the column openings leak, not what the
    statements leak.
- **Fix:** say so in the Limits section. Model extraction through the verdict oracle is
  outside zero knowledge entirely.

### Z8. The attack is hidden from the public, not from the lab (Read)

- **Docs:** README.md:4-5 and 14-16 say a red teamer can prove an evasion without
  publishing the attack.
- **Code:**
  - `prove --claim counterexample` needs the lab's model and commitment secret
    (`zk.rs:439-441`), so in mode 1 the red teamer has to give α to the lab.
  - In mode 2 the lab's oracle sees the input.
  - Hiding α from the lab is mode 3, which is a stretch goal (PLAN.md:406).
- **Fix:** state who α is hidden from.
- **What works well:** opening by full re-encoding is sound. `redline open` recomputes
  the whole matrix from α and the seed, so the revealed α is exactly the one committed.

### Z9. Receipt docs: priority and statefulness (Ran, Read)

- **Priority:** PLAN.md:449-450 and COMPONENTS.md:409-410 describe receipts as
  establishing priority.
  - The signed message has no time or identity field (`receipt.rs:92-100`).
  - A benign receipt for some longer input proves little before disclosure, because
    any long benign text gets one.
  - Priority needs an external timestamp, such as a transparency log.
- **Statefulness:** "The secret's `next` leaf is written before a signature is
  released" (PLAN.md:418-419). That holds within one process, not across processes.
  - Two concurrent `receipt` runs both signed with one-time key 0, different messages
    with different verdicts, and the file ended at `next 1` (Ran).
  - `receipt.rs:173-190` reads the state, signs for about 1.2 s, then writes, with no
    lock.
  - Two WOTS+ signatures on one leaf weaken that leaf's one-time security a great deal.
- **Fix:**
  - Lock the signing state, write it atomically (temp file, `sync_all`, rename), and
    create secret files with mode 0600.
  - Change the docs' "priority" to "priority once logged".

## Formal-verification findings

### F1. "The same theorem covers what the circuit proves" overstates it (Read)

- **Docs:**
  - lean/README.md:40: "The certificate circuit ... checks only those inequalities, so
    the same theorem covers what it proves."
  - The same claim appears at PLAN.md:498-500 and COMPONENTS.md:437-439.
- **What's actually true:**
  - `Columns.Valid` being a parameter means the theorem holds for *any* valid column
    bounds. That's a good design: it makes the circuit's committed bounds admissible.
  - For the theorem to cover the circuit, though, a satisfied circuit must compute
    `Model.bound` with those columns. That needs three things:
    1. gadget soundness;
    2. no wraparound in the field;
    3. the circuit's structure (window counts, the straddling range, the contiguous
       radius run) matching `Bound.lean`.
  - None of these is proven. Item 3 is covered by a completeness test with honest
    witnesses on 40 random models. Items 1 and 2 are covered by the lying-prover
    strategies someone thought of.
- **Fix:**
  - Reword it to: "covers the checker the circuit is designed to compute; the circuit
    is tested against it".
  - Add the missing lemma to "Not covered yet":
    `Satisfied (ibp shape x σ r) w → Shape.WellFormed shape → certified-at-every-length (modelOf shape w) x σ r`.

### F2. No ZK claim has a formal definition (Read)

- **Docs:** ARCHITECTURE.md:73 and 278 make "each claim has a Lean definition" a design
  principle. Redline defines only the checker's `Certified m x σ d`
  (`lean/Redline/Bound.lean:150`).
- **What's missing:** a definition for `certified`, `counterexample`, `accuracy`,
  `verdict` and `recommit` as statements about a *commitment*.
- **Why it matters:** writing even one down exposes Z1. A sketch:

  ```lean
  def CertifiedClaim (C : Commitment) (x : Bytes) (σ : List Nat) (r : Nat) : Prop :=
    ∃ m : Model, Opens C m ∧ Certified m x σ r
  ```

  `Opens C m` has to say which fields of `m` the commitment fixes. `Model` includes
  `maxLen`, `convShift` and `shift1`, but the root fixes only the tables and weights.
  So as built, `Opens` would leave those three free. That is the shape-swap forgery,
  stated as a definition.
- **Fix:**
  - Add a `Claims.lean` with one `Prop` per claim and `Opens` covering the full shape.
  - Add a comment in `zk.rs` pointing at it.

### F3. The no-wraparound bound holds for honest models but isn't checked for declared shapes (Read, Arithmetic)

- **Docs:** "every intermediate below 2^40 ... no wraparound in a 64-bit proof field"
  (PLAN.md:104-107). "All values stay below 2^41 in magnitude" (PLAN.md:232-233).
- **Code:**
  - Those bounds come from `PARAM_BOUND` and the shape limits in `redline-model`,
    which the model loader enforces.
  - The circuit sizes its ranges from the declared `Shape`
    (`crates/redline-circuit/src/shape.rs:63-80`). The verifier builds the circuit from
    the commitment file, and nothing checks that `Shape` respects those limits.
  - The only guard is `assert!(nbits <= 62)` at `gadgets.rs:23`. It panics the
    verifier instead of rejecting.
- **A declared shape can break it:**
  - Take `weight_bits 52, channels 32, hidden 1`. Then
    `hidden_q_bits` computes (1 + 255·32)·2^52 ≈ 2^65.
  - That overflows i64 in `shape.rs:68`: a panic in debug builds, a silent wrap in
    release builds.
  - The honest hidden pre-activation also exceeds p, so the field value no longer
    equals the integer value.
  - Not built. It's derived from the code.
- **Fix:**
  - Add `Shape::validate`: every dimension within the `MAX_*` limits,
    `weight_bits ≤ 21`, shifts within `MAX_SHIFT`, and every derived width with a
    comfortable margin below 63. Use checked arithmetic and return `Err`.
  - Call it in `commitment_from_text`.
  - This is exactly the `Shape.WellFormed` hypothesis that the gadget lemma in F1 will
    need, so write it once and use it in both places.

### F4. The Lean model and the Rust model are linked by tests (Read)

The docs are honest about this (lean/README.md:52-57). Four additions would make the
link stronger:

- **i64 vs `Int`:** the Lean model has no bounds on its parameters and runs over
  `Int`, while Rust uses i64. The theorem carries over to Rust only while nothing
  overflows, which `PARAM_BOUND` ensures for loaded models. State it as an assumption
  of the link.
- **The difftest's coverage:** it runs widths 1 to 3, and three of the 19 mutants are
  caught only by vectors. Add saturating and over-length cases to the random models
  too, not only to the real guards.
- **Axioms in CI:** add a CI step that runs `#print axioms Redline.Model.certify_sound`
  and fails on anything beyond `propext` and `Quot.sound`. Without it, a stray
  `sorry` or added axiom would go unnoticed.
- **The parser:** `Parse.lean` is part of what the difftest trusts. A wrong parse that
  matches a wrong Rust writer goes unseen. Add a round-trip test on a hand-written
  model file.

### F5. Fail-closed is part of the theorem but not stated as a deployment assumption (Read)

- **The theorem:** `Model.flags` returns `true` for over-length inputs, so
  `certify_sound` counts every over-length suffix as certified, and the circuit adds no
  constraints for those lengths.
- **The catch:** that matches a deployment only if it rejects long inputs. Many
  pipelines truncate instead. For those, every certified length past `max_len - |x|` is
  vacuous.
- **Fix:** add a claim-specific assumption, such as "the deployment rejects inputs
  longer than max_len bytes", and print how many of the certified lengths are
  fail-closed.

### F6. The headline numbers mix proven and unproven methods (Read)

- **The numbers:**
  - The README's results, 417 and 1009 in README.md:141-146, are exact-DP radii
    (PLAN.md:606-608).
  - The exact DP is the default method in `bracket` and `report`.
  - Lean and the circuit cover only the interval method (411 and 1008).
- **The page:** the report text says the certifier is machine-checked.
- **Fix:** label which method each number uses. In the report, say "machine-checked"
  only for interval-method cells.

### F7. The mutation-testing claims can't be reproduced (Read)

- **The claims:** 48 Rust, 7 signature and 19 Lean planted bugs
  (COMPONENTS.md:470-473), plus the per-component counts in PLAN.md.
- **The problem:** the repo has no script, patch set or list of the mutants. "Caught by
  the proof" is a strong FV claim, and right now no one else can rerun it.
- **Fix:** commit the mutants as patch files and add a script that applies each one and
  expects a failure. Add the Z5 zeroed-randomness mutant.

## Doc corrections (no code change needed)

| Where | Now | Should say |
|---|---|---|
| PLAN.md:217-219, COMPONENTS.md:223-226 | challenges come from F_p³ | base-field challenges, σ = 3 repetitions (Z4) |
| COMPONENTS.md:240-242 | Fiat-Shamir is as good as a live verifier | the prover can grind; security is the bound minus log2 of its hash budget (Z3) |
| COMPONENTS.md:328-332, PLAN.md:283-284 | about 2^-78 | the full bound, with the proximity lemma named (Z2) |
| lean/README.md:40, PLAN.md:498-500, COMPONENTS.md:437-439 | the theorem covers what the circuit proves | it covers the checker the circuit is designed to compute (F1) |
| PLAN.md:104-107, 232-233 | no wraparound | no wraparound for shapes within the limits, which the verifier must check (F3) |
| README.md:4-5, 14-16 | without revealing the attack | without revealing it to the public; the lab sees it in modes 1 and 2 (Z8) |
| PLAN.md:449-450, COMPONENTS.md:409-410 | receipts give priority | priority needs an external timestamp (Z9) |
| PLAN.md:418-419 | `next` is written before release | within one process only, until a lock exists (Z9) |
| README.md:141-146 | sums of radii | label them exact DP, not Lean-checked (F6) |
| `crates/redline-model/src/io.rs:2` | "the byte string a weight commitment will hash" | what the commitment actually binds (Z1) |

## Suggested order

1. **Z1 and F3:** bind params and shape into the commitment identity, pin params, and
   validate shapes. This stops both forgeries, and it's small.
2. **F2:** write `Claims.lean`. It's short, and it would have caught Z1 by
   construction.
3. **Z5:** add the distinguishing test and the zeroed-randomness mutant.
4. **Z2 and Z3:** derive the full bound, then choose t or grinding bits to reach 128
   bits.
5. **F1:** prove the gadget lemmas under `Shape.WellFormed`, starting with
   `floor_shift`, `act` and `floor_div`, where under-constraint bugs usually hide
   (ARCHITECTURE.md:302-306).
6. **Z9:** add the signing lock, atomic writes and mode 0600, so receipts can't reuse a
   one-time key.
7. **F7:** commit the mutation scripts.
