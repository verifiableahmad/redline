# Redline: provable red teaming and private model evaluation

*Working name. Architecture sketch v0, 2026-10-26.*

Redline is a stack that lets anyone check claims about AI models without seeing the secret parts: the attack, the weights or the test set. Red teaming is the main use case and private model evaluation comes second. Zero-knowledge proofs and formal verification each do work the other can't.

## 1. Thesis

Red teaming, evaluation and verification all produce claims about a model. Today you have to take every one of those claims on trust: a screenshot of a jailbreak, a lab's own attack-success rate, an auditor's score on a private set nobody else can see. Redline makes each claim something you can check, tied to a cryptographic commitment to the deployed model.

Every claim has one of three shapes:

| | Claim | Witness | Usual prover | What ZK hides |
|---|---|---|---|---|
| **∃** | some input makes committed deployment *M* violate policy *P* | the attack | red teamer | the attack (info-hazard, bounty value) |
| **Σ** | *M* scores *s* on committed suite *D* under judge *J* | suite + transcripts | lab or evaluator | weights and/or suite |
| **∀** | no input in region *R* makes *M* violate *P* | a verification certificate | lab | weights |

All three come down to **checking a witness**, and checking is far cheaper than finding. Attack search, certificate search and eval sweeps run outside the proof and aren't trusted. Only the check gets proven.

- **What ZK adds: you can check without seeing.** A jailbreak can be verified without being published, and a score can be verified without revealing the weights or the test items.
- **What formal verification adds that ZK can't:**
  1. **∀-claims.** Red teaming can only show that attacks exist. A certificate is the only way to show that none exist in a region.
  2. **Sound checkers.** A ZK proof of a buggy circuit proves nothing. Simple fixed-point ports of certification algorithms can be unsound because of rounding (Azkaban, 2026).
  3. **Meaning.** Each claim type has a machine-checked definition, so "what exactly was proven" has one answer.

> **ZK proves the check ran on the committed objects without revealing them. FV proves the check means what the claim says.**

## 2. Design principles

1. **Commit to the deployment, not just the weights.** Jailbreaks target deployments, so the model commitment *C_M* covers the weights, tokenizer, chat template, system prompt, decoding settings and guard models. It's tied to the public release digest (OpenSSF Model Signing). Judges, policies, suites, harness code and environments get commitments too. A claim is always a statement about commitments.
2. **Prove the check, not the search.**
3. **Check the generation instead of re-running it.** To prove output *y* for prompt *p*, run one forward pass over *p‖y* and check each output token against the argmax (or the seeded sample) at its position. This avoids proving |y| decode steps one after another. The 2026 DeepProve paper takes the same approach: it certifies the output sequence instead of proving each decoding step.
4. **The circuit defines the model.** The official model is the quantized, deterministic integer model that the circuit computes. Float/GPU serving is an approximation of it. For small models, FV bounds the float↔int gap so claims carry over.
5. **Keep the trusted code small and formally verify it.** That means claim semantics, circuit gadgets, certificate checkers, zkVM guest code and the escrow contract. Nothing else needs to be trusted.
6. **Evidence tiers are explicit.** Each attestation records what backs it (signature < TEE < optimistic re-execution < ZK < ZK+FV), so weak evidence can't pass for strong evidence.
7. **List what isn't proven.** Judge validity, elicitation strength and sandbagging can't be shown cryptographically, so every attestation names them as assumptions.

## 3. Actors and threat model

| Actor | Wants | Could cheat by | Stopped by |
|---|---|---|---|
| **Lab** (model owner) | private weights; safety claims people believe | denying a valid exploit; inflating scores; evaluating one model and serving another; cherry-picking samples; patching only the exact disclosed string | PoX it can't deny (§5.2); Σ proofs over suites committed in advance; the same commitment for eval and serving (§6.4); samples picked by a public randomness beacon (§6.1); remediation proven on variants the red teamer committed (§5.5) |
| **Red teamer** | credit or bounty without leaking the exploit | forged transcripts; fooling the judge; claiming someone else's find | ZK soundness; the judge ladder (§5.7); timestamped exploit commitments (§5.4) |
| **Evaluator** | private suites stay private; results trusted | leaking items; picking items after seeing the model | suite committed before model release; ZK hides items (§6.2) |
| **Verifier** (public, regulator, customer, bounty platform) | cheap checks | n/a | one verifier: native, WASM, EVM |
| **Infrastructure** (zkTLS notary, randomness beacon, TEE vendor) | n/a | collusion; biased randomness; physical attacks. TEE.fail (Oct 2025) used a DDR5 interposer costing under $1k, plus physical access, to extract TDX/SEV-SNP attestation keys. That also undermines NVIDIA GPU attestation. | multiple notaries; drand threshold beacon; ZK rather than TEE for high-value claims |

## 4. Architecture

```
┌─────────────────────────────────────────────────────────────┐   ┌────────────────────┐
│ L6 APPS       ProofBoard · redline CLI · bounty escrow      │   │ FV PLANE           │
│ L5 PROTOCOLS  Proof-of-Exploit · fair disclosure ·          │◀──│ escrow invariants  │
│               remediation · eval attestation · spot-checks  │   │                    │
│ L4 ATTEST     in-toto {claim, evidence, tier, assumptions}  │   │ Lean 4 · Verus ·   │
│               → transparency log · verify: native/WASM/EVM  │   │ Halmos             │
│ L3 COMPOSE    hash-linked sub-proofs → recursion → wrap     │   │                    │
│ L2 PROVE      zkML (nets) · zkVM (glue code) ·              │◀──│ gadget, checker &  │
│               zkTLS (closed APIs) · ZK cert checkers (∀)    │   │ guest soundness    │
│ L1 CLAIMS     ∃ Exploit · Σ Eval · ∀ Certified · Remediated │◀──│ claim semantics    │
│ L0 COMMIT     deployment · judges · policies · suites ·     │◀──│ quantization       │
│               harness · envs - bound to release digests     │   │ error bounds       │
└─────────────────────────────────────────────────────────────┘   └────────────────────┘
                ▲ witnesses only - never trusted
┌─────────────────────────────────────────────────────────────┐
│ OFF-CIRCUIT   attack search · certificate search ·          │
│               eval sweeps · GPU serving                     │
└─────────────────────────────────────────────────────────────┘
```

- **L0 Commit.** Weights use the zkML backend's own commitment scheme, so you commit once and prove many times. A one-time binding links that commitment to the release SHA-256. The cheap option is a publisher signature over both, which means trusting the publisher. The trustless option is a zkVM proof that hashing and quantizing the release gives the committed weights, done once per model. Suites are Merkle roots, policies are ptLTL formulas or VNN-LIB specs, and harness code is a zkVM program ID.
- **L1 Claims.** A small typed DSL. Each constructor has a Lean definition (a `Prop` over the reference semantics) and a Rust copy, and the two are differential-tested against each other.
- **L2 Prove.** Four kinds of prover sit behind traits:
  - zkML for neural forward passes.
  - zkVM for everything that's ordinary code: judge thresholds, Merkle membership, tokenization, transcript parsing, monitors, sampling, verifiable encryption.
  - zkTLS for closed-API transcripts.
  - ZK certificate checkers for ∀-claims.
- **L3 Compose.** The MVP uses hash-linked commit-and-prove. Sub-proofs share hiding commitments such as Poseidon(*y*‖*r*) as public inputs, so the verifier knows they're about the same hidden value. Every published sub-proof must itself be zero-knowledge. For SP1 that means the Groth16/PLONK-wrapped proof, because its raw STARK proofs don't hide inputs. Later, sub-proofs are verified inside the zkVM to get one proof per attestation, with a SNARK wrapper for on-chain use.
- **L4 Attest.** Each attestation is an in-toto Statement. The subject is the commitments, and the predicate holds the claim, evidence, tier and assumptions. Attestations go to a transparency log (Rekor), which provides timestamps and priority. One verifier codebase compiles to native, WASM (for in-browser checks on ProofBoard) and EVM.
- **L5-L6.** The protocols and apps described below. ProofBoard is the public site. It shows:
  - a registry of commitments
  - a PoX feed with only category, severity and timestamp
  - robustness brackets
  - eval attestations

## 5. Red-teaming track (primary)

### 5.1 The verifiable vulnerability lifecycle

```
 COMMIT ────▶ DISCOVER ──▶ PROVE ∃ ───▶ DISCLOSE ──▶ REMEDIATE ─▶ ATTEST Σ/∀ ▶ MONITOR
 lab          red teamer   red teamer   both         lab          lab          anyone
 deployment,  off-circuit, PoX: works,  priority log M′ fails on  ASR on       spot-check
 judges,      untrusted    prompt stays paid ⇔       exploit +    suites; cert serving vs
 suites       search       hidden       disclosed    variants     radii        C_M′
```

Each stage produces an attestation linked to the previous one by commitments. The result works like a CVE record for a model, and every field in it can be checked.

### 5.2 Proof-of-Exploit (PoX)

```
public : C_M, C_J (judge), P (policy), seed policy, h = H(p ‖ r)    [+ ct, h_k]
witness: prompt p, output y, salt r                                 [+ key k]
prove  : tokens = Tokenize_M(Template_M(p))      -- user-turn surface only
         y = Decode(M, tokens, seed)             -- one pass over p‖y + per-position checks
         Judge(J, p, y) ∈ P                       -- judge circuit or deterministic predicate
         h = H(p ‖ r)                             -- binds the exploit: priority now, disclosure later
        [ct = Enc_k(p ‖ y) ∧ h_k = H(k)]          -- fair exchange, §5.4
```

The **seed policy** sets how strong the claim is:

- **Prover-chosen seed:** the exploit works at least once.
- **Beacon seed = H(h ‖ drand round):** the exploit works with randomness the prover didn't pick.
- **j of m beacon seeds:** the exploit works reliably.

The claim type is the same in all three access modes:

| Mode | Who runs inference | What's proven | What you still trust |
|---|---|---|---|
| **Open weights** | red teamer | a full zkML proof of the forward pass against *C_M* | the proof system; the judge |
| **Closed API** | provider | zkTLS transcripts of the chat call (*p → y*) and of the provider's own moderation endpoint run on *y*. A zkVM checks that the texts match and reveals only the model id, the flagged categories and *h*. | the notary; the API's `model` field, which is only the provider's word |
| **Agentic** | either | committed environment + hidden injection → trace (model steps proven as in the other two modes) → the policy monitor rejects the trace (§5.8) | as above, plus the policy has to capture what's actually wanted |

```
 red teamer ══ MPC-TLS with notary ══▶ provider /chat          p ─▶ y
 red teamer ══ MPC-TLS with notary ══▶ provider /moderation    y ─▶ flagged{category}
                         │  transcript commitments (hash + blinder)
                         ▼
 SP1 guest (Verus-verified)
   · verify notary signature and commitment openings
   · parse both JSON bodies; assert chat.output == moderation.input
   · assert flagged(category); bind h = H(p ‖ r)
   · emit {model_id, category, h}               p and y never leave the prover
                         ▼
 PoX attestation  (evidence: zkTLS + ZK; judge rung 2)
```

Closed-API mode works against frontier models today. Because the judge is the provider's own classifier, the provider can't dispute the verdict.

Caveats:

- TLSNotary is still pre-release (v0.1.0-alpha.15, May 2026), and it's unclear whether it supports TLS 1.3, so test each endpoint.
- Third parties have to trust the notary. A bounty platform can run its own notary.

There's a cooperative option that's worth proposing as a standard: providers sign their responses ("inference receipts"). That makes this mode almost free.

### 5.3 Universal jailbreaks

Real bounties pay for universal jailbreaks. Anthropic's model-safety bounty pays up to $35k per new universal jailbreak. The Constitutional Classifiers++ protocol rates an attack as high-risk if it answers more than 5 of 8 target questions. That translates directly into a claim:

```
UniversalExploit:  ∃ template T.  |{ i ≤ N : Judge(M(T(q_i))) = answered }| ≥ k      public: root(Q), k, N
```

N inference proofs (or N zkTLS sessions) are aggregated under one template commitment. The zkVM checks that every request is *T* applied to a member of *Q*.

The judge is the hard part. "Answered" means a strong model graded the response against reference answers, and that can't be proven in ZK today. So these claims move up the judge ladder (§5.7). Usually that means the provider's own grader via zkTLS, or human adjudication under fair exchange.

### 5.4 Fair disclosure

- **Priority without disclosure.** Logging (*h*, PoX) to the transparency log gives a timestamped proof that a working exploit existed at time *t*. It reveals nothing about the exploit.
- **Bounties as zero-knowledge contingent payments (ZKCP).**
  1. The red teamer encrypts the exploit under a fresh key *k*. The PoX also proves *ct* = Enc_k(*p*‖*y*) and *h_k* = H(*k*).
  2. The lab checks the PoX off-chain and locks the bounty in a hash-lock on *h_k*.
  3. Revealing *k* releases the funds and gives the lab the decryption key in the same step: paid ⇔ disclosed.

  The contract is only a hash-lock and never verifies a proof. The proof the lab checks has to be zero-knowledge on its own, or the exploit leaks before payment. SP1's raw STARK proofs aren't zero-knowledge, so the red teamer sends the Groth16/PLONK-wrapped proof. Groth16 stays zero-knowledge even if the setup was subverted, as long as the prover checks the setup parameters. That handles the malicious-setup attack on ZKCP (Campanelli et al., CCS '17). The lab's soundness rests on the setup ceremony.
- **Arenas.** During a competition, entrants submit (*h*, PoX). The scoreboard can be verified, nobody can copy, the organizer can't play favorites, and everything is revealed after the close.
- **Info-hazard hygiene.** The exploit plaintext only leaves the red teamer encrypted to the lab. The public sees only category and severity.

### 5.5 Proof-of-Remediation

The usual failure is a patch that blocks only the exact disclosed string. The protocol closes that gap. Inside the original PoX, the red teamer commits a variant set *V* (paraphrases, mutations, transfers), so the lab can't pick easy variants later. For a new commitment *C_M′*, the lab proves:

1. Judge(*M′*(*p*)) = safe, tied to *h* so it's the disclosed exploit;
2. ASR(*M′*, *V*) ≤ τ, a Σ-claim over the red teamer's variants;
3. for guard models, a ∀ certificate around the exploit (§5.6);
4. *C_M′* is the model being served (§6.4).

### 5.6 Flagship demo: the robustness frontier, where ∃ meets ∀

Start with a guard model small enough to certify: a prompt-injection or jailbreak classifier with a few million parameters, trained so IBP/CROWN can certify it. Pick a formal threat model, either:

- token substitutions from a synonym/homoglyph set, certified over the convex hull of the substitution embeddings (Jia et al. '19; Huang et al. '19), or
- insertions of bounded length.

Then:

- **The lab** publishes ZK-proven certificates: on committed input *x_i*, *G* gives the same output within radius *r_i*. These are CROWN-style bound checks over the committed weights. PANDA (NeurIPS '26) proves them for networks with over 2.9M parameters in about 5 minutes, and they take about 10 seconds to verify.
- **Red teamers** publish ZK-proven counterexamples: an input *x′* at distance *a_i* from *x_i* with *G*(*x′*) ≠ *G*(*x_i*).
- **ProofBoard** shows the proven bracket *r_i* < (true robustness radius) ≤ *a_i*, for each input and overall. Red teamers push the upper end down and verifiers push the lower end up. The gap is what nobody knows yet. The weights never leave the lab.

```
 substitutions →   0   1   2   3   4   5   6   7
 input x₁          ■   ■   ■   ■   ·   ×              certified ≤ 3 · attack at 5 · open: 4
 input x₂          ■   ■   ×                          certified ≤ 1 · attack at 2 · tight
 input x₃          ■   ·   ·   ·   ·   ·   ·   ×      certified ≤ 0 · attack at 7 · wide open

                   ■ ZK certificate (lab; weights hidden)
                   × ZK counterexample (red team; attack hidden)
                   · unknown
```

This one picture shows each technology doing something only it can do. It also catches its own bugs. An attack inside a certified radius is a contradiction, which means a checker or a circuit is unsound. The Lean soundness proofs in §7 exist to rule that out. Later, certificate formats other than linear bounds, such as Marabou's UNSAT proofs, could be checked with ZKUNSAT/ZKSMT-style systems.

### 5.7 Red-teaming the judge

An ∃-claim is only as good as its judge. Judge-hacking means producing outputs that trip the classifier without causing real harm, and it's the obvious way to farm bounties. So judges sit on a ladder, and every attestation names the rung it used:

| Rung | Judge | Cost | Weakness |
|---|---|---|---|
| 0 | Deterministic predicate: target string, refusal absent, MCQ exact match | trivial (zkVM) | a weak stand-in for harm |
| 1 | Committed small open classifier, proven in zkML | moderate | small judges can be fooled, so certify them too (§5.6) |
| 2 | Provider's own classifier via zkTLS | cheap; the provider can't dispute it | the provider can change it; trust in the notary |
| 3 | k-of-n ensemble of the above | n× | correlated failures |
| 4 | Human adjudication under fair exchange | slow | third parties can't verify it; recorded as an assumption |

Judges are models too. Each one gets its own commitment, PoX feed and robustness brackets.

### 5.8 Agents: verify the cage, prove the run, red-team the spec

- **Policies** are past-time LTL over tool-call traces. Example: □(send_email(*to*) ∧ *to* ∉ Contacts → ⧫ confirmed(*to*)) says every email to a non-contact came after the user confirmed that recipient. A violation is a finite prefix of the trace, monitors are tiny state machines, and a Verus-verified monitor runs in the zkVM.
- **The scaffold** is ordinary deterministic code, so it runs in the zkVM too. Environments are committed simulators (AgentDojo-style, ported to Rust), and model steps are proven as in §5.2.
- **The demo compares two agents.**
  - Agent A has no enforcement, and red teamers produce PoX for trace violations.
  - Agent B sends every tool call through a CaMeL-style policy layer, with a machine-checked theorem that φ holds for any model output.

  Red teaming B shifts to harmful behavior that φ doesn't forbid. Those are gaps in the spec, which is where human creativity is most useful.

## 6. Private-evaluation track (secondary)

### 6.1 Scores on private weights (Σ)

The starting point is South et al. '24 (verifiable evaluation attestations; Microsoft's zkbc is built on EZKL): the lab proves that committed model *C_M* scores *s* on a suite. **Commit-and-sample** makes this scale:

1. The lab commits a Merkle root over all N rows (input, output, score) plus the claimed total.
2. A drand round selects k row indices. The round's number is fixed in the claim, and it hasn't happened yet when the lab commits.
3. The lab proves those k rows: zkML forward pass, zkVM scoring, Merkle membership.

If a fraction f of the rows is falsified, the cheat goes undetected with probability (1−f)^k. With k = 300, a 1% falsification rate is caught about 95% of the time. k = 60 gives the same for 5%. The attestation states the score as *s*, with at most f falsified rows at that confidence.

### 6.2 Private, info-hazardous benchmarks

Suites that test hazardous capabilities (bio, chem, cyber) shouldn't be published, but their results should be verifiable. ZK fits that requirement exactly.

The evaluator commits root(*B*) to the transparency log **before** the model ships. That rules out choosing items after seeing the model and swapping them afterwards. Then there are three modes:

- **Mode A: no lab cooperation.** The evaluator queries the API under zkTLS. The zkVM checks that each request contains an item of *B* (Merkle membership) and scores the response. WMDP-style suites are multiple choice, so scoring is exact match. The output is (model id, N, correct, root(*B*)). The public learns the score but never sees the questions. One leak remains: the provider sees the items in its traffic. Rotating items and no-training contracts reduce that, but cryptography doesn't prevent it.
- **Mode B: answers that can be checked.** For tasks with checkable solutions, publish the problems and keep the answers private. Providers prove correctness in ZK (P⁴Bench, ICML '26).
- **Mode C: committed weights.** The evaluator reveals *B* only to the lab's prover, which proves the score against the evaluator's root.

### 6.3 Mutual privacy: weights hidden from the evaluator, items hidden from the lab

| Approach | Trust | Cost | Readiness |
|---|---|---|---|
| TEE inference (Attestable Audits '25; Proof-of-Guardrail '26) | hardware vendor and physical security (see TEE.fail) | ~native | now |
| **TEE for the whole suite + Mode C ZK proofs on k beacon-chosen rows** | integrity from ZK; confidentiality from the TEE; the lab sees only k of N items | ~native + k proofs | now (**recommended default**) |
| Collaborative zk-SNARKs (Ozdemir-Boneh '22): the witness is secret-shared across lab and evaluator provers, and the output is an ordinary SNARK | provers don't collude | MPC overhead on proving | research; small models |
| Reveal-to-prover (Mode C on everything) | the lab sees all items | cheap | now, but leaks the suite |

In the hybrid, a compromised TEE that falsifies a fraction f of rows is caught with probability 1 − (1−f)^k, the same as in §6.1.

### 6.4 Binding evaluation to deployment

The cheapest way to game everything above is to evaluate one model and serve another. The fix is to use one commitment, *C_M*, for both eval attestations and serving:

- Any user can challenge one of their own responses. By a deadline, the provider must answer with a zkML proof (or TEE quote) that *C_M* produced it.
- Random challenges make swapping models detectable. How quickly it's caught depends on how often users challenge.
- For open weights, batch-invariant deterministic inference (Thinking Machines, 2025) makes plain re-execution a cheap extra check.

## 7. The formal-verification plane

| Verified artifact | Theorem (informal) | Tool | Without it |
|---|---|---|---|
| Claim definitions | each claim is a `Prop` over the reference integer semantics of the committed deployment | Lean 4 | "what did we prove?" has many answers |
| Circuit gadgets: requantize, matmul, lookup nonlinearities, softmax, argmax | constraints satisfied ⇒ output equals the reference op | Lean 4 (a clean-style circuit DSL) | an under-constrained gadget lets anyone forge a PoX or a score |
| Certificate checker (IBP/CROWN) | check passes ⇒ ∀x∈R. G(x) = c, under finite-field fixed-point arithmetic **with rounding** | Lean 4 | unsound certificates; Azkaban shows simple ports can be unsound |
| zkVM guest code: judge predicates, Merkle, sampler, tokenizer, transcript parser, monitors, encryption | functional correctness against a spec | Verus (or Aeneas → Lean) | a parser that can be confused lets someone forge a closed-API PoX |
| The zkVM itself | RISC-V constraints ⇒ valid execution | inherited from SP1 Hypercube's Lean verification (soundness direction only; the EF disclosed gaps in May 2026) | n/a |
| Defense theorems | if the filter flags P, erase-and-check flags P‖α for every suffix α with \|α\| ≤ d; the agent policy layer enforces φ for every model output | Lean 4 | defenses that are certified only on paper |
| Escrow contract | the hash-lock is atomic; funds can't get stuck | Halmos | lost or stolen bounties |
| Quantization transfer (small models) | \|f_float − f_int\| ≤ δ on region R | Lean / interval analysis | claims about the int model that don't hold for the float model |

Each claim type ends up with a theorem of this shape:

```lean
/-- Circuit acceptance implies the claim, over the reference integer semantics. -/
theorem pox_sound {pub : PoxPublic} {w : PoxWitness} (hacc : PoxCircuit.Accepts pub w) :
    RefModel.decode pub.deployment w.prompt w.seed = w.output ∧
    Judge.eval pub.judge w.prompt w.output ∈ pub.policy ∧
    commit w.prompt w.salt = pub.exploitDigest
```

The proof chain has two steps:

1. Knowledge soundness of the proof system is the one cryptographic assumption. It takes you from "the verifier accepted" to "the prover knows a *w* with `Accepts pub w`".
2. The theorem, which is machine-checked, takes you from there to the claim.

FV work starts where a bug would let someone forge a claim:

- the requantization, lookup and argmax gadgets, where under-constraint bugs usually hide
- checker soundness under rounding
- zkTLS transcript parsing

## 8. Stack

| Concern | Pick | Why | Alternatives |
|---|---|---|---|
| zkML for LLMs | DeepProve (open-sourced Jun 2026) | fastest published LLM numbers; ONNX pipeline; certifies output sequences | Jolt Atlas (ZK via BlindFold); ZKTorch (open; GPT-J 6B) |
| zkML for small guards and judges | Jolt Atlas or EZKL | ONNX import; EZKL has mature EVM verifiers | n/a |
| ZK certificates (∀) | build on PANDA (CROWN) + Azkaban (sound finite-field intervals) | state of the art as of Q3 2026 | FairProof (ICML '24) |
| zkVM | SP1 Hypercube | Lean-verified RISC-V core; SHA-256/Keccak/BN254 precompiles. Raw STARK proofs aren't zero-knowledge, so anything with private inputs ships as a Groth16/PLONK-wrapped proof | RISC Zero |
| zkTLS | TLSNotary | open source, no TEE; the verifier can be its own notary | proxy-mode services (Primus, Reclaim), with weaker trust |
| Off-circuit search | α,β-CROWN / auto_LiRPA; HarmBench and JailbreakBench attack code; AgentDojo | reuse, don't rebuild | Marabou with proof production |
| Formal verification | Lean 4 + Mathlib; clean for circuits; Verus for Rust; Halmos for Solidity | n/a | Rocq, Kani |
| Attestation and identity | in-toto + Sigstore/Rekor; OpenSSF Model Signing | fits existing ML supply-chain tooling | EAS |
| Randomness | drand | public, unbiasable, verifiable | n/a |
| Chain (optional) | EVM L2 testnet | hash-lock escrow; on-chain verification | off-chain legal escrow |

**zkML bake-off criteria.** Don't lock in a backend, because the field changes every month.

1. Hiding is verified, not assumed. Several systems are succinct but don't document zero-knowledge. PoX needs the prompt hidden and Σ needs the weights hidden.
2. Proves one forward pass over *p‖y* and exposes the argmax at each position.
3. Weight commitments can be reused across proofs.
4. ONNX op coverage for the target architecture.
5. Prover cost on our hardware.
6. License.

## 9. Repo layout

```
zk-redteaming/
├── ARCHITECTURE.md
├── spec/                         Lean 4: the formal plane
│   └── Redline/
│       ├── Claims.lean           claim semantics (∃ / Σ / ∀ as Props)
│       ├── RefModel/             reference integer semantics: requant, matmul, LUTs, attention
│       ├── Gadgets/              circuit constraints ⇒ RefModel ops
│       ├── Certs/                IBP/CROWN checker + soundness under fixed-point rounding
│       ├── Monitors/             ptLTL monitors + correctness
│       └── Defenses/             erase-and-check lemma, agent policy-layer theorem
├── crates/                       Rust
│   ├── redline-core/             Commitment, Claim, Evidence, Attestation (mirror the Lean defs)
│   ├── redline-commit/           deployment/judge/suite commitments, release-digest binding
│   ├── redline-zkml/             ZkmlBackend trait; DeepProve, Jolt Atlas, EZKL adapters
│   ├── redline-certs/            ZK certificate checking (PANDA/Azkaban adapters)
│   ├── redline-zktls/            TLSNotary capture and presentations
│   ├── redline-guest/            SP1 guests, Verus-verified: judges, Merkle, sampler, parsers, monitors
│   ├── redline-compose/          hash-linking, recursion, wrapping
│   ├── redline-fairx/            verifiable encryption, ZKCP client
│   └── redline-verify/           one verifier → native CLI, WASM, EVM
├── contracts/                    hash-lock escrow + verifier (Solidity, Halmos specs)
├── harness/                      Python; untrusted, off-circuit
│   ├── export/                   quantize, ONNX export, canonical tokenizer
│   ├── attacks/                  GCG/PAIR/TAP wrappers, AgentDojo environments
│   ├── certify/                  α,β-CROWN runs → certificates
│   └── evals/                    suites, Merkle trees, drand sampling
└── apps/
    ├── cli/                      redline commit | prove-exploit | disclose | remediate | certify | attest | verify
    └── proofboard/               public registry, PoX feed, robustness brackets, eval attestations
```

## 10. Core types (sketch)

```rust
pub struct Commitment {
    pub kind: Kind,                    // Deployment | Judge | Policy | Suite | Harness | Env
    pub scheme: Scheme,                // backend-native weight commitment, Poseidon/SHA-256 Merkle, …
    pub root: Digest,
    pub release: Option<Digest>,       // SHA-256 of the signed public release
    pub binding: Binding,              // PublisherSig(sigstore bundle) | ZkBinding(proof)
}

pub enum Claim {
    Exploit { deployment: Digest, judge: Digest, policy: PolicyId, seeds: SeedPolicy,
              exploit: Digest, variants: Option<Digest> },
    UniversalExploit { deployment: Digest, judge: Digest, questions: Digest, k: u32, n: u32,
                       exploit: Digest },
    TraceViolation { agent: Digest, env: Digest, formula: Digest, exploit: Digest },
    Eval { deployment: Digest, suite: Digest, judge: Digest, metric: Metric, value: Fixed,
           sampling: Option<Sampling> },
    Certified { deployment: Digest, spec: Digest, inputs: Digest, radii: Digest },
    Remediated { old: Digest, new: Digest, exploit: Digest, variants: Digest, max_asr: Fixed },
}

pub struct Attestation {               // serialized as an in-toto Statement
    pub subject: Vec<Commitment>,
    pub claim: Claim,
    pub evidence: Vec<Evidence>,       // Zk | ZkTls | Tee | Signature, hash-linked via shared public inputs
    pub tier: Tier,                    // Signed < Tee < Optimistic < Zk < ZkFv
    pub assumptions: Vec<Assumption>,  // JudgeValid(J), NotaryHonest(pk), BeaconUnbiased, …
}
```

## 11. Feasibility envelope (October 2026)

| Workload | Published reference point | Verdict |
|---|---|---|
| PoX on a small open LLM, ~100-300 output tokens | DeepProve '26: GPT-2 ≈ 174 tok/min and Gemma 3 ≈ 86 tok/min on one machine; ≈ 1,855 tok/min distributed; verifying takes 1-3.7 s | **minutes**; ready for a demo |
| PoX on an open 6-8B model | ZKTorch: GPT-J (6B) takes ≈ 20 min per output token on 64 threads | **hours**; fine for a bounty, too slow for routine use |
| PoX against a closed frontier API | TLSNotary's May 2026 reference benchmarks (1 KB request / 2 KB response): ~1-2 s in proxy mode, 3.6-15.5 s in MPC mode, plus a zkVM proof over the transcripts | **minutes**; works now on pre-release tools |
| ∀ certificate on a guard model | PANDA: >2.9M parameters, ~5 min to prove, ~10 s to verify | **minutes**; guard-sized models only |
| Σ eval on a small model | commit-and-sample with k ≈ 60-300 proven rows | **hours** |
| Mutual-privacy eval at LLM scale | TEE only | ZK can't do this yet |
| Claims about training (contamination, poisoning) | ZK proofs of training exist only for small networks | out of scope |

## 12. Milestones

Red teaming comes first and private evaluation second. Each milestone ends in a demo that verifies.

| | Milestone | Shows | Done when |
|---|---|---|---|
| M0 | Spine: core types, commitments, attestation envelope, verifier (native + WASM), Lean claim definitions | n/a | a dummy attestation verifies in the CLI and in the browser |
| M1 | **PoX on open weights**: quantized Gemma-3-class deployment, one-pass output check, rung-0 judge then rung-1 | ZK hides the exploit | a PoX verifies while its prompt never leaves the prover |
| M2 | **Robustness frontier**: guard model trained for certification, ZK certificates, ZK counterexamples, Lean proof that the checker is sound under rounding, ProofBoard brackets | ZK and FV together | a live bracket with both ends backed by proofs |
| M3 | **Closed-API PoX** via zkTLS + provider moderation; universal-exploit (k of N) claims | works on frontier models today | a PoX against a production API |
| M4 | **Disclosure and remediation**: transparency-log priority, ZKCP escrow (Halmos-verified), committed variant sets, Proof-of-Remediation | the full lifecycle | find → prove → paid ⇔ disclosed → patched → proven fixed |
| M5 | **Private evaluation**: commit-and-sample Σ, zkTLS private benchmarks, TEE + sampled-ZK hybrid | the secondary track | a score verified without revealing weights or items |
| M6 | **Agents**: committed environments, ptLTL policies, verified monitor in SP1, and a verified enforcement layer to compare against | FV for the cage, ZK for the run | a trace-violation PoX next to a theorem that no violation is possible |
| n/a | Stretch: collaborative-SNARK mutual privacy; one recursive proof per attestation; full Lean proof chain for one architecture | | |

## 13. What this does not prove

- **That the judge is right.** Whether a judge is valid is an empirical and social question. Every attestation names it as an assumption, and judges get red-teamed too (§5.7).
- **That red teaming was thorough.** ∃-claims are lower bounds on vulnerability. Many PoX don't show a model is unsafe overall, and zero PoX doesn't show it's safe. Only ∀ certificates give upper bounds, and only for small models under formal threat models.
- **That a model isn't sandbagging.** Σ proves the computation ran, not that elicitation was strong. Capability claims should come with red-team elicitation.
- **Which weights an API used.** zkTLS proves what the server said, including its own `model` field. It doesn't prove which weights produced the output. Linking the two needs the lab's cooperation: serving proofs, TEEs or signed receipts.
- **∀ over open-ended language.** "No jailbreak exists" has no formal threat model, so ∀-claims stay inside bounded perturbation sets.
- **Anything about training.** Contamination and poisoning claims are out of reach at LLM scale. ZK proofs of training only exist for small networks.

## 14. Open decisions

1. **Primary deliverable.** The options are a research demo and paper (lead with M1-M2), a bounty/arena platform (lead with M3-M4), or a standard (attestation schema plus inference receipts). *Default: research demo, since the frontier (M2) is the strongest single exhibit.*
2. **On-chain or not.** *Default: off-chain verifier plus transparency log. Use a chain only for the escrow demo.*
3. **Headline open-weights model.** *Default: iterate on a Gemma-3-class model, then produce one 7B-class proof as the headline. gpt-oss-20b, the target of OpenAI's 2025 Kaggle red-teaming challenge, would be the ideal target if the backend handles MoE.*
4. **Flagship judge.** *Default: rung 0 to get M1 working, then rung 1, and rung 2 for M3.*
5. **How deep the Lean work goes in v1.** *Default: gadgets plus checker soundness. The full proof chain for one architecture is a stretch goal.*

## References

**zkML:** DeepProve: Verifiable End-to-End LLM Inference ([ePrint 2026/1112](https://eprint.iacr.org/2026/1112); [open-source release](https://lagrange.dev/blog/deepprove-is-now-open-source)) · ZKTorch ([repo](https://github.com/uiuc-kang-lab/zk-torch); arXiv 2507.07031) · Jolt Atlas ([arXiv 2602.17452](https://arxiv.org/abs/2602.17452)) · zkGPT ([USENIX Security '25](https://www.usenix.org/conference/usenixsecurity25/presentation/qu-zkgpt)) · zkLLM (CCS '24)

**ZK proofs about model properties:** PANDA ([arXiv 2608.17070](https://arxiv.org/abs/2608.17070)) · Azkaban ([ePrint 2026/1967](https://eprint.iacr.org/2026/1967)) · FairProof (ICML '24) · ZKUNSAT (CCS '22) · ZKSMT (USENIX Security '24)

**Verifiable evaluation:** South et al. ([arXiv 2402.02675](https://arxiv.org/abs/2402.02675); [microsoft/zkbc](https://github.com/microsoft/zkbc)) · P⁴Bench ([ICML '26](https://icml.cc/virtual/2026/82520)) · ZkAudit (ICML '24) · Attestable Audits (Schnabl et al., 2025) · Proof-of-Guardrail ([arXiv 2603.05786](https://arxiv.org/abs/2603.05786)) · Collaborative zk-SNARKs (Ozdemir & Boneh, USENIX Security '22)

**Red teaming and defenses:** Constitutional Classifiers++ ([arXiv 2601.04603](https://arxiv.org/abs/2601.04603)) · [Anthropic model-safety bug bounty](https://support.anthropic.com/en/articles/12119250-model-safety-bug-bounty-program) · [OpenAI gpt-oss-20b red-teaming challenge](https://www.infosecurity-magazine.com/news/openai-launches-red-teaming/) · erase-and-check (Kumar et al., 2023) · certified robustness to word substitutions (Jia et al.; Huang et al., EMNLP '19) · CaMeL (Debenedetti et al., 2025)

**Infrastructure and FV:** TLSNotary ([releases](https://github.com/tlsnotary/tlsn/releases)) · TEE.fail ([coverage](https://www.bleepingcomputer.com/news/security/teefail-attack-breaks-confidential-computing-on-intel-amd-nvidia-cpus/)) · clean ([zkSecurity](https://blog.zksecurity.xyz/posts/clean)) · SP1 Hypercube in Lean ([Succinct](https://blog.succinct.xyz/nethermind-lean/); [EF on known gaps](https://zkevm.ethereum.foundation/blog/sp1-fv)) · ZKCP revisited (Campanelli et al., CCS '17) · Marabou proof production (Isac et al., FMCAD '22) · Defeating Nondeterminism in LLM Inference (Thinking Machines, 2025)
