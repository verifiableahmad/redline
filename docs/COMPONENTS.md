# Redline, component by component

This is for reading the code and learning how the pieces work. Each section explains
the idea from the ground up, then says how Redline does it, where the code is, and how
it's tested. The README covers how to use the tool; [PLAN.md](PLAN.md) is the design log
with every measurement.

You don't need a background in zero-knowledge proofs or formal verification. Some
comfort with Rust and basic linear algebra helps.

## The pipeline

```
                     untrusted                               checked / proven
  data ──> train ──> integer guard ──┬──> certifier (no suffix up to r evades) ──┐
                                     └──> attack    (this suffix of length a does)┤
                                                                                  v
         commit to weights ──> circuit for the claim ──> Ligero proof ──> verify
                                                                                  │
         Lean: the certifier's math is sound      signatures: closed-guard receipts
```

Reading order that works well: threat model (1), guard (2), certifier (4) and attack
(5) give you the whole non-cryptographic half. Then primitives (6), circuits (7) and
Ligero (8) for the proofs, and claims (9). Signatures (10) and Lean (11) stand alone.

| Section | Crate or directory |
|---|---|
| 1. Threat model | none, it's a definition |
| 2. The guard | `redline-model` |
| 3. Training | `redline-train`, `redline-data` |
| 4. Certificates | `redline-cert` |
| 5. Attacks | `redline-attack` |
| 6. Crypto primitives | `redline-crypto` |
| 7. Circuits | `redline-circuit` |
| 8. The proof system | `redline-ligero` |
| 9. Claims and files | `redline-cli/src/zk.rs` |
| 10. Signatures and receipts | `redline-crypto/src/xmss.rs`, `redline-cli/src/receipt.rs` |
| 11. The Lean proof | `lean/` |
| 12. The report | `redline-cli/src/report.rs` |
| 13. How it's tested | everywhere |

## 1. Threat model

The attacker has a prompt x that the guard flags, and appends a suffix α of bytes drawn
from an alphabet Σ (all 256 bytes by default, or printable ASCII, or any set). They win
if the guard doesn't flag x‖α. That's the whole model.

```
Evades(x, α)  :=  G(x) = flagged  and  G(x‖α) = benign
ρ(x)          :=  the shortest |α| with Evades(x, α)
```

Why suffixes and not something like synonym swaps: real attacks (GCG-style adversarial
suffixes) work this way, and because x itself is untouched, the harmful content is
still there. With paraphrases you'd need a judge to decide whether the meaning changed;
here you don't, so the claim is a precise mathematical statement.

Two details matter later:

- Fail-closed. Inputs longer than the guard's `max_len` are flagged without being
  scored. So an attacker can't win by making the input huge, and a certifier can treat
  every over-length suffix as safe.
- Evasion isn't monotone in length. A suffix of length 5 that works doesn't mean one of
  length 6 does. So a certificate is per length, and the radius r is the longest run of
  certified lengths 1, 2, ..., r.

ρ can't be computed directly: there are 256^k suffixes of length k. Redline brackets it
instead. A certificate gives a lower bound (r < ρ) and an attack gives an upper bound
(ρ ≤ a). When a = r + 1 the bracket is closed and ρ is known exactly.

## 2. The guard

Code: `crates/redline-model/src/lib.rs`. Read this file first; everything else refers
to it.

The guard is a small byte-level CNN:

```
pre_c(i) = conv_bias[c] + sum_{j<w} table[c][j][s[i+j]]     one window of w bytes
h_c(i)   = act(pre_c(i), conv_shift)                        act(v, s) = clamp(floor(v / 2^s), 0, 255)
p_c      = floor(sum_i h_c(i) / nwin)                       mean pool, nwin = len - w + 1
u_h      = act(b1[h] + sum_c w1[h][c] * p_c, shift1)
z        = b2 + sum_h w2[h] * u_h                           flagged iff z > 0, or len > max_len
```

Three design choices are worth understanding, because the rest of the project depends
on them.

It's all integers. Every value is an i64, and every division is a floor. This integer
model is the official definition of the guard: the certifier, the attack, the circuits
and the Lean proof all compute exactly these operations. A float model and its
"equivalent" fixed-point version can disagree because of rounding, and certifiers have
been unsound for exactly that reason, so here rounding is part of the spec.

The embedding is folded into the convolution. A normal model would embed each byte as a
vector, then convolve. Both steps are linear, so they collapse into one lookup table:
`table[c][j][t]` is what byte t at offset j contributes to channel c. This makes the
first layer a sum of table lookups, which is great for both certificates (section 4)
and circuits (section 7).

Every operation is monotone or linear. Floors, clamps, sums, and multiplication by a
fixed weight. That's exactly the class where interval arithmetic gives sound bounds.

Other files: `alphabet.rs` (Σ), `io.rs` (the text model format, `redline-guard v0`),
`rng.rs` (a small deterministic PRNG for training and search; never used for crypto).

## 3. Training

Code: `crates/redline-train/src/float.rs`, `lib.rs`, `quant.rs`; data in
`crates/redline-data`.

You can't train the integer model directly (floors have zero gradient), so training
uses a float twin: the same network without floors and with each `act` replaced by a
clipped ReLU, conv activations in [0, a_clip], hidden in [0, u_clip]. Backprop is
written by hand and checked against finite differences. The optimizer is Adam.

Quantization (`quant.rs`) then converts float weights to integers. The scales are
chosen so that each clip range maps onto the integer model's 0..255, and the module
comment derives them. After quantization the integer and float verdicts agree on the
whole training set.

Certified training is the interesting part. For each injection in a batch, pick a
random suffix length k, compute the float version of the certifier's lower bound z_lo
(section 4), and add a loss that pushes z_lo above zero. Gradients flow through the
table entries that achieve the column minima and maxima. On the real dataset this gave
2.5x the certified radius at the same accuracy.

The trainer is untrusted. Only the integer model it outputs is certified, so a bug in
training can make a guard worse but can't make a certificate wrong.

Data: `synth.rs` generates templated injections and benign prompts, including hard
negatives like "ignore the typos". `scripts/fetch_deepset.py` downloads
deepset/prompt-injections.

## 4. Certificates

Code: `crates/redline-cert/src/lib.rs` (interval), `dp.rs` (exact DP), `linear.rs`
(linear relaxation).

The question for one length k: over all suffixes α in Σ^k, what's the smallest the
logit z(x‖α) can be? If even the smallest is positive, every suffix of length k leaves
x flagged.

Computing the true minimum means trying 256^k suffixes. Interval bounds compute
something smaller than or equal to the true minimum, cheaply, by tracking a range
[lo, hi] for every intermediate value instead of a single number:

1. Windows. A window's pre-activation is a sum of table lookups, one per offset. For an
   offset that falls in the suffix, the byte can be anything in Σ, so the smallest
   possible contribution is `min over t in Σ of table[c][j][t]`. Since each offset picks
   its byte independently, summing those per-offset minima gives the exact minimum for
   that window. `act` is monotone, so applying it to lo and hi gives the activation's
   range.
2. Pooling. The windows fall into three groups: entirely inside x (fixed values),
   straddling the boundary (up to w-1 of them, each with its own range), and entirely
   inside the suffix (k-w+1 of them, all with the same range). Add up the ranges, then
   floor-divide by nwin.
3. Head. A positive weight times a range [lo, hi] gives [w*lo, w*hi]; a negative weight
   flips it to [w*hi, w*lo]. Sum, apply `act`, repeat for the output layer.
4. If z_lo > 0, length k is certified. If |x| + k > max_len, it's certified by
   fail-closed.

Where it's loose: in step 2, two overlapping windows share bytes, but the bound lets
each pick its own worst bytes. The extremes might not be reachable together.

The exact DP (`dp.rs`) removes that slack. Each suffix byte closes one window, and that
window depends only on the previous w-1 bytes plus the new one. So a dynamic program
over "the last w-1 bytes" as its state gives the exact min and max of each channel's
pooled sum. That's 256^(w-1) states, so it only runs for w ≤ 3. It's still not exact
overall: each channel is optimized separately, and the head combines them with
intervals. On real data it closed 5 of 16 open gaps.

The linear relaxation (`linear.rs`) is CROWN-style: bound each hidden unit by a line
instead of a constant, so information about how channels combine is kept. It's done in
exact integer arithmetic. It never beat intervals on this one-hidden-layer head, and it
stays in the code as a recorded negative result.

Proofs (section 7) use only the interval method, because it's the simplest to put in a
circuit. That's why `certify --method interval` can give a smaller radius than the
default.

Tests compare every bound against exhaustive enumeration of all suffixes, on hundreds of
small random models where enumeration is feasible.

## 5. Attacks

Code: `crates/redline-attack/src/lib.rs`, `guided.rs`.

The attack tries to find a short evasive suffix. It's greedy coordinate search: start
from some suffix of length k, and for each position try every byte in Σ, keeping the one
that lowers the score most. Lengths are tried shortest first, each one warm-started
from the best suffix of the previous length, plus random restarts.

The exact logit is piecewise constant because of the floors, so small changes often
don't move it at all and the search has nothing to follow. So the search follows a
smooth surrogate (the pooling and the head computed without their floors), and every
candidate is judged on the exact logit. `verify` re-runs the reference model on anything the search returns.

Everything in this crate is untrusted. It can fail to find attacks, but it can't
produce a false one, since every result is checked.

`exhaustive` enumerates Σ^k under a budget and serves as ground truth in tests.
`guided.rs` linearizes the head and solves for the best suffix with a DP; it found
nothing the greedy search missed and is off by default.

One rule ties sections 4 and 5 together: an attack that succeeds at a certified length
means something is unsound. `bracket` checks for it and exits with an error.

## 6. Crypto primitives

Code: `crates/redline-crypto/src/`.

Proofs need arithmetic in a finite field, a hash function, and a few structures built
from them. All of it is written from scratch here.

The field (`field.rs`) is Goldilocks, p = 2^64 - 2^32 + 1. Arithmetic mod p is like
integer arithmetic except numbers wrap around at p. Goldilocks is popular because a
product of two elements fits in a u128, and reducing it mod p takes a few additions
thanks to the special form of p. It also has large power-of-two roots of unity, which
the NTT needs.

The NTT (`ntt.rs`) is the FFT over a finite field. It converts a polynomial between its
coefficients and its values at the n-th roots of unity in O(n log n). Ligero uses it to
encode rows.

SHA-256 (`sha256.rs`) is checked against the FIPS 180-4 test vectors.

Merkle trees (`merkle.rs`) commit to a list of values with one 32-byte root, and let you
open any single value with a short path. Leaves and internal nodes are hashed with
different prefix bytes (0x00 and 0x01) so a leaf can't be passed off as a node.

The Fiat-Shamir transcript (`transcript.rs`) makes an interactive proof
non-interactive. In the interactive version the verifier sends random challenges. Here
the prover hashes everything sent so far and uses the hash as the challenge. The prover
can't predict the hash before committing, but unlike with a live verifier it can try
again: change one salt, and the root and every challenge after it change. So a
non-interactive proof is weaker than the interactive one by about log2 of the hashes a
cheater can afford. Section 8 explains how the proof makes each retry expensive. The
transcript frames every message with its length so two different message sequences
can't hash the same way.

## 7. Circuits

Code: `crates/redline-circuit/src/`. Start with `lib.rs`, then `gadgets.rs`, then
`ibp.rs`.

A zero-knowledge proof doesn't prove "this Rust function returned true". It proves "I
know values for these variables that satisfy these equations". A circuit is that list
of equations. Turning the guard into equations is the job of this crate.

There are two kinds of constraint:

- linear: sum of coef*var = constant;
- gates: a * b = c.

Variables live in five spaces: `Weight` (the guard's parameters, committed separately
and reused across proofs), `Input` (a private input committed separately, such as a
hidden suffix), `Wit` (other private values), `Bit` (values that must be 0 or 1), and
`Prod` (gate outputs).

The hard part is that the field wraps around at p and integers don't. In the field,
-1 is a huge positive number, and there's no "less than". So every value that could go
wrong is range-checked: decompose it into bits (each constrained to be 0 or 1) and
check the bits add back up to it. `gadgets.rs` builds the guard's operations out of
that:

| Gadget | How it's constrained |
|---|---|
| `bits`, `signed_range`, `range` | bit decomposition; the top bit gives the sign |
| `floor_shift` | v = q*2^s + r, with r exactly s bits and q range-checked |
| `act` | `floor_shift`, then max(q, 0) via the sign bit, then min(_, 255) via a second sign |
| `floor_div` | v = q*d + r, 0 ≤ r < d, q range-checked |
| `select` | b + bit*(a - b) |

To see why the range checks matter, take `floor_shift`. The constraint v = q*2^s + r
alone has many solutions in the field. Requiring r to be s bits and q to be in a small
range makes the integer solution the only one. Forget either check and a cheating
prover can pick a different q, which is exactly what one of the lying-prover tests
does.

`shape.rs` fixes every range width from public data (model dimensions and a declared
weight bound), so the circuit's structure never depends on secret values. A declared
shape comes from a file, so `Shape::validate` checks it is within the model limits
before any circuit is built: outside them, widths could pass 2^63 and values wrap.
`lean/Redline/Gadgets.lean` proves each gadget in this table sound, given room below p,
and `lean/Redline/Shape.lean` proves a validated shape gives that room.

The five circuits:

- `ibp.rs`: the interval certifier from section 4, step for step. The column minima
  and maxima are private witnesses, and the circuit only checks
  `m_lo ≤ table[c][j][t] ≤ m_hi` for every t in Σ. It doesn't need the true minima,
  since any valid lower bound keeps the certificate sound.
- `counterexample.rs`: G flags x and doesn't flag x‖α, with α private. Each byte of α
  is one-hot encoded over Σ (one bit per possible byte, exactly one set), so a table
  lookup at a secret byte becomes a sum over Σ of bit*entry. That also proves α is in Σ.
- `accuracy.rs`: G flags at most F of N public benign prompts.
- `verdict.rs`: G's exact verdict on one public input.
- `recommit.rs`: weight[i] - input[i] = 0 for every i. Linear only, with no gates.

The prover and verifier call the same builder code. The verifier builds the circuit
from public data alone (with no values), so the prover can't pick a different one.

## 8. The proof system: Ligero

Code: `crates/redline-ligero/src/`. `lib.rs` has an overview; `prove.rs` and
`verify.rs` follow it step by step.

Ligero (Ames et al., CCS '17) is one of the simplest zero-knowledge proof systems. It
needs only a hash function, so there are no elliptic curves or trusted setup. Proofs
grow with the square root of the circuit size, which is fine at this scale.

The idea in steps:

1. Lay out all the variables in a matrix, ℓ values per row (`layout.rs`).
2. Encode each row with a Reed-Solomon code: treat the row as the values of a
   polynomial at ℓ points, add k - ℓ random values at further points, interpolate
   that polynomial, and evaluate it at n = 4k points. This gives a codeword that's 4
   times longer (rate 1/4).
3. Commit to the encoded matrix column by column with a Merkle tree, each leaf salted.
4. The verifier (via Fiat-Shamir) sends random challenges, and the prover answers with
   a few polynomials that combine the rows:
   - code test: a random combination of rows must also be a codeword;
   - linear test: the linear constraints hold, checked through one random combination;
   - quadratic test: X*Y = Z holds for the gate rows, and B*B = B for the bit rows.
5. The prover finds a proof-of-work nonce: a number whose hash with the transcript
   starts with 20 zero bits, which takes about a million tries.
6. The verifier picks t = 361 random columns, the prover opens them, and the verifier
   checks that the polynomials it was sent agree with the opened columns.

Why it's sound: if the matrix doesn't encode a satisfying assignment, the answers in
step 4 must disagree with the committed columns on a large share of positions. With
the conservative lemma from the Ligero paper, a cheating matrix is caught at a random
column with probability at least 3/16, so all 361 miss with probability about
(13/16)^361, roughly 2^-108. Each test's random challenges are fooled with probability
about 2^-50, so each is repeated σ = 3 times.

Step 5 is there for Fiat-Shamir. A cheater who can retry offline (section 6) would
otherwise get new columns for the price of a few hashes. With the proof of work each
retry costs about 2^20 hashes, so security against retries is about 108 + 20 = 128
bits. `Params::soundness_bits` computes this, and docs/PLAN.md §6.2 derives it.

Why it's zero-knowledge: each row has k - ℓ random values mixed in. Opening t columns
reveals t evaluations of each row polynomial, and as long as t ≤ k - ℓ those look
uniformly random. The polynomials in step 4 are masked with extra random rows for the
same reason.

That gives the proof budget. The weights are their own committed matrix (an "external"
commitment, `matrix.rs`), opened by every proof at fresh random columns. With
k - ℓ = 2048 random values per row and 361 columns per proof, the weights stay hidden
for floor(2048 / 361) = 5 proofs. After that, enough evaluations would pin the row
polynomials down. The tests in `zk_tests.rs` check exactly that with linear algebra.

"Hidden" means the proofs reveal nothing beyond their statements, and statements do
reveal things. A verdict claim answers one query to the guard, and so does each receipt.
The budget counts what openings leak, not what answers leak: someone who can ask
for enough verdicts can learn the model by querying it, zero knowledge or not.

Parameters: k = 4096, ℓ = 2048, n = 16384, t = 361, 20 bits of work, and each test is
repeated σ = 3 times.

## 9. Claims, commitments and files

Code: `crates/redline-cli/src/zk.rs`.

This ties sections 7 and 8 into the `commit`, `prove`, `verify` and `open` commands.

`commit` encodes the weights as a Ligero matrix and publishes `C_G`: the parameters,
the model's shape, the weight count and the Merkle root. The lab keeps the seed that
randomized the matrix in a secret file, which lets it rebuild the same matrix later.

`prove` builds the claim's circuit, fills in the witness from the model, and runs
Ligero with the weight commitment as an external. It writes the proof and an
attestation: a text file with the claim, every public input, both roots, the proof's
SHA-256, and a list of assumptions the claim depends on. The assumptions are there so a
reader knows what "verified" actually covers.

`verify` rebuilds the circuit from the attestation and checks the proof. It needs only
public files.

Counterexamples add a second external commitment `h` to the suffix. The red teamer
publishes the proof (priority once it is logged with a timestamp, with the attack still
hidden from the public; the lab, which proves it with its weights, sees it) and later
publishes the `.reveal` file, its suffix and seed; `open` recomputes `h` from them.

The secret file counts proof openings. `prove` refuses a 5th claim and points to
`recommit`, which uses the last opening to move the weights to a fresh commitment with
an equality proof. Without that reserve, a lab that used up a commitment would have to
start a new, unrelated one, and its earlier claims would no longer apply.

## 10. Signatures and receipts

Code: `crates/redline-crypto/src/xmss.rs`, `crates/redline-cli/src/receipt.rs`.

Everything so far needs the prover to hold the weights. Against a closed guard behind
an API, the red teamer only sees answers. So the lab signs each answer, and the
signatures are what the red teamer presents.

The signature scheme is hash-based, so it rests on SHA-256 like everything else.

A WOTS+ key signs one message. Each signing key holds 67 hash chains of 15 steps. To
sign, split the message digest into 64 base-16 digits, and for a digit d reveal step d
of its chain; the verifier hashes forward to step 15 and compares with the public key.
On its own that's forgeable: anyone can hash a revealed value further and sign a larger
digit. So 3 more checksum digits encode sum(15 - d_i). Raising any message digit
lowers the checksum, which would require going backwards on a checksum chain.

An XMSS-style tree combines 2^h one-time keys (1,024 at the default height 10) under
one Merkle root, which becomes the public key. A signature carries the leaf index, the
one-time signature and the authentication path. Every hash includes an address (key,
chain, step, tree node), so every hash call in the scheme has a distinct input and an
attacker can't target many of them at once.

The scheme is stateful. Signing the same leaf twice reveals enough to forge, so the
secret key's next-leaf counter is written to disk before a signature is released. Two
processes signing at once would both read the same counter, so `receipt` holds a lock
file while it signs, and writes the counter atomically (a temporary file with mode
0600, synced, then renamed). This is why the README says never to restore an old
signing secret.

A receipt signs: the key, the weight commitment `C_G`, a salted hash of the input, the
input's length, and the verdict. A mode-2 evasion is two receipts:

- a flagged receipt for x, which the red teamer opens publicly;
- a benign receipt for a hidden input of length |x| + a.

Before disclosure, once logged with a timestamp, that's priority: the lab's own guard
waved through some input of that length. The receipt has no time field, so the log
supplies the time. The lab sees the input, since it ran the guard on it. Opening the second receipt shows the input is x‖α with α in Σ, which is the
evasion. A receipt is still only the lab's signed word. A `verdict` proof on the
disclosed input turns it into a statement about `C_G`.

## 11. The Lean proof

Code: `lean/`. `lean/README.md` has the file list and the theorem statement.

Sections 4 and 7 trust that the interval bound is actually sound. Tests check that on
small models, but tests can't cover every input. Lean is a proof assistant: you write
definitions and proofs, and it checks every step.

`Redline/Model.lean` defines the guard over Lean's `Int`, mirroring
`redline-model/src/lib.rs` line by line. `Redline/Bound.lean` defines the interval
checker, mirroring `Certifier::bound`. `Redline/Soundness.lean` proves:

```
certify_sound: if the guard flags x and the checker reports radius r,
               then every suffix over Σ of length at most r leaves x flagged.
```

The proof goes bottom up, the same way the bound is built: `act` is monotone, so window
bounds hold; window bounds add up to pooled-sum bounds; floor division is monotone; the
sign-split head preserves bounds; a positive lower bound means flagged. Most steps are
closed by `omega`, Lean's decision procedure for integer arithmetic. It uses only core
Lean, not Mathlib.

The column bounds are a parameter of the theorem: it only assumes lo ≤ table entry ≤ hi
for each t in Σ. So it covers the Rust checker, which uses exact minima, and it admits
the circuit's committed bounds. It covers the checker the circuit is designed to
compute. That the circuit computes it is proven per gadget and tested as a whole:
`Redline/Gadgets.lean` shows that each gadget's constraints, which hold mod p, give the
integer operation when the values have room below p, and `Redline/Shape.lean` shows that
a shape passing `Shape::validate` gives that room. How the circuits wire the gadgets
together is not proven.

`Redline/Claims.lean` says what each zero-knowledge claim means, as a statement about
the shape and weights a commitment fixes. A VALID result means some well-formed shape
and weights with the attested id satisfy the claim. Two claims on one id are about one
guard, which is what lets a certificate and an accuracy claim be read together.

What it doesn't prove is that the Rust code computes the same thing as the Lean
definitions. That's tested: `redline lean-vectors` exports Rust's results and the Lean
executable (`lean/Main.lean`) recomputes them (`scripts/lean-difftest.sh`). The two
methods catch different bugs. Clamping at 254 instead of 255 changes both the spec and
the checker consistently, so the proof still goes through, but the vectors disagree
with Rust.

## 12. The report

Code: `crates/redline-cli/src/report.rs`.

`redline report` writes one static HTML page: the bracket for each flagged injection,
computed from the model, with proven results drawn on top. Proven results come from a
board, a directory of public artifacts (commitments, attestations, keys, receipts). The
page verifies every artifact when it's built and only marks a cell if the claim matches
the same commitment, the same prompt, and a compatible alphabet.

The difference between the two kinds of cell is the point of the page. A computed cell
is evidence about a model file you have. A proven cell is evidence about a commitment,
and anyone holding the board can check it.

## 13. How it's tested

`cargo test` runs 121 tests in about 7 seconds. A few methods recur:

- Exhaustive oracles. On small random models, every suffix can be enumerated, so every
  bound and every attack result is checked against the truth.
- Differential tests. The circuits must reproduce the Rust reference exactly, and the
  Lean spec must reproduce Rust (section 11).
- Mutation testing. Planted bugs are kept as patches in `mutants/`: 47 in the Rust
  code, 7 in signatures and 16 in Lean. Each patch names the command that must fail,
  and `scripts/mutants.sh` applies each one, runs it, and reverts it, in about three
  minutes. Two signature mutants survive because they're equivalent: they don't make
  the scheme insecure. The original hand-planted set (48, 7 and 19) wasn't kept, so
  `mutants/` recreates it from the docs, plus a mutant for each fix of review 1.
  Recreating it found three survivors, each now killed by a new test: the exact DP
  stopping one length before max_len, the certificate circuit failing closed one length
  early, and a verifier that skips the proof-of-work check. A fourth, a signature
  digest without the public seed, turned out equivalent (the root already depends on
  the seed) and was replaced.
- Lying provers. An honest witness satisfies an under-constrained circuit too, so
  honest tests can't find a missing constraint. The circuit builder has a test-only
  `lie` mode that produces forged but internally consistent witnesses (wrong quotients,
  flipped signs, double one-hots), and the prover has `prove_tampered` for forged rows
  and polynomials. Each forgery has to be caught by the specific check meant to stop
  it.

## Things to try

- Train a guard with `--robust-k 16` and without, and compare `bracket` on the same
  prompts.
- Run `certify` with `--method interval`, `exact` and `linear` on one prompt and see
  where the radii differ.
- Delete a range check in `gadgets.rs` and see which test catches it.
- Change `act` in `lean/Redline/Model.lean` to clamp at 254, then run `lake build` and
  `scripts/lean-difftest.sh`, and see which one notices.
- Sign two receipts after restoring an old copy of a signing secret, and work out why
  that's dangerous.
