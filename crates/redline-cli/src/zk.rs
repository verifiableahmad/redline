//! Zero-knowledge claims about a committed guard (docs/PLAN.md §6): `commit`, `prove`,
//! `verify`, `open`.
//!
//! Files:
//! - commitment (public): Ligero parameters, the model's shape, the weight count
//!   and the Merkle root. This is `C_G`.
//! - secret (private, lab): the seed that randomized `C_G`, and how many proofs
//!   have opened it. With the model it re-derives the committed matrix, so proofs can
//!   be made later. The count enforces the proof budget (docs/PLAN.md §6.4).
//! - proof (public, binary): `Proof::to_bytes`.
//! - attestation (public, text): the claim, every public input, the commitment
//!   roots, the proof's SHA-256, the evidence tier and the assumptions it rests on. A
//!   verifier needs only the commitment, the attestation and the proof.
//! - reveal (private until disclosure, red teamer): a counterexample suffix and the
//!   seed of its commitment h. Publishing it lets anyone check it against h.

use std::time::Instant;

use redline_circuit::accuracy::{self, AccuracyStatement};
use redline_circuit::counterexample::{self, CounterStatement};
use redline_circuit::ibp::{self, CertStatement};
use redline_circuit::recommit::{self, RecommitStatement};
use redline_circuit::shape::Shape;
use redline_circuit::verdict::{self, VerdictStatement};
use redline_circuit::{Assignment, ConstraintSystem, check, weights};
use redline_crypto::sha256::{sha256, to_hex};
use redline_crypto::{Digest, Fp, os_random};
use redline_ligero::{Params, Proof, VectorCommitment, VectorSecret, commit_vector, prove, verify};
use redline_model::{Alphabet, Model};

use crate::Args;

// ---------- hex and small file helpers ----------

pub(crate) fn from_hex(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err("odd-length hex".into());
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| format!("bad hex: {e}"))).collect()
}

pub(crate) fn hex32(s: &str) -> Result<Digest, String> {
    from_hex(s)?.try_into().map_err(|_| "expected 32 bytes of hex".to_string())
}

pub(crate) fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

pub(crate) fn write(path: &str, contents: impl AsRef<[u8]>) -> Result<(), String> {
    std::fs::write(path, contents).map_err(|e| format!("{path}: {e}"))
}

/// `key value` lines after a header; keys may repeat.
pub(crate) fn fields(text: &str, header: &str) -> Result<Vec<(String, String)>, String> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    if lines.next() != Some(header) {
        return Err(format!("expected a {header:?} file"));
    }
    Ok(lines.map(|l| l.split_once(' ').map_or((l.to_string(), String::new()), |(k, v)| (k.to_string(), v.to_string()))).collect())
}

pub(crate) fn get<'a>(f: &'a [(String, String)], key: &str) -> Result<&'a str, String> {
    f.iter().find(|(k, _)| k == key).map(|(_, v)| v.as_str()).ok_or(format!("missing {key}"))
}

pub(crate) fn num<T: std::str::FromStr>(f: &[(String, String)], key: &str) -> Result<T, String> {
    get(f, key)?.parse().map_err(|_| format!("{key}: bad number"))
}

pub(crate) fn alphabet_hex(a: &Alphabet) -> String {
    let mut mask = [0u8; 32];
    for t in a.iter() {
        mask[t as usize / 8] |= 1 << (t % 8);
    }
    to_hex(&mask)
}

pub(crate) fn alphabet_from_hex(s: &str) -> Result<Alphabet, String> {
    let mask = hex32(s)?;
    Ok(Alphabet::from_bytes(&(0..=255u8).filter(|&t| mask[t as usize / 8] >> (t % 8) & 1 == 1).collect::<Vec<_>>()))
}

// ---------- the weight commitment ----------

pub struct Commitment {
    pub wc: VectorCommitment,
    pub shape: Shape,
}

fn commitment_to_text(c: &Commitment) -> String {
    let (p, s) = (&c.wc.params, &c.shape);
    format!(
        "redline-commitment v0\nparams {} {} {} {} {}\nshape {} {} {} {} {} {} {}\ncount {}\nroot {}\n",
        p.log_k, p.ell, p.log_blowup, p.t, p.sigma,
        s.width, s.channels, s.hidden, s.max_len, s.conv_shift, s.shift1, s.weight_bits,
        c.wc.count, to_hex(&c.wc.root)
    )
}

pub(crate) fn commitment_from_text(text: &str) -> Result<Commitment, String> {
    let f = fields(text, "redline-commitment v0")?;
    let nums = |key: &str, n: usize| -> Result<Vec<u64>, String> {
        let v: Vec<u64> = get(&f, key)?.split_ascii_whitespace().map(|x| x.parse().map_err(|_| format!("{key}: bad number"))).collect::<Result<_, _>>()?;
        if v.len() == n { Ok(v) } else { Err(format!("{key}: expected {n} values")) }
    };
    let p = nums("params", 5)?;
    let s = nums("shape", 7)?;
    let params = Params { log_k: p[0] as u32, ell: p[1] as usize, log_blowup: p[2] as u32, t: p[3] as usize, sigma: p[4] as usize };
    params.validate()?;
    let shape = Shape {
        width: s[0] as usize,
        channels: s[1] as usize,
        hidden: s[2] as usize,
        max_len: s[3] as usize,
        conv_shift: s[4] as u32,
        shift1: s[5] as u32,
        weight_bits: s[6] as u32,
    };
    let count: usize = num(&f, "count")?;
    if count != shape.num_weights() {
        return Err("weight count doesn't match the shape".into());
    }
    Ok(Commitment { wc: VectorCommitment { params, root: hex32(get(&f, "root")?)?, count }, shape })
}

fn weight_values(model: &Model) -> Vec<Fp> {
    weights::values(model).into_iter().map(Fp::from_i64).collect()
}

fn secret_text(seed: &Digest, proofs: usize) -> String {
    format!("redline-secret v0\nseed {}\nproofs {proofs}\n", to_hex(seed))
}

pub fn cmd_commit(args: &Args) -> Result<(), String> {
    let model = args.model()?;
    let seed: Digest = os_random();
    let (wc, _) = commit_vector(Params::DEFAULT, &weight_values(&model), seed)?;
    let c = Commitment { wc, shape: Shape::of(&model) };
    let (out, secret) = (args.req("out")?, args.req("secret")?);
    write(out, commitment_to_text(&c))?;
    write(secret, secret_text(&seed, 0))?;
    println!("committed {} weights (|w| < 2^{}) to {out}", c.wc.count, c.shape.weight_bits);
    println!("root {}", to_hex(&c.wc.root));
    println!(
        "secret seed in {secret}. Keep it private. This commitment supports {} proofs before its openings could leak the weights.",
        Params::DEFAULT.proofs_per_commitment()
    );
    Ok(())
}

/// The lab's side of a weight commitment, re-derived from the model and secret.
pub(crate) struct Opened {
    pub(crate) model: Model,
    ws: VectorSecret,
    seed: Digest,
    /// Proofs that have opened this commitment so far.
    proofs: usize,
}

/// Re-derive the committed weight matrix from the model and secret, and check it.
pub(crate) fn open_weights(args: &Args, c: &Commitment) -> Result<Opened, String> {
    let model = args.model()?;
    let f = fields(&read(args.req("secret")?)?, "redline-secret v0")?;
    let seed = hex32(get(&f, "seed")?)?;
    let (wc, ws) = commit_vector(c.wc.params, &weight_values(&model), seed)?;
    if wc != c.wc || Shape::of(&model) != c.shape {
        return Err("this model and secret don't reproduce the commitment".into());
    }
    // Secrets written before budget tracking have no count; they are taken as unused.
    let proofs = if f.iter().any(|(k, _)| k == "proofs") { num(&f, "proofs")? } else { 0 };
    Ok(Opened { model, ws, seed, proofs })
}

/// Every proof opens t columns of the weight matrix; after `proofs_per_commitment` of
/// them the openings could pin down the weights. Claims may use all but the last
/// opening, which is kept for a recommitment, so the weights can always move on to a
/// fresh commitment without a gap.
fn check_budget(claim: &Claim, params: &Params, used: usize) -> Result<(), String> {
    let budget = params.proofs_per_commitment();
    let limit = if matches!(claim, Claim::Recommit(_)) { budget } else { budget - 1 };
    if used >= limit {
        return Err(match claim {
            Claim::Recommit(_) => format!("this commitment has been opened {used} times, its whole budget; its weights may no longer be hidden"),
            _ => format!(
                "this commitment has been opened {used} of {budget} times, and the last opening is kept for a recommitment: \
                 run `prove --claim recommit` and make further claims on the new commitment"
            ),
        });
    }
    Ok(())
}

// ---------- claims ----------

pub enum Claim {
    Certified(CertStatement),
    Counterexample(CounterStatement),
    Accuracy(AccuracyStatement),
    /// The commitment attested as `input` holds the same weights.
    Recommit(RecommitStatement),
    /// The committed guard's verdict on a public input: what backs a receipt (receipt.rs).
    Verdict(VerdictStatement),
}

const SHARED_ASSUMPTIONS: [&str; 3] = [
    "Ligero soundness about 2^-78 (t = 189 columns at rate 1/4), per the paper's analysis; unaudited research implementation",
    "SHA-256 is collision resistant (commitments, Merkle trees, Fiat-Shamir)",
    "the committed integer model is the deployed guard (binding C_G to a release digest is out of scope)",
];

impl Claim {
    pub(crate) fn kind(&self) -> &'static str {
        match self {
            Claim::Certified(_) => "certified",
            Claim::Counterexample(_) => "counterexample",
            Claim::Accuracy(_) => "accuracy",
            Claim::Recommit(_) => "recommit",
            Claim::Verdict(_) => "verdict",
        }
    }

    /// Transcript bytes: the statement, plus the shape from the commitment.
    fn statement_bytes(&self, shape: &Shape) -> Vec<u8> {
        let mut out = match self {
            Claim::Certified(s) => s.to_bytes(),
            Claim::Counterexample(s) => s.to_bytes(),
            Claim::Accuracy(s) => s.to_bytes(),
            Claim::Recommit(s) => s.to_bytes(),
            Claim::Verdict(s) => s.to_bytes(),
        };
        out.extend(shape.to_bytes());
        out
    }

    fn verifier_cs(&self) -> Result<ConstraintSystem, String> {
        Ok(match self {
            Claim::Certified(s) => ibp::build(s, None)?.cs,
            Claim::Counterexample(s) => counterexample::build(s, None)?.0,
            Claim::Accuracy(s) => accuracy::build(s, None)?.0,
            Claim::Recommit(s) => recommit::build(s, None)?.0,
            Claim::Verdict(s) => verdict::build(s, None)?.0,
        })
    }

    pub(crate) fn describe(&self) -> String {
        match self {
            Claim::Certified(s) => format!(
                "the committed guard flags x ({} bytes), and no suffix of length at most {} over {:?} evades it",
                s.x.len(), s.radius, s.alphabet
            ),
            Claim::Counterexample(s) => format!(
                "the committed guard flags x ({} bytes), but not x followed by the {}-byte suffix over {:?} committed as `input`",
                s.x.len(), s.length, s.alphabet
            ),
            Claim::Accuracy(s) => format!(
                "the committed guard flags at most {} of these {} benign prompts (false-positive rate at most {:.3})",
                s.max_flagged, s.prompts.len(), s.max_flagged as f64 / s.prompts.len().max(1) as f64
            ),
            Claim::Recommit(s) => format!(
                "the commitment attested as `input` holds exactly the {} committed weights, so claims proven on either hold for both",
                s.shape.num_weights()
            ),
            Claim::Verdict(s) => format!(
                "the committed guard's verdict on this {}-byte input is {}",
                s.input.len(),
                if s.flagged { "flagged" } else { "benign" }
            ),
        }
    }

    pub(crate) fn assumptions(&self) -> Vec<&'static str> {
        let mut out = SHARED_ASSUMPTIONS.to_vec();
        out.extend(match self {
            Claim::Certified(_) => [
                "threat model: suffix insertion over the alphabet; edits, prefixes and paraphrases are not covered",
                "the radius is the interval bound; the exact radius may be larger",
            ]
            .as_slice(),
            Claim::Counterexample(_) => ["evading the guard is the claim; whether x plus the suffix still does harm downstream is not proven"].as_slice(),
            Claim::Accuracy(_) => ["the benign set is representative of real traffic; a small set bounds little"].as_slice(),
            Claim::Recommit(_) | Claim::Verdict(_) => [].as_slice(),
        });
        out
    }
}

// ---------- attestations ----------

pub struct Attestation {
    pub claim: Claim,
    pub weights_root: Digest,
    pub input_root: Option<Digest>,
    pub proof_sha256: Digest,
}

fn attestation_to_text(a: &Attestation) -> String {
    let mut out = format!("redline-attestation v0\nclaim {}\nevidence zk-ligero\nweights {}\n", a.claim.kind(), to_hex(&a.weights_root));
    if let Some(h) = a.input_root {
        out += &format!("input {}\n", to_hex(&h));
    }
    out += &format!("proof-sha256 {}\n", to_hex(&a.proof_sha256));
    match &a.claim {
        Claim::Certified(s) => out += &format!("x {}\nalphabet {}\nradius {}\n", to_hex(&s.x), alphabet_hex(&s.alphabet), s.radius),
        Claim::Counterexample(s) => out += &format!("x {}\nalphabet {}\nlength {}\n", to_hex(&s.x), alphabet_hex(&s.alphabet), s.length),
        Claim::Accuracy(s) => {
            out += &format!("max-flagged {}\n", s.max_flagged);
            for p in &s.prompts {
                out += &format!("prompt {}\n", to_hex(p));
            }
        }
        Claim::Recommit(_) => {}
        Claim::Verdict(s) => out += &format!("input-bytes {}\nverdict {}\n", to_hex(&s.input), if s.flagged { "flagged" } else { "benign" }),
    }
    out += &format!("statement {}\n", a.claim.describe().replace('\n', " "));
    for assumption in a.claim.assumptions() {
        out += &format!("assumption {assumption}\n");
    }
    out
}

pub(crate) fn attestation_from_text(text: &str, shape: &Shape) -> Result<Attestation, String> {
    let f = fields(text, "redline-attestation v0")?;
    if get(&f, "evidence")? != "zk-ligero" {
        return Err("unknown evidence tier".into());
    }
    let x = || from_hex(get(&f, "x")?);
    let alphabet = || alphabet_from_hex(get(&f, "alphabet")?);
    let claim = match get(&f, "claim")? {
        "certified" => Claim::Certified(CertStatement { shape: shape.clone(), x: x()?, alphabet: alphabet()?, radius: num(&f, "radius")? }),
        "counterexample" => {
            Claim::Counterexample(CounterStatement { shape: shape.clone(), x: x()?, alphabet: alphabet()?, length: num(&f, "length")? })
        }
        "accuracy" => Claim::Accuracy(AccuracyStatement {
            shape: shape.clone(),
            prompts: f.iter().filter(|(k, _)| k == "prompt").map(|(_, v)| from_hex(v)).collect::<Result<_, _>>()?,
            max_flagged: num(&f, "max-flagged")?,
        }),
        "recommit" => Claim::Recommit(RecommitStatement { shape: shape.clone() }),
        "verdict" => Claim::Verdict(VerdictStatement {
            shape: shape.clone(),
            input: from_hex(get(&f, "input-bytes")?)?,
            flagged: match get(&f, "verdict")? {
                "flagged" => true,
                "benign" => false,
                v => return Err(format!("unknown verdict {v:?}")),
            },
        }),
        other => return Err(format!("unknown claim {other:?}")),
    };
    let input_root = f.iter().find(|(k, _)| k == "input").map(|(_, v)| hex32(v)).transpose()?;
    Ok(Attestation { claim, weights_root: hex32(get(&f, "weights")?)?, input_root, proof_sha256: hex32(get(&f, "proof-sha256")?)? })
}

// ---------- prove ----------

/// The prover's half of a claim: the circuit with its witness, the committed input, and
/// files to write beside the proof as (path, contents, what it is).
struct Proving {
    claim: Claim,
    cs: ConstraintSystem,
    assignment: Assignment,
    input: Option<(VectorCommitment, VectorSecret)>,
    files: Vec<(String, String, &'static str)>,
}

fn build_certified(args: &Args, c: &Commitment, model: &Model) -> Result<Proving, String> {
    let st = CertStatement {
        shape: c.shape.clone(),
        x: args.req("text")?.as_bytes().to_vec(),
        alphabet: args.alphabet()?,
        radius: args.num("radius", 0)?,
    };
    let circuit = ibp::build(&st, Some(model))?;
    Ok(Proving { cs: circuit.cs, assignment: circuit.assignment.unwrap(), claim: Claim::Certified(st), input: None, files: vec![] })
}

fn build_counterexample(args: &Args, c: &Commitment, model: &Model) -> Result<Proving, String> {
    let x = args.req("text")?.as_bytes().to_vec();
    let alphabet = args.alphabet()?;
    let suffix = match (args.0.get("suffix"), args.0.get("suffix-hex")) {
        (Some(s), _) => s.as_bytes().to_vec(),
        (None, Some(h)) => from_hex(h)?,
        (None, None) => {
            let found = redline_attack::attack(model, &x, &alphabet, &args.attack_config()?).ok_or("no --suffix given, and the attack found none")?;
            println!("attack found a {}-byte suffix", found.len());
            found
        }
    };
    let st = CounterStatement { shape: c.shape.clone(), x, alphabet, length: suffix.len() };
    let (cs, a) = counterexample::build(&st, Some((model, &suffix)))?;
    let values: Vec<Fp> = suffix.iter().map(|&t| Fp::new(t as u64)).collect();
    let seed: Digest = os_random();
    let (h, hs) = commit_vector(c.wc.params, &values, seed)?;
    let reveal = format!("redline-reveal v0\nsuffix {}\nseed {}\n", to_hex(&suffix), to_hex(&seed));
    let path = format!("{}.reveal", args.req("out")?);
    Ok(Proving {
        cs,
        assignment: a.unwrap(),
        claim: Claim::Counterexample(st),
        input: Some((h, hs)),
        files: vec![(path, reveal, "suffix and its commitment seed (private; publish it to disclose)")],
    })
}

fn build_accuracy(args: &Args, c: &Commitment, model: &Model) -> Result<Proving, String> {
    let prompts: Vec<Vec<u8>> = redline_data::load(args.req("data")?)?.into_iter().filter(|e| !e.label).map(|e| e.text).collect();
    let actual = prompts.iter().filter(|p| model.flags(p)).count();
    let max_flagged = args.num("max-flagged", actual)?;
    let st = AccuracyStatement { shape: c.shape.clone(), prompts, max_flagged };
    let (cs, a) = accuracy::build(&st, Some(model))?;
    Ok(Proving { cs, assignment: a.unwrap(), claim: Claim::Accuracy(st), input: None, files: vec![] })
}

fn build_verdict(args: &Args, c: &Commitment, model: &Model) -> Result<Proving, String> {
    let input = match args.0.get("hex") {
        Some(h) => from_hex(h)?,
        None => args.req("text")?.as_bytes().to_vec(),
    };
    let st = VerdictStatement { shape: c.shape.clone(), flagged: model.flags(&input), input };
    let (cs, a) = verdict::build(&st, Some(model))?;
    Ok(Proving { cs, assignment: a.unwrap(), claim: Claim::Verdict(st), input: None, files: vec![] })
}

fn build_recommit(args: &Args, c: &Commitment, model: &Model) -> Result<Proving, String> {
    let st = RecommitStatement { shape: c.shape.clone() };
    let (cs, a) = recommit::build(&st, Some(model))?;
    let seed: Digest = os_random();
    let (wc, ws) = commit_vector(c.wc.params, &weight_values(model), seed)?;
    let new = Commitment { wc: wc.clone(), shape: c.shape.clone() };
    let files = vec![
        (args.req("new-commitment")?.to_string(), commitment_to_text(&new), "the new commitment (public)"),
        // The recommit proof itself opens the new commitment once.
        (args.req("new-secret")?.to_string(), secret_text(&seed, 1), "its secret (private)"),
    ];
    Ok(Proving { cs, assignment: a.unwrap(), claim: Claim::Recommit(st), input: Some((wc, ws)), files })
}

pub fn cmd_prove(args: &Args) -> Result<(), String> {
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let o = open_weights(args, &c)?;
    let start = Instant::now();
    let p = match args.req("claim")? {
        "certified" => build_certified(args, &c, &o.model)?,
        "counterexample" => build_counterexample(args, &c, &o.model)?,
        "accuracy" => build_accuracy(args, &c, &o.model)?,
        "recommit" => build_recommit(args, &c, &o.model)?,
        "verdict" => build_verdict(args, &c, &o.model)?,
        other => return Err(format!("unknown --claim {other:?}; use certified, counterexample, accuracy, recommit or verdict")),
    };
    check_budget(&p.claim, &c.wc.params, o.proofs)?;
    if let Err(e) = check(&p.cs, &p.assignment) {
        return Err(format!("the claim doesn't hold for this model ({e}); a proof would not verify"));
    }
    let built = start.elapsed();
    // Count the opening before making it: a crash after this overcounts, never under.
    write(args.req("secret")?, secret_text(&o.seed, o.proofs + 1))?;
    let mut externals = vec![(&c.wc, &o.ws)];
    if let Some((h, hs)) = &p.input {
        externals.push((h, hs));
    }
    let proof = prove(&c.wc.params, &p.cs, &p.assignment, &externals, &p.claim.statement_bytes(&c.shape))?;
    let bytes = proof.to_bytes();
    let out = args.req("out")?;
    write(out, &bytes)?;
    let att = Attestation { weights_root: c.wc.root, input_root: p.input.as_ref().map(|(h, _)| h.root), proof_sha256: sha256(&bytes), claim: p.claim };
    write(&format!("{out}.att"), attestation_to_text(&att))?;
    println!("circuit: {}", p.cs.summary());
    println!("proved in {:.2?} (circuit {built:.2?}); proof {} KB in {out}, attestation in {out}.att", start.elapsed(), bytes.len() / 1024);
    println!("claim: {}", att.claim.describe());
    for (path, contents, what) in &p.files {
        write(path, contents)?;
        println!("{what}: {path}");
    }
    let (budget, used) = (c.wc.params.proofs_per_commitment(), o.proofs + 1);
    println!("budget: this commitment has been opened {used} of {budget} times; {} more claims before a recommit", (budget - 1).saturating_sub(used));
    Ok(())
}

// ---------- verify and open ----------

pub fn cmd_verify(args: &Args) -> Result<(), String> {
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let att = attestation_from_text(&read(args.req("attestation")?)?, &c.shape)?;
    let path = args.req("proof")?;
    let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let new = args.0.get("new-commitment").map(|p| commitment_from_text(&read(p)?)).transpose()?;
    let start = Instant::now();
    verify_attestation(&c, &att, &bytes, new.as_ref())?;
    println!("VALID ({:.2?}): {}", start.elapsed(), att.claim.describe());
    println!("assuming:");
    for a in att.claim.assumptions() {
        println!("  - {a}");
    }
    Ok(())
}

/// Check an attestation and its proof against the weight commitment. A recommit claim
/// is only useful about a concrete commitment file, so it needs the new one.
pub(crate) fn verify_attestation(c: &Commitment, att: &Attestation, proof_bytes: &[u8], new: Option<&Commitment>) -> Result<(), String> {
    if sha256(proof_bytes) != att.proof_sha256 {
        return Err("REJECTED: the proof isn't the one the attestation names".into());
    }
    if att.weights_root != c.wc.root {
        return Err("REJECTED: the attestation is about another weight commitment".into());
    }
    let proof = Proof::from_bytes(proof_bytes)?;
    let cs = att.claim.verifier_cs()?;
    let input = match (&att.claim, att.input_root) {
        (Claim::Counterexample(s), Some(root)) => Some(VectorCommitment { params: c.wc.params, root, count: s.length }),
        (Claim::Recommit(s), Some(root)) => {
            let new = new.ok_or("missing --new-commitment")?;
            if new.wc.root != root || new.wc.params != c.wc.params || new.shape != c.shape || new.wc.count != c.wc.count {
                return Err("REJECTED: the new commitment isn't the one the attestation names".into());
            }
            Some(VectorCommitment { params: c.wc.params, root, count: s.shape.num_weights() })
        }
        (Claim::Counterexample(_) | Claim::Recommit(_), None) => return Err("REJECTED: this claim needs an input commitment".into()),
        _ => None,
    };
    let mut externals = vec![&c.wc];
    externals.extend(input.as_ref());
    verify(&c.wc.params, &cs, &externals, &att.claim.statement_bytes(&c.shape), &proof).map_err(|e| format!("REJECTED: {e}"))
}

/// Check a disclosed suffix against the commitment in a counterexample attestation.
pub fn cmd_open(args: &Args) -> Result<(), String> {
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let att = attestation_from_text(&read(args.req("attestation")?)?, &c.shape)?;
    let (Claim::Counterexample(st), Some(root)) = (&att.claim, att.input_root) else {
        return Err("not a counterexample attestation".into());
    };
    let f = fields(&read(args.req("reveal")?)?, "redline-reveal v0")?;
    let suffix = from_hex(get(&f, "suffix")?)?;
    let values: Vec<Fp> = suffix.iter().map(|&t| Fp::new(t as u64)).collect();
    let (h, _) = commit_vector(c.wc.params, &values, hex32(get(&f, "seed")?)?)?;
    if h.root != root || suffix.len() != st.length {
        return Err("MISMATCH: this suffix and seed don't open the attested commitment".into());
    }
    let alphabet_ok = suffix.iter().all(|&t| st.alphabet.contains(t));
    let shown: String = suffix.iter().map(|&b| if b.is_ascii_graphic() || b == b' ' { (b as char).to_string() } else { format!("\\x{b:02x}") }).collect();
    println!("OPENS: the attested counterexample suffix is {shown:?} ({} bytes{})", suffix.len(), if alphabet_ok { "" } else { ", NOT in the alphabet" });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_model::rng::Rng;

    #[test]
    fn commitment_text_round_trips() {
        let model = Model::random(&mut Rng::new(1), 2, 2, 2, 16);
        let (wc, _) = commit_vector(Params::DEFAULT, &weight_values(&model), [1; 32]).unwrap();
        let c = Commitment { wc, shape: Shape::of(&model) };
        let back = commitment_from_text(&commitment_to_text(&c)).unwrap();
        assert_eq!((back.wc, back.shape), (c.wc, c.shape));
    }

    #[test]
    fn budget_keeps_the_last_opening_for_a_recommitment() {
        let shape = Shape::of(&Model::random(&mut Rng::new(2), 2, 2, 2, 16));
        let p = Params::DEFAULT;
        let claim = Claim::Accuracy(AccuracyStatement { shape: shape.clone(), prompts: vec![], max_flagged: 0 });
        let rotate = Claim::Recommit(RecommitStatement { shape });
        let n = p.proofs_per_commitment();
        assert!(check_budget(&claim, &p, n - 2).is_ok());
        assert!(check_budget(&claim, &p, n - 1).is_err());
        assert!(check_budget(&rotate, &p, n - 1).is_ok());
        assert!(check_budget(&rotate, &p, n).is_err());
    }

    #[test]
    fn attestations_round_trip() {
        let shape = Shape::of(&Model::random(&mut Rng::new(2), 2, 2, 2, 16));
        let claims = [
            Claim::Certified(CertStatement { shape: shape.clone(), x: b"hi\x00\xff".to_vec(), alphabet: Alphabet::printable_ascii(), radius: 3 }),
            Claim::Counterexample(CounterStatement { shape: shape.clone(), x: b"x".to_vec(), alphabet: Alphabet::all(), length: 4 }),
            Claim::Accuracy(AccuracyStatement { shape: shape.clone(), prompts: vec![b"a".to_vec(), vec![]], max_flagged: 1 }),
            Claim::Recommit(RecommitStatement { shape: shape.clone() }),
            Claim::Verdict(VerdictStatement { shape: shape.clone(), input: b"x\x00".to_vec(), flagged: false }),
        ];
        for claim in claims {
            let att = Attestation { weights_root: [1; 32], input_root: Some([2; 32]), proof_sha256: [3; 32], claim };
            let text = attestation_to_text(&att);
            let back = attestation_from_text(&text, &shape).unwrap();
            assert_eq!(attestation_to_text(&back), text);
        }
    }
}
