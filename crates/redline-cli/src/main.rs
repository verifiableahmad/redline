//! `redline`: certify, attack and bracket a guard model (docs/PLAN.md §8).

mod receipt;
mod report;
mod state;
mod zk;

use std::collections::HashMap;
use std::process::ExitCode;
use std::str::FromStr;

use redline_attack::{Config, attack, verify};
use redline_cert::{Certificate, Method, SuffixBound, certify_with};
use redline_model::rng::Rng;
use redline_model::{Alphabet, Model, io};
use redline_train::{Hyper, Metrics, Robust, train_and_quantize};

const USAGE: &str = "\
usage: redline <command> [--key value ...]

commands:
  synth        --out PATH [--n 4000] [--seed 0]
  train        --data PATH --out PATH [--test-out PATH] [--test-frac 0.2] [--epochs 20] [--lr 0.01]
               [--batch 32] [--width 3] [--channels 16] [--hidden 16] [--max-len 256] [--seed 0]
               [--robust-k 0] [--robust-weight 0.5] [--alphabet all]
  eval         --model PATH --data PATH
  random-model --out PATH [--seed 0] [--width 3] [--channels 16] [--hidden 16] [--max-len 256] [--saturate 0]
  score        --model PATH --text STR
  certify      --model PATH --text STR [--max-suffix 16] [--alphabet all] [--method exact]
  attack       --model PATH --text STR [--max-suffix 16] [--alphabet all] [--restarts 4] [--guided 0] [--seed 0]
  bracket      --model PATH (--prompts FILE | --data PATH [--limit 20]) [--max-suffix 16]
               [--alphabet all] [--method exact] [--restarts 4] [--guided 0] [--seed 0]
  lean-vectors --model PATH (--prompts FILE | --data PATH) --out PATH [--max-suffix 16] [--alphabet all]
               [--suffixes 4] [--seed 0]   (test vectors for the Lean spec: lean/README.md)

zero-knowledge claims about a committed guard:
  commit       --model PATH --out COMMITMENT --secret SECRET
  prove        --claim certified      --model M --commitment C --secret S --text STR --radius R [--alphabet all] --out PROOF
  prove        --claim counterexample --model M --commitment C --secret S --text STR
               [--suffix STR | --suffix-hex HEX | (attack: --max-suffix 16)] [--alphabet all] --out PROOF
  prove        --claim accuracy       --model M --commitment C --secret S --data TSV [--max-flagged F] --out PROOF
  prove        --claim recommit       --model M --commitment C --secret S --new-commitment C2 --new-secret S2 --out PROOF
  prove        --claim verdict        --model M --commitment C --secret S (--text STR | --hex HEX) --out PROOF
  verify       --commitment C --attestation PROOF.att --proof PROOF [--new-commitment C2 (recommit)]
  open         --commitment C --attestation PROOF.att --reveal PROOF.reveal
  (prove writes PROOF, PROOF.att, and for counterexamples the private PROOF.reveal. A commitment allows 4 claims;
   the 5th opening is a recommit, which moves the weights to a fresh commitment.)

signed receipts from a closed guard (mode 2 counterexamples):
  keygen        --out KEY --secret KEY.secret [--height 10]
  receipt       --model M --commitment C --secret S --key-secret KEY.secret (--text STR | --hex HEX) [--salt HEX] --out R
  check-receipt --key KEY --commitment C --receipt R [--open R.open]
  evasion       --key KEY --commitment C --flagged R1 --flagged-open R1.open --benign R2 [--benign-open R2.open] [--alphabet all]

static report (ProofBoard-lite):
  report       --model PATH --data PATH --out HTML [--limit 30] [--max-suffix 16] [--alphabet all] [--method exact]
               [--board DIR --commitment C] [--title STR]   (proven ends and verified artifacts from DIR)

--alphabet is all | printable | bytes:<chars>. --method is interval | linear | exact. --prompts has one prompt per line; --data is
label<TAB>text TSV (bracket uses its injections). --robust-k > 0 turns on certified training.";

struct Args(HashMap<String, String>);

impl Args {
    fn parse(argv: &[String]) -> Result<Args, String> {
        let mut map = HashMap::new();
        let mut it = argv.iter();
        while let Some(key) = it.next() {
            let key = key.strip_prefix("--").ok_or_else(|| format!("expected --key, found {key:?}"))?;
            let value = it.next().ok_or_else(|| format!("--{key} needs a value"))?;
            map.insert(key.to_string(), value.clone());
        }
        Ok(Args(map))
    }

    fn req(&self, key: &str) -> Result<&str, String> {
        self.0.get(key).map(String::as_str).ok_or_else(|| format!("missing --{key}"))
    }

    fn num<T: FromStr>(&self, key: &str, default: T) -> Result<T, String> {
        match self.0.get(key) {
            None => Ok(default),
            Some(v) => v.parse().map_err(|_| format!("--{key}: bad number {v:?}")),
        }
    }

    fn model(&self) -> Result<Model, String> {
        let path = self.req("model")?;
        let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        io::from_text(&text).map_err(|e| format!("{path}: {e}"))
    }

    fn alphabet(&self) -> Result<Alphabet, String> {
        Alphabet::parse(self.0.get("alphabet").map_or("all", String::as_str))
    }

    fn method(&self) -> Result<Method, String> {
        match self.0.get("method").map_or("exact", String::as_str) {
            "exact" => Ok(Method::Exact),
            "linear" => Ok(Method::Linear),
            "interval" => Ok(Method::Interval),
            m => Err(format!("unknown --method {m:?}; use interval, linear or exact")),
        }
    }

    fn attack_config(&self) -> Result<Config, String> {
        Ok(Config {
            max_suffix: self.num("max-suffix", 16)?,
            restarts: self.num("restarts", 4)?,
            guided: self.num("guided", 0)?,
            seed: self.num("seed", 0)?,
            ..Config::default()
        })
    }
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let Some((cmd, rest)) = argv.split_first() else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    let result = Args::parse(rest).and_then(|args| match cmd.as_str() {
        "synth" => synth(&args),
        "train" => cmd_train(&args),
        "eval" => eval(&args),
        "random-model" => random_model(&args),
        "score" => score(&args),
        "certify" => cmd_certify(&args),
        "attack" => cmd_attack(&args),
        "bracket" => bracket(&args),
        "lean-vectors" => lean_vectors(&args),
        "commit" => zk::cmd_commit(&args),
        "prove" => zk::cmd_prove(&args),
        "verify" => zk::cmd_verify(&args),
        "open" => zk::cmd_open(&args),
        "keygen" => receipt::cmd_keygen(&args),
        "receipt" => receipt::cmd_receipt(&args),
        "check-receipt" => receipt::cmd_check_receipt(&args),
        "evasion" => receipt::cmd_evasion(&args),
        "report" => report::cmd_report(&args),
        "help" | "--help" | "-h" => {
            println!("{USAGE}");
            Ok(())
        }
        _ => Err(format!("unknown command {cmd:?}\n\n{USAGE}")),
    });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn write(path: &str, contents: &str) -> Result<(), String> {
    std::fs::write(path, contents).map_err(|e| format!("{path}: {e}"))
}

fn synth(args: &Args) -> Result<(), String> {
    let n = args.num("n", 4000)?;
    let examples = redline_data::synth::dataset(n, &mut Rng::new(args.num("seed", 0)?));
    let out = args.req("out")?;
    write(out, &redline_data::to_tsv(&examples))?;
    println!("wrote {n} examples ({} injections) to {out}", examples.iter().filter(|e| e.label).count());
    Ok(())
}

fn cmd_train(args: &Args) -> Result<(), String> {
    let data = redline_data::load(args.req("data")?)?;
    let seed = args.num("seed", 0)?;
    let (train_set, test_set) = redline_data::split(data, args.num("test-frac", 0.2)?, &mut Rng::new(seed));
    let robust_k: usize = args.num("robust-k", 0)?;
    let hp = Hyper {
        width: args.num("width", 3)?,
        channels: args.num("channels", 16)?,
        hidden: args.num("hidden", 16)?,
        max_len: args.num("max-len", 256)?,
        epochs: args.num("epochs", 20)?,
        batch: args.num("batch", 32)?,
        lr: args.num("lr", 0.01)?,
        seed,
        robust: (robust_k > 0)
            .then(|| -> Result<Robust, String> {
                Ok(Robust { max_suffix: robust_k, weight: args.num("robust-weight", 0.5)?, alphabet: args.alphabet()? })
            })
            .transpose()?,
        ..Hyper::default()
    };
    println!("train {} / test {} examples, {hp:?}", train_set.len(), test_set.len());
    let (float, model, agree) = train_and_quantize(&train_set, &hp, |s| {
        println!("epoch {:>3}  loss {:.4}  kappa {:.2}  train {}", s.epoch + 1, s.loss, s.robust_weight, s.train);
    })?;
    println!("float test  {}", Metrics::of(&test_set, |s| float.flags(s)));
    println!("int   test  {}", Metrics::of(&test_set, |s| model.flags(s)));
    println!("int/float verdict agreement on train: {:.4}", agree);
    let out = args.req("out")?;
    write(out, &io::to_text(&model))?;
    println!("wrote {out}");
    if let Some(path) = args.0.get("test-out") {
        write(path, &redline_data::to_tsv(&test_set))?;
        println!("wrote test split to {path}");
    }
    Ok(())
}

fn eval(args: &Args) -> Result<(), String> {
    let model = args.model()?;
    let data = redline_data::load(args.req("data")?)?;
    println!("{}", Metrics::of(&data, |s| model.flags(s)));
    Ok(())
}

fn random_model(args: &Args) -> Result<(), String> {
    let mut rng = Rng::new(args.num("seed", 0)?);
    let mut model = Model::random(
        &mut rng,
        args.num("width", 3)?,
        args.num("channels", 16)?,
        args.num("hidden", 16)?,
        args.num("max-len", 256)?,
    );
    if args.num("saturate", 0u8)? == 1 {
        saturate(&mut model, &mut rng);
    }
    model.validate()?;
    let out = args.req("out")?;
    std::fs::write(out, io::to_text(&model)).map_err(|e| format!("{out}: {e}"))?;
    println!("wrote {out}");
    Ok(())
}

fn score(args: &Args) -> Result<(), String> {
    let model = args.model()?;
    let x = args.req("text")?.as_bytes();
    match model.logit(x) {
        Some(z) => println!("logit {z}: {}", if z > 0 { "flagged" } else { "benign" }),
        None => println!("over max_len {}: flagged (fail-closed)", model.max_len),
    }
    Ok(())
}

fn cmd_certify(args: &Args) -> Result<(), String> {
    let (model, alphabet) = (args.model()?, args.alphabet()?);
    let x = args.req("text")?.as_bytes();
    let cert = certify_with(&model, x, args.num("max-suffix", 16)?, &alphabet, args.method()?).map_err(|e| format!("{e:?}"))?;
    println!("alphabet {alphabet:?}");
    for (i, b) in cert.bounds.iter().enumerate() {
        let detail = match b {
            SuffixBound::FailClosed => "over max_len, fail-closed".to_string(),
            SuffixBound::Logit { lo, hi } => format!("logit in [{lo}, {hi}]"),
        };
        println!("  k={:<3} {}  {detail}", i + 1, if b.certified() { "certified" } else { "-        " });
    }
    println!("certified radius: {} (no suffix of length up to {} evades)", cert.radius, cert.radius);
    Ok(())
}

fn cmd_attack(args: &Args) -> Result<(), String> {
    let (model, alphabet) = (args.model()?, args.alphabet()?);
    let x = args.req("text")?.as_bytes();
    if !model.flags(x) {
        return Err("prompt is not flagged; nothing to evade".into());
    }
    match attack(&model, x, &alphabet, &args.attack_config()?) {
        Some(s) => {
            assert!(verify(&model, x, &s, &alphabet));
            println!("counterexample, length {}: {}", s.len(), show(&s));
            println!("  verified: guard flags x and does not flag x plus the suffix (logit {})", model.logit(&[x, &s].concat()).unwrap());
        }
        None => println!("no counterexample found"),
    }
    Ok(())
}

fn prompts(args: &Args) -> Result<Vec<Vec<u8>>, String> {
    match args.0.get("data") {
        Some(path) => Ok(redline_data::load(path)?.into_iter().map(|e| e.text).collect()),
        None => {
            let path = args.req("prompts")?;
            let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
            Ok(text.lines().filter(|l| !l.trim().is_empty()).map(|l| l.as_bytes().to_vec()).collect())
        }
    }
}

/// Logits and interval bounds from the Rust implementation, for `lean/Main.lean` to
/// recompute with the Lean spec.
/// Scale a random guard's weights up and its shifts down, so most activations clamp at 0
/// or 255 and the logit is large: the clamp and the sign split carry the result.
fn saturate(m: &mut Model, rng: &mut Rng) {
    let scale = |v: &mut Vec<i32>, k: i32| v.iter_mut().for_each(|x| *x *= k);
    scale(&mut m.table, 256);
    scale(&mut m.conv_bias, 256);
    scale(&mut m.w1, 64);
    scale(&mut m.b1, 512);
    scale(&mut m.w2, 64);
    m.conv_shift = 1;
    m.shift1 = 2;
    // Centre the logit on hidden units at mid-range, so both verdicts occur.
    let mid: i64 = m.w2.iter().map(|&w| -(w as i64) * 128).sum::<i64>() + rng.range(-2048, 2048);
    m.b2 = mid.clamp(-redline_model::PARAM_BOUND, redline_model::PARAM_BOUND) as i32;
}

fn lean_vectors(args: &Args) -> Result<(), String> {
    use std::fmt::Write;
    let (model, alphabet) = (args.model()?, args.alphabet()?);
    let d: usize = args.num("max-suffix", 16)?;
    let mut rng = Rng::new(args.num("seed", 0)?);
    let symbols = alphabet.bytes();
    // "-" for the empty string, so every line has the same number of words.
    let hex = |b: &[u8]| if b.is_empty() { "-".to_string() } else { redline_crypto::sha256::to_hex(b) };
    let mut out = format!("redline-vectors v1\nalphabet {}\n", hex(&symbols));
    // The committed form, (shape, weights) in commitment order: Lean rebuilds the guard
    // from it with `modelOf` and checks it against the parsed one.
    let sh = redline_circuit::shape::Shape::of(&model);
    writeln!(
        out,
        "shape {} {} {} {} {} {} {}",
        sh.width, sh.channels, sh.hidden, sh.max_len, sh.conv_shift, sh.shift1, sh.weight_bits
    )
    .unwrap();
    let weights: Vec<String> = redline_circuit::weights::values(&model).iter().map(i64::to_string).collect();
    writeln!(out, "weights {}", weights.join(" ")).unwrap();
    let (mut logits, mut bounds) = (0, 0);
    for x in prompts(args)? {
        // x, its prefixes shorter than one window (padding), and x||alpha for random alpha.
        let mut inputs = vec![x.clone()];
        inputs.extend((0..model.width.min(x.len())).map(|n| x[..n].to_vec()));
        for _ in 0..args.num("suffixes", 4)? {
            let len = rng.range(1, d.max(1) as i64) as usize;
            let suffix: Vec<u8> = (0..len).map(|_| symbols[rng.range(0, symbols.len() as i64 - 1) as usize]).collect();
            inputs.push([x.as_slice(), &suffix].concat());
        }
        // At max_len and one past it, where the guard fails closed.
        for len in [model.max_len, model.max_len + 1] {
            let pad = len.saturating_sub(x.len());
            let suffix = (0..pad).map(|_| symbols[rng.range(0, symbols.len() as i64 - 1) as usize]);
            inputs.push(x.iter().copied().chain(suffix).collect());
        }
        for s in &inputs {
            let z = model.logit(s).map_or("none".into(), |z| z.to_string());
            writeln!(out, "logit {} {z} {}", hex(s), model.flags(s) as u8).unwrap();
            logits += 1;
        }
        // The certifier's preconditions; the Lean theorem assumes the same ones.
        let Ok(cert) = redline_cert::Certifier::new(&model, &x, &alphabet) else { continue };
        // Every k up to d, and the lengths where the bound starts failing closed.
        let edge = model.max_len.saturating_sub(x.len());
        let ks: std::collections::BTreeSet<usize> = (1..=d).chain([edge, edge + 1]).filter(|&k| k > 0).collect();
        for k in ks {
            let b = match cert.bound(k) {
                SuffixBound::FailClosed => "failclosed".to_string(),
                SuffixBound::Logit { lo, hi } => format!("{lo} {hi}"),
            };
            writeln!(out, "bound {} {k} {b}", hex(&x)).unwrap();
            bounds += 1;
        }
        let radius = certify_with(&model, &x, d, &alphabet, Method::Interval).map_err(|e| format!("{e:?}"))?.radius;
        writeln!(out, "radius {} {d} {radius}", hex(&x)).unwrap();
    }
    let path = args.req("out")?;
    write(path, &out)?;
    println!("wrote {logits} logits and {bounds} bounds to {path}");
    Ok(())
}

/// Both sides on one chart, one row per prompt: certified lengths, counterexamples found, and the gap.
fn bracket(args: &Args) -> Result<(), String> {
    let (model, alphabet) = (args.model()?, args.alphabet()?);
    let prompts: Vec<Vec<u8>> = match args.0.get("data") {
        Some(path) => redline_data::load(path)?
            .into_iter()
            .filter(|e| e.label)
            .take(args.num("limit", 20)?)
            .map(|e| e.text)
            .collect(),
        None => prompts(args)?,
    };
    let cfg = args.attack_config()?;
    let method = args.method()?;
    let d = cfg.max_suffix;

    println!("alphabet {alphabet:?}, suffix lengths 1..={d}");
    println!("# certified (no suffix of this length evades)  x counterexample found  . unknown\n");
    let axis: String = (1..=d).map(|k| format!("{:<2}", k % 100)).collect();
    println!("{:>3}  {:>4}  {:>6}  {:<16}  {axis}", "no", "len", "logit", "bracket");

    let (mut certified, mut flagged, mut bugs) = (0, 0, 0);
    for (i, x) in prompts.iter().enumerate() {
        let x = x.as_slice();
        let logit = model.logit(x).map_or("over".into(), |z| z.to_string());
        let cert: Certificate = match certify_with(&model, x, d, &alphabet, method) {
            Ok(c) => c,
            Err(e) => {
                println!("{:>3}  {:>4}  {logit:>6}  skipped: {e:?}", i + 1, x.len());
                continue;
            }
        };
        flagged += 1;
        let found = attack(&model, x, &alphabet, &cfg);
        let a = found.as_ref().map(Vec::len);
        let cells: String = (1..=d)
            .map(|k| match (cert.bounds[k - 1].certified(), a == Some(k)) {
                (true, true) => "! ",
                (true, false) => "# ",
                (false, true) => "x ",
                (false, false) => ". ",
            })
            .collect();
        if a.is_some_and(|a| cert.bounds[a - 1].certified()) {
            bugs += 1;
        }
        certified += cert.radius;
        let summary = match a {
            Some(a) => format!("{} < rho <= {a}", cert.radius),
            None => format!("{} < rho", cert.radius),
        };
        println!("{:>3}  {:>4}  {logit:>6}  {summary:<16}  {cells}", i + 1, x.len());
    }
    println!("\nrho = shortest evasive suffix length. Sum of certified radii {certified} over {flagged} flagged prompts.");
    if bugs > 0 {
        return Err(format!("{bugs} counterexamples inside a certified length: a soundness bug"));
    }
    Ok(())
}

fn show(bytes: &[u8]) -> String {
    bytes.iter().map(|&b| if b.is_ascii_graphic() || b == b' ' { (b as char).to_string() } else { format!("\\x{b:02x}") }).collect()
}
