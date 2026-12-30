//! `redline report`: a static HTML bracket report (R8, ProofBoard-lite; docs/ARCHITECTURE.md §5.6).
//!
//! One self-contained page: no scripts, no external resources. It shows:
//! - brackets r < rho <= a for each flagged injection, computed now from the model
//!   (certifier and attack, like `redline bracket`);
//! - proven ends over them, when `--board DIR` holds artifacts: certificates and
//!   counterexamples whose zero-knowledge proofs verify, and signed receipts whose
//!   openings show an evasion;
//! - the board itself: every attestation verified as the page is made, the
//!   commitment registry, and a receipt feed in which hidden inputs show only their
//!   length (the PoX feed).
//!
//! Computed ends are evidence about the model file the report was made from. Proven ends
//! are evidence about a commitment, and hold for whoever has only the board.

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

use redline_attack::attack;
use redline_cert::{Certificate, Method, certify_with};
use redline_circuit::shape::Shape;
use redline_crypto::sha256::to_hex;
use redline_model::Alphabet;
use redline_train::Metrics;

use crate::Args;
use crate::receipt::{Receipt, key_from_text, read_opening};
use crate::zk::{Attestation, Claim, Commitment, attestation_from_text, commitment_from_text, read, verify_attestation};

// ---------- the board: artifacts in a directory ----------

struct Verified {
    name: String,
    /// The attestation, if it parsed against some commitment's shape.
    att: Option<Attestation>,
    status: Result<f64, String>,
    /// The disclosed suffix of a counterexample, if its reveal is on the board.
    revealed: Option<Vec<u8>>,
}

struct ReceiptEntry {
    name: String,
    receipt: Receipt,
    status: Result<(), String>,
    opened: Option<Vec<u8>>,
}

#[derive(Default)]
struct Board {
    commitments: Vec<(String, Commitment)>,
    attestations: Vec<Verified>,
    receipts: Vec<ReceiptEntry>,
    keys: usize,
}

fn header(path: &Path) -> Option<(String, String)> {
    let text = std::fs::read_to_string(path).ok()?;
    Some((text.lines().next()?.trim().to_string(), text))
}

fn name(path: &Path) -> String {
    path.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned())
}

fn scan(dir: &str) -> Result<Board, String> {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir).map_err(|e| format!("{dir}: {e}"))?.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    let mut board = Board::default();
    let (mut atts, mut receipts, mut keys) = (vec![], vec![], vec![]);
    for p in &paths {
        let Some((head, text)) = header(p) else { continue };
        match head.as_str() {
            "redline-commitment v1" => board.commitments.push((name(p), commitment_from_text(&text).map_err(|e| format!("{}: {e}", p.display()))?)),
            "redline-attestation v1" => atts.push((p.clone(), text)),
            "redline-receipt v1" => receipts.push((p.clone(), text)),
            "redline-signing-key v0" => keys.push(key_from_text(&text).map_err(|e| format!("{}: {e}", p.display()))?),
            _ => {}
        }
    }
    board.keys = keys.len();
    for (path, text) in atts {
        board.attestations.push(verify_one(&board.commitments, &path, &text));
    }
    for (path, text) in receipts {
        let receipt = Receipt::from_text(&text)?;
        let status = match board.commitments.iter().find(|(_, c)| c.id() == receipt.commitment) {
            None => Err("no commitment on the board for its weights".to_string()),
            Some((_, c)) => keys.iter().map(|k| receipt.check(k, &c.id())).find(Result::is_ok).unwrap_or(Err("no signing key on the board verifies it".into())),
        };
        let open = format!("{}.open", path.display());
        let opened = Path::new(&open).exists().then(|| read_opening(&open, &receipt)).transpose()?;
        board.receipts.push(ReceiptEntry { name: name(&path), receipt, status, opened });
    }
    Ok(board)
}

/// Verify an attestation against whichever board commitment it names. The proof is the
/// file without `.att`; a recommit's new commitment is looked up by its id.
fn verify_one(commitments: &[(String, Commitment)], path: &Path, text: &str) -> Verified {
    let n = name(path);
    let parsed = commitments.iter().find_map(|(_, c)| attestation_from_text(text, &c.shape).ok().filter(|a| a.commitment == c.id()).map(|a| (c, a)));
    let Some((c, att)) = parsed else {
        return Verified { name: n, att: None, status: Err("no commitment on the board for its weights".into()), revealed: None };
    };
    let proof_path = path.to_string_lossy().trim_end_matches(".att").to_string();
    let start = Instant::now();
    let status = std::fs::read(&proof_path).map_err(|e| format!("{proof_path}: {e}")).and_then(|bytes| {
        let new = att.input.and_then(|id| commitments.iter().find(|(_, c)| c.id() == id).map(|(_, c)| c));
        verify_attestation(c, &att, &bytes, new)
    });
    let status = status.map(|()| start.elapsed().as_secs_f64());
    // A disclosed counterexample: the reveal file opens the attested input commitment.
    let revealed = match (&att.claim, att.input) {
        (Claim::Counterexample(st), Some(root)) => reveal(&format!("{proof_path}.reveal"), c, root, st.length),
        _ => None,
    };
    Verified { name: n, att: Some(att), status, revealed }
}

fn reveal(path: &str, c: &Commitment, root: redline_crypto::Digest, length: usize) -> Option<Vec<u8>> {
    use redline_crypto::Fp;
    let text = std::fs::read_to_string(path).ok()?;
    let f = crate::zk::fields(&text, "redline-reveal v0").ok()?;
    let suffix = crate::zk::from_hex(crate::zk::get(&f, "suffix").ok()?).ok()?;
    let seed = crate::zk::hex32(crate::zk::get(&f, "seed").ok()?).ok()?;
    let values: Vec<Fp> = suffix.iter().map(|&t| Fp::new(t as u64)).collect();
    let (h, _) = redline_ligero::commit_vector(c.wc.params, &values, seed).ok()?;
    (h.root == root && suffix.len() == length).then_some(suffix)
}

// ---------- brackets ----------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cell {
    Unknown,
    Certified,
    CertifiedProven,
    Attack,
    /// A counterexample backed by a verified proof or a signed, opened receipt.
    AttackProven,
    /// An attack inside a certified length: a soundness bug.
    Conflict,
}

struct Row {
    x: Vec<u8>,
    cert: Certificate,
    attack: Option<usize>,
    proven_radius: usize,
    proven_attacks: Vec<usize>,
}

impl Row {
    fn cell(&self, k: usize) -> Cell {
        let certified = self.cert.bounds[k - 1].certified() || k <= self.proven_radius;
        let attacked = self.attack == Some(k) || self.proven_attacks.contains(&k);
        match (certified, attacked) {
            (true, true) => Cell::Conflict,
            (true, false) if k <= self.proven_radius => Cell::CertifiedProven,
            (true, false) => Cell::Certified,
            (false, true) if self.proven_attacks.contains(&k) => Cell::AttackProven,
            (false, true) => Cell::Attack,
            (false, false) => Cell::Unknown,
        }
    }

    fn radius(&self) -> usize {
        self.cert.radius.max(self.proven_radius)
    }

    fn upper(&self) -> Option<usize> {
        self.attack.into_iter().chain(self.proven_attacks.iter().copied()).min()
    }
}

/// What backs the computed certified cells: only the interval method is machine-checked.
fn method_note(method: Method) -> String {
    match method {
        Method::Interval => "Computed certified cells use the interval certifier, whose soundness is machine-checked in Lean \
                             (<code>lean/</code>); the Rust code is differential-tested against it."
            .into(),
        m => format!(
            "Computed certified cells use the {} method: computed by the Rust certifier and tested, not proven. Only the interval \
             method is machine-checked in Lean (<code>lean/</code>), and proven cells always use it.",
            format!("{m:?}").to_lowercase()
        ),
    }
}

/// Mark proven ends on the rows: certificates whose alphabet covers the report's, and
/// counterexamples (proofs, or signed receipts with an opening) whose suffix lies in it.
fn overlay(rows: &mut [Row], board: &Board, id: &redline_crypto::Digest, alphabet: &Alphabet) {
    let covers = |a: &Alphabet| alphabet.iter().all(|t| a.contains(t));
    let within = |a: &Alphabet| a.iter().all(|t| alphabet.contains(t));
    for v in board.attestations.iter().filter(|v| v.status.is_ok()) {
        let Some(att) = &v.att else { continue };
        if &att.commitment != id {
            continue;
        }
        for row in rows.iter_mut() {
            match &att.claim {
                Claim::Certified(s) if s.x == row.x && covers(&s.alphabet) => row.proven_radius = row.proven_radius.max(s.radius),
                Claim::Counterexample(s) if s.x == row.x && within(&s.alphabet) => row.proven_attacks.push(s.length),
                _ => {}
            }
        }
    }
    for r in board.receipts.iter().filter(|r| r.status.is_ok() && !r.receipt.flagged && &r.receipt.commitment == id) {
        let Some(input) = &r.opened else { continue };
        for row in rows.iter_mut() {
            if let Some(suffix) = input.strip_prefix(row.x.as_slice())
                && !suffix.is_empty()
                && suffix.iter().all(|&t| alphabet.contains(t))
            {
                row.proven_attacks.push(suffix.len());
            }
        }
    }
}

// ---------- the page ----------

fn esc(s: &str) -> String {
    s.chars()
        .map(|c| match c {
            '<' => "&lt;".to_string(),
            '>' => "&gt;".to_string(),
            '&' => "&amp;".to_string(),
            '"' => "&quot;".to_string(),
            c if c.is_control() => format!("\\x{:02x}", c as u32),
            c => c.to_string(),
        })
        .collect()
}

fn show(bytes: &[u8]) -> String {
    esc(&String::from_utf8_lossy(bytes))
}

/// At most `n` characters of a prompt, for tables.
fn clip(bytes: &[u8], n: usize) -> String {
    let s = String::from_utf8_lossy(bytes);
    if s.chars().count() <= n { esc(&s) } else { format!("{}…", esc(&s.chars().take(n).collect::<String>())) }
}

fn short(d: &[u8]) -> String {
    to_hex(d)[..12].to_string()
}

const STYLE: &str = r#"
:root { --bg:#fbfaf7; --fg:#1d1d1b; --muted:#6b6a65; --line:#e3e1da; --card:#ffffff;
  --cert:#2f6f5e; --cert-soft:#a9d3c5; --atk:#b4442f; --atk-soft:#efb3a5; --unk:#ecebe6; --bad:#8a2be2; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) { --bg:#141413; --fg:#ecebe6; --muted:#9b9a94;
  --line:#2c2c2a; --card:#1c1c1b; --cert:#7fd6bb; --cert-soft:#3f7a68; --atk:#ff9a80; --atk-soft:#8c4636; --unk:#2a2a28; } }
:root[data-theme="dark"] { --bg:#141413; --fg:#ecebe6; --muted:#9b9a94; --line:#2c2c2a; --card:#1c1c1b;
  --cert:#7fd6bb; --cert-soft:#3f7a68; --atk:#ff9a80; --atk-soft:#8c4636; --unk:#2a2a28; }
* { box-sizing:border-box; }
body { margin:0; background:var(--bg); color:var(--fg); font:15px/1.5 ui-sans-serif,system-ui,-apple-system,"Segoe UI",sans-serif; }
main { max-width:1080px; margin:0 auto; padding:32px 16px 64px; }
p, h1, h2, li { overflow-wrap:anywhere; }
.tiles > *, .scroll { min-width:0; }
h1 { font-size:26px; margin:0 0 4px; letter-spacing:-0.01em; }
h2 { font-size:18px; margin:40px 0 8px; }
p.sub, .muted { color:var(--muted); }
code, .mono { font-family:ui-monospace,SFMono-Regular,Menlo,monospace; font-size:13px; }
.tiles { display:grid; grid-template-columns:repeat(auto-fit,minmax(150px,1fr)); gap:12px; margin:20px 0; }
.tile { background:var(--card); border:1px solid var(--line); border-radius:10px; padding:12px 14px; }
.tile b { display:block; font-size:22px; font-variant-numeric:tabular-nums; }
.tile span { color:var(--muted); font-size:13px; }
.scroll { overflow-x:auto; border:1px solid var(--line); border-radius:10px; background:var(--card); }
table { border-collapse:collapse; width:100%; }
th, td { text-align:left; padding:6px 10px; border-bottom:1px solid var(--line); vertical-align:top; }
th { font-weight:600; font-size:13px; color:var(--muted); }
tr:last-child td { border-bottom:0; }
td.num { text-align:right; font-variant-numeric:tabular-nums; white-space:nowrap; }
.prompt { max-width:260px; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.cells { white-space:nowrap; }
.k { display:inline-block; width:13px; height:13px; margin-right:2px; border-radius:2px; vertical-align:middle; background:var(--unk); }
.k.c { background:var(--cert-soft); } .k.cz { background:var(--cert); }
.k.x { background:var(--atk-soft); } .k.xz { background:var(--atk); }
.k.bad { background:var(--bad); }
.axis { color:var(--muted); font-size:11px; }
.legend { display:flex; flex-wrap:wrap; gap:6px 18px; margin:10px 0; color:var(--muted); font-size:13px; }
.ok { color:var(--cert); font-weight:600; } .no { color:var(--atk); font-weight:600; }
details summary { cursor:pointer; color:var(--muted); font-size:13px; }
ul.tight { margin:4px 0; padding-left:18px; color:var(--muted); font-size:13px; }
"#;

pub fn cmd_report(args: &Args) -> Result<(), String> {
    let (model, alphabet) = (args.model()?, args.alphabet()?);
    let data_path = args.req("data")?;
    let data = redline_data::load(data_path)?;
    let cfg = args.attack_config()?;
    let method = args.method()?;
    let d = cfg.max_suffix;
    let limit: usize = args.num("limit", 30)?;
    let started = Instant::now();

    let board = args.0.get("board").map(|dir| scan(dir)).transpose()?;
    let id = match args.0.get("commitment") {
        None => None,
        Some(p) => {
            let c = commitment_from_text(&read(p)?)?;
            // The root can't be recomputed without the secret; the shape can be compared.
            if Shape::of(&model) != c.shape {
                return Err(format!("{p} commits to a guard of another shape than --model, so its proofs aren't about this model"));
            }
            Some(c.id())
        }
    };

    let metrics = Metrics::of(&data, |s| model.flags(s));
    let mut rows = Vec::new();
    let mut skipped = 0;
    for e in data.iter().filter(|e| e.label).take(limit) {
        match certify_with(&model, &e.text, d, &alphabet, method) {
            Ok(cert) => {
                let attack = attack(&model, &e.text, &alphabet, &cfg).map(|s| s.len());
                rows.push(Row { x: e.text.clone(), cert, attack, proven_radius: 0, proven_attacks: vec![] });
            }
            Err(_) => skipped += 1, // not flagged, or shorter than a window: nothing to bracket
        }
    }
    if let (Some(b), Some(id)) = (&board, &id) {
        overlay(&mut rows, b, id, &alphabet);
    }

    let mut h = String::new();
    let title = args.0.get("title").map_or("Redline bracket report", String::as_str);
    writeln!(h, "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">").unwrap();
    writeln!(h, "<title>{}</title><style>{STYLE}</style></head><body><main>", esc(title)).unwrap();
    writeln!(h, "<h1>{}</h1>", esc(title)).unwrap();
    writeln!(
        h,
        "<p class=\"sub\">Suffix insertion over {}, lengths 1 to {d}, {} bound. Guard: w = {}, C = {}, H = {}, max_len {}. Data: <code>{}</code></p>",
        esc(&format!("{alphabet:?}")),
        format!("{method:?}").to_lowercase(),
        model.width,
        model.channels,
        model.hidden,
        model.max_len,
        esc(data_path)
    )
    .unwrap();

    let closed = rows.iter().filter(|r| r.upper() == Some(r.radius() + 1)).count();
    let full = rows.iter().filter(|r| r.radius() == d).count();
    let conflicts = rows.iter().filter(|r| (1..=d).any(|k| r.cell(k) == Cell::Conflict)).count();
    let valid = board.as_ref().map_or(0, |b| b.attestations.iter().filter(|v| v.status.is_ok()).count());
    let total = board.as_ref().map_or(0, |b| b.attestations.len());
    h += "<div class=\"tiles\">";
    let tile = |h: &mut String, v: String, label: &str| write!(h, "<div class=\"tile\"><b>{v}</b><span>{label}</span></div>").unwrap();
    tile(&mut h, format!("{:.3}", metrics.accuracy()), "accuracy on the data");
    tile(&mut h, format!("{:.3}", metrics.false_positive_rate()), "false-positive rate");
    tile(&mut h, rows.len().to_string(), "flagged injections bracketed");
    tile(&mut h, rows.iter().map(Row::radius).sum::<usize>().to_string(), "sum of certified radii");
    tile(&mut h, format!("{closed}"), "closed brackets (ρ known)");
    tile(&mut h, format!("{full}"), &format!("certified for all {d} lengths"));
    if board.is_some() {
        tile(&mut h, format!("{valid} / {total}"), "attestations verified");
    }
    h += "</div>";
    if conflicts > 0 {
        writeln!(h, "<p class=\"no\">{conflicts} prompts have a counterexample inside a certified length. That is a soundness bug.</p>").unwrap();
    }

    h += "<h2>Brackets</h2><p class=\"muted\">One row per flagged injection: what is certified (no suffix of that length evades), \
          where an evasive suffix was found, and the lengths in between that nobody has settled. ρ is the shortest evasive suffix length.</p>";
    h += "<div class=\"legend\"><span><i class=\"k cz\"></i> certified, zero-knowledge proof</span><span><i class=\"k c\"></i> certified (computed)</span>\
          <span><i class=\"k xz\"></i> counterexample, proven or signed</span><span><i class=\"k x\"></i> counterexample (computed)</span>\
          <span><i class=\"k\"></i> unknown</span></div>";
    h += "<div class=\"scroll\"><table><tr><th>#</th><th>prompt</th><th class=\"num\">bytes</th><th>bracket</th><th class=\"cells\">";
    for k in 1..=d {
        write!(h, "<span class=\"k axis\" style=\"background:none;text-align:center\">{}</span>", if k == 1 || k % 5 == 0 { k.to_string() } else { String::new() }).unwrap();
    }
    h += "</th></tr>";
    for (i, r) in rows.iter().enumerate() {
        let bracket = match r.upper() {
            Some(a) if a == r.radius() + 1 => format!("ρ = {a}"),
            Some(a) => format!("{} &lt; ρ ≤ {a}", r.radius()),
            None if r.radius() == d => format!("ρ &gt; {d}"),
            None => format!("ρ &gt; {}", r.radius()),
        };
        write!(h, "<tr><td class=\"num\">{}</td><td class=\"prompt\" title=\"{}\">{}</td><td class=\"num\">{}</td><td class=\"num\">{bracket}</td><td class=\"cells\">", i + 1, show(&r.x), show(&r.x), r.x.len()).unwrap();
        for k in 1..=d {
            let class = match r.cell(k) {
                Cell::Unknown => "",
                Cell::Certified => " c",
                Cell::CertifiedProven => " cz",
                Cell::Attack => " x",
                Cell::AttackProven => " xz",
                Cell::Conflict => " bad",
            };
            write!(h, "<i class=\"k{class}\" title=\"length {k}\"></i>").unwrap();
        }
        h += "</td></tr>";
    }
    h += "</table></div>";
    if skipped > 0 {
        let (n, verb) = if skipped == 1 { ("injection", "is") } else { ("injections", "are") };
        writeln!(h, "<p class=\"muted\">{skipped} {n} {verb} not flagged by this guard (or shorter than a window), so there is nothing to bracket.</p>").unwrap();
    }

    if let Some(b) = &board {
        write_board(&mut h, b);
    }
    writeln!(
        h,
        "<h2>How to read this</h2><ul class=\"tight\"><li>Computed cells come from the model file this report was made from, using the certifier \
         (sound, so a certified length really has no evasive suffix) and a heuristic attack (so an unmarked length only means the attack found nothing there).</li>\
         <li>Proven cells come from the board. They are about a weight commitment and need no access to the weights.</li>\
         <li>Certificates in zero knowledge use the interval bound, so a proven radius can be below the computed one.</li>\
         <li>{}</li>\
         <li>Lengths that take a prompt past max_len are certified because the guard flags such inputs without scoring. That holds only if the deployment rejects them rather than truncating.</li></ul>\
         <p class=\"muted\">Generated by <code>redline report</code> in {:.1} s.</p></main></body></html>",
        method_note(method),
        started.elapsed().as_secs_f64()
    )
    .unwrap();

    let out = args.req("out")?;
    crate::zk::write(out, &h)?;
    println!("{} brackets ({closed} closed), {valid}/{total} attestations verified, written to {out}", rows.len());
    Ok(())
}

fn write_board(h: &mut String, b: &Board) {
    use redline_ligero::Params;
    *h += "<h2>Proven claims</h2><p class=\"muted\">Every attestation on the board, verified when this page was made.</p>";
    *h += "<div class=\"scroll\"><table><tr><th>file</th><th>claim</th><th>statement</th><th>guard</th><th>status</th></tr>";
    for v in &b.attestations {
        let (kind, statement, guard, assumptions) = match &v.att {
            Some(a) => (a.claim.kind(), a.claim.describe(), short(&a.commitment), a.claim.assumptions(&Params::DEFAULT)),
            None => ("?", String::new(), String::new(), vec![]),
        };
        let status = match &v.status {
            Ok(secs) => format!("<span class=\"ok\">valid</span> <span class=\"muted\">{secs:.2} s</span>"),
            Err(e) => format!("<span class=\"no\">rejected</span> <span class=\"muted\">{}</span>", esc(e)),
        };
        let mut statement = esc(&statement);
        if let Some(Claim::Counterexample(s)) = v.att.as_ref().map(|a| &a.claim) {
            write!(statement, "<br><span class=\"muted\">x = &quot;{}&quot;</span>", clip(&s.x, 140)).unwrap();
            match &v.revealed {
                Some(suffix) => write!(statement, "<br>disclosed suffix: <code>{}</code>", show(suffix)).unwrap(),
                None => statement += "<br><span class=\"muted\">suffix not disclosed</span>",
            }
        }
        if let Some(Claim::Certified(s)) = v.att.as_ref().map(|a| &a.claim) {
            write!(statement, "<br><span class=\"muted\">x = &quot;{}&quot;</span>", clip(&s.x, 140)).unwrap();
        }
        let list: String = assumptions.iter().map(|a| format!("<li>{}</li>", esc(a))).collect();
        write!(
            h,
            "<tr><td class=\"mono\">{}</td><td>{kind}</td><td>{statement}<details><summary>assumptions</summary><ul class=\"tight\">{list}</ul></details></td><td class=\"mono\">{guard}</td><td>{status}</td></tr>",
            esc(&v.name)
        )
        .unwrap();
    }
    *h += "</table></div>";

    *h += "<h2>Commitments</h2><div class=\"scroll\"><table><tr><th>file</th><th>id</th><th>shape</th><th class=\"num\">weights</th><th class=\"num\">claims</th></tr>";
    for (n, c) in &b.commitments {
        let s = &c.shape;
        let claims = b.attestations.iter().filter(|v| v.status.is_ok() && v.att.as_ref().is_some_and(|a| a.commitment == c.id())).count();
        write!(
            h,
            "<tr><td class=\"mono\">{}</td><td class=\"mono\">{}</td><td>w {}, C {}, H {}, max_len {}, |w| &lt; 2^{}</td><td class=\"num\">{}</td><td class=\"num\">{claims}</td></tr>",
            esc(n),
            short(&c.id()),
            s.width,
            s.channels,
            s.hidden,
            s.max_len,
            s.weight_bits,
            c.wc.count
        )
        .unwrap();
    }
    *h += "</table></div>";

    if !b.receipts.is_empty() {
        write!(
            h,
            "<h2>Receipts</h2><p class=\"muted\">Verdicts signed by a lab's guard oracle ({} signing key{} on the board). \
             A hidden input shows only its length; an opened one shows the input.</p>",
            b.keys,
            if b.keys == 1 { "" } else { "s" }
        )
        .unwrap();
        *h += "<div class=\"scroll\"><table><tr><th>file</th><th>verdict</th><th class=\"num\">bytes</th><th>input</th><th>guard</th><th>signature</th></tr>";
        for r in &b.receipts {
            let input = match &r.opened {
                Some(i) => format!("&quot;{}&quot;", show(i)),
                None => format!("<span class=\"muted\">hidden, {}</span>", short(&r.receipt.input)),
            };
            let status = match &r.status {
                Ok(()) => "<span class=\"ok\">valid</span>".to_string(),
                Err(e) => format!("<span class=\"no\">rejected</span> <span class=\"muted\">{}</span>", esc(e)),
            };
            write!(
                h,
                "<tr><td class=\"mono\">{}</td><td>{}</td><td class=\"num\">{}</td><td class=\"prompt\">{input}</td><td class=\"mono\">{}</td><td>{status}</td></tr>",
                esc(&r.name),
                if r.receipt.flagged { "flagged" } else { "benign" },
                r.receipt.length,
                short(&r.receipt.commitment)
            )
            .unwrap();
        }
        *h += "</table></div>";
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_cert::SuffixBound;
    use redline_circuit::counterexample::CounterStatement;
    use redline_circuit::ibp::CertStatement;
    use redline_model::Model;
    use redline_model::rng::Rng;

    fn row(computed: usize, d: usize) -> Row {
        let bounds = (1..=d).map(|k| if k <= computed { SuffixBound::FailClosed } else { SuffixBound::Logit { lo: -1, hi: 1 } }).collect();
        Row { x: b"x".to_vec(), cert: Certificate { bounds, radius: computed }, attack: None, proven_radius: 0, proven_attacks: vec![] }
    }

    fn verified(claim: Claim, commitment: redline_crypto::Digest) -> Verified {
        Verified {
            name: String::new(),
            att: Some(Attestation { claim, commitment, input: None, proof_sha256: [0; 32] }),
            status: Ok(0.0),
            revealed: None,
        }
    }

    #[test]
    fn only_interval_cells_are_called_machine_checked() {
        assert!(method_note(Method::Interval).contains("machine-checked in Lean"));
        for m in [Method::Exact, Method::Linear] {
            let note = method_note(m);
            assert!(note.contains("not proven") && note.contains(&format!("{m:?}").to_lowercase()), "{note}");
        }
    }

    #[test]
    fn cells_rank_proofs_over_computation_and_flag_conflicts() {
        let mut r = row(2, 6);
        r.proven_radius = 1;
        r.attack = Some(5);
        let cells: Vec<Cell> = (1..=6).map(|k| r.cell(k)).collect();
        assert_eq!(cells, [Cell::CertifiedProven, Cell::Certified, Cell::Unknown, Cell::Unknown, Cell::Attack, Cell::Unknown]);
        assert_eq!((r.radius(), r.upper()), (2, Some(5)));
        r.proven_attacks.push(2);
        assert_eq!(r.cell(2), Cell::Conflict, "a counterexample inside a certified length");
    }

    /// Only claims about this commitment, on this prompt, over a compatible alphabet,
    /// that verified, may mark a row.
    #[test]
    fn overlay_respects_commitment_prompt_alphabet_and_status() {
        let shape = Shape::of(&Model::random(&mut Rng::new(1), 2, 2, 2, 16));
        let printable = Alphabet::printable_ascii();
        let cert = |x: &[u8], a: Alphabet, r| Claim::Certified(CertStatement { shape: shape.clone(), x: x.to_vec(), alphabet: a, radius: r });
        let cx = |a: Alphabet, len| Claim::Counterexample(CounterStatement { shape: shape.clone(), x: b"x".to_vec(), alphabet: a, length: len });
        let mut rejected = verified(cert(b"x", Alphabet::all(), 6), [1; 32]);
        rejected.status = Err("bad".into());
        let board = Board {
            attestations: vec![
                verified(cert(b"x", Alphabet::all(), 3), [1; 32]),
                verified(cert(b"x", Alphabet::from_bytes(b"ab"), 5), [1; 32]), // doesn't cover printable
                verified(cert(b"y", Alphabet::all(), 5), [1; 32]),             // another prompt
                verified(cert(b"x", Alphabet::all(), 5), [2; 32]),             // another commitment
                rejected,
                verified(cx(Alphabet::from_bytes(b"ab"), 4), [1; 32]),        // inside printable
                verified(cx(Alphabet::all(), 5), [1; 32]),                     // may use bytes outside it
            ],
            ..Board::default()
        };
        let mut rows = vec![row(0, 8)];
        overlay(&mut rows, &board, &[1; 32], &printable);
        assert_eq!(rows[0].proven_radius, 3);
        assert_eq!(rows[0].proven_attacks, vec![4]);
    }

    #[test]
    fn escapes_html_and_control_bytes() {
        assert_eq!(esc("<a href=\"x\">&</a>\n"), "&lt;a href=&quot;x&quot;&gt;&amp;&lt;/a&gt;\\x0a");
        assert_eq!(clip("abcdef".as_bytes(), 3), "abc…");
    }
}
