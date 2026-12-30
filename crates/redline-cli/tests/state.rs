//! One-time keys and proof counts under concurrent use (docs/review-findings-1.md, Z9).

mod common;

use common::Lab;

fn leaf(lab: &Lab, receipt: &str) -> String {
    // A signature starts with its leaf index: 4 bytes, big-endian.
    lab.read(receipt).lines().find_map(|l| l.strip_prefix("signature ")).unwrap()[..8].to_string()
}

fn field(lab: &Lab, file: &str, key: &str) -> usize {
    lab.read(file).lines().find_map(|l| l.strip_prefix(key)).unwrap().trim().parse().unwrap()
}

#[test]
fn concurrent_receipts_never_share_a_one_time_key() {
    let lab = Lab::new("receipts");
    lab.commit();
    lab.run("keygen --height 4 --out k --secret ks").succeeds();
    let runs: Vec<_> = std::thread::scope(|scope| {
        let lab = &lab;
        let spawned: Vec<_> = (0..6)
            .map(|i| scope.spawn(move || lab.run(&format!("receipt --model guard.txt --commitment c --secret s --key-secret ks --text query{i} --out r{i}"))))
            .collect();
        spawned.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut leaves = vec![];
    for (i, run) in runs.into_iter().enumerate() {
        if run.ok {
            lab.run(&format!("check-receipt --key k --commitment c --receipt r{i}")).succeeds();
            leaves.push(leaf(&lab, &format!("r{i}")));
        } else {
            run.refuses("holds the lock");
        }
    }
    let signed = leaves.len();
    assert!(signed >= 1);
    leaves.sort();
    leaves.dedup();
    assert_eq!(leaves.len(), signed, "a one-time key signed twice");
    assert_eq!(field(&lab, "ks", "next "), signed, "every signature advanced the key");
}

#[test]
fn a_held_lock_stops_signing_and_proving() {
    let lab = Lab::new("held");
    lab.commit();
    lab.run("keygen --height 1 --out k --secret ks").succeeds();
    let receipt = "receipt --model guard.txt --commitment c --secret s --key-secret ks --text hi --out r";
    let prove = "prove --claim verdict --model guard.txt --commitment c --secret s --text hi --out p";
    lab.write("ks.lock", "");
    lab.run(receipt).refuses("holds the lock");
    std::fs::remove_file(lab.dir.join("ks.lock")).unwrap();
    lab.write("s.lock", "");
    lab.run(prove).refuses("holds the lock");
    std::fs::remove_file(lab.dir.join("s.lock")).unwrap();
    lab.run(receipt).succeeds();
    lab.run(prove).succeeds();
    assert_eq!((field(&lab, "ks", "next "), field(&lab, "s", "proofs ")), (1, 1));
    assert!(!lab.dir.join("ks.lock").exists() && !lab.dir.join("s.lock").exists(), "locks are released");
    // A failed command releases its lock too.
    lab.run("prove --claim nonsense --model guard.txt --commitment c --secret s --out p").refuses("unknown --claim");
    assert!(!lab.dir.join("s.lock").exists());
}

#[test]
fn a_secret_without_a_proof_count_is_refused() {
    let lab = Lab::new("count");
    lab.commit();
    let cut: String = lab.read("s").lines().filter(|l| !l.starts_with("proofs")).map(|l| format!("{l}\n")).collect();
    lab.write("s", &cut);
    lab.run("prove --claim verdict --model guard.txt --commitment c --secret s --text hi --out p").refuses("missing proofs");
}

#[cfg(unix)]
#[test]
fn secrets_are_private_to_their_owner() {
    use std::os::unix::fs::PermissionsExt;
    let lab = Lab::new("mode");
    lab.commit();
    lab.run("keygen --height 1 --out k --secret ks").succeeds();
    lab.run("receipt --model guard.txt --commitment c --secret s --key-secret ks --text hi --out r").succeeds();
    for file in ["s", "ks", "r.open"] {
        let mode = std::fs::metadata(lab.dir.join(file)).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "{file} has mode {mode:o}");
    }
}
