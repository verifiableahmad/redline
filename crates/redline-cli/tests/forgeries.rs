//! End to end through the binary: an honest certificate verifies, and a commitment file
//! whose shape or parameters were tampered with is refused (docs/review-findings-1.md, Z1, F3).

mod common;

use common::{Lab, MAX_LEN};
use redline_circuit::shape::Shape;
use redline_crypto::sha256::{sha256, to_hex};
use redline_ligero::Params;

/// The id a commitment to `shape` with the root in `file` has, computed independently.
fn id_of(lab: &Lab, file: &str, shape: &Shape) -> String {
    let text = lab.read(file);
    let root = text.lines().find_map(|l| l.strip_prefix("root ")).unwrap().to_string();
    let mut bytes = b"redline-commitment-v1".to_vec();
    bytes.extend(Params::DEFAULT.to_bytes());
    bytes.extend(shape.to_bytes());
    bytes.extend((shape.num_weights() as u64).to_le_bytes());
    bytes.extend((0..32).map(|i| u8::from_str_radix(&root[2 * i..2 * i + 2], 16).unwrap()));
    to_hex(&sha256(&bytes))
}

fn shape_line(s: &Shape) -> String {
    format!("shape {} {} {} {} {} {} {}", s.width, s.channels, s.hidden, s.max_len, s.conv_shift, s.shift1, s.weight_bits)
}

#[test]
fn an_honest_certificate_verifies_and_a_swapped_shape_does_not() {
    let lab = Lab::new("shape");
    lab.commit();
    let prove = format!("prove --claim certified --model guard.txt --commitment c --secret s --text {} --alphabet bytes:abc --radius {} --out p", lab.text, lab.radius);
    lab.run(&prove).succeeds();
    let valid = lab.run("verify --commitment c --attestation p.att --proof p").succeeds();
    assert!(valid.out.starts_with("VALID"));

    // The same root under a shape whose max_len makes every length fail closed.
    let real = Shape::of(&lab.model);
    let swapped = Shape { max_len: 12, ..real.clone() };
    assert_eq!(id_of(&lab, "c", &real), lab.read("c").lines().find_map(|l| l.strip_prefix("id ")).unwrap(), "the test computes ids as the CLI does");
    lab.edit("c", "swapped", "shape", &shape_line(&swapped));
    lab.run("verify --commitment swapped --attestation p.att --proof p").refuses("id mismatch");
    // With the id recomputed the file is well formed, but it is another commitment.
    lab.edit("swapped", "swapped", "id", &format!("id {}", id_of(&lab, "c", &swapped)));
    lab.run("verify --commitment swapped --attestation p.att --proof p").refuses("another weight commitment");

    // A claim that is vacuous under the swapped shape says nothing about the real one.
    lab.edit("guard.txt", "swapped.txt", "max_len", "max_len 12");
    let vacuous = format!("prove --claim certified --model swapped.txt --commitment swapped --secret s --text {} --radius 1000 --out v", lab.text);
    lab.run(&vacuous).succeeds();
    lab.run("verify --commitment c --attestation v.att --proof v").refuses("another weight commitment");
}

#[test]
fn untrusted_commitment_files_are_refused_without_crashing() {
    let lab = Lab::new("params");
    lab.commit();
    lab.write("p", "");
    lab.write("p.att", "");
    let verify = |lab: &Lab| lab.run("verify --commitment bad --attestation p.att --proof p");
    lab.edit("c", "bad", "params", "params 2 2 1 1 1 1");
    verify(&lab).refuses("below the 128 this verifier accepts");
    // The review's forgery ran with the old t = 189 and no work: 57 bits.
    lab.edit("c", "bad", "params", "params 12 2048 2 189 3 0");
    verify(&lab).refuses("about 57 bits");
    lab.edit("c", "bad", "params", "params 12 2048 2 361 3");
    verify(&lab).refuses("expected 6 values");

    let real = Shape::of(&lab.model);
    for (what, shape) in [
        ("weight_bits", Shape { weight_bits: 52, channels: 32, hidden: 1, ..real.clone() }),
        ("conv_shift", Shape { conv_shift: 64, ..real.clone() }),
        ("channels", Shape { channels: usize::MAX, ..real.clone() }),
        ("width", Shape { width: MAX_LEN, ..real.clone() }),
    ] {
        lab.edit("c", "bad", "shape", &shape_line(&shape));
        verify(&lab).refuses(what);
    }
    // 2^32 + 7 used to be read as 7.
    lab.edit("c", "bad", "shape", &format!("shape 2 2 2 {MAX_LEN} 2 4 4294967303"));
    verify(&lab).refuses("out of range");
    lab.edit("c", "bad", "count", "count 1");
    verify(&lab).refuses("weight count");
    lab.write("bad", &lab.read("c").replace("redline-commitment v1", "redline-commitment v0"));
    verify(&lab).refuses("redline-commitment v1");
}
