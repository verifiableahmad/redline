use redline_circuit::{Assignment, Builder, ConstraintSystem, Lc, Space, check, ibp, shape::Shape, weights};
use redline_crypto::Fp;
use redline_ligero::{Params, Proof, Tamper, TestKind, VectorCommitment, VectorSecret, commit_vector, prove, prove_tampered, verify};
use redline_model::rng::Rng;
use redline_model::{Alphabet, Model};

const SMALL: Params = Params { log_k: 6, ell: 16, log_blowup: 2, t: 20, sigma: 2, pow_bits: 4 };
const MID: Params = Params { log_k: 8, ell: 128, log_blowup: 2, t: 40, sigma: 2, pow_bits: 4 };

/// weights (a, b); witness x; proves a*x + b = y for public y, and that a bit is boolean.
fn toy(prover: bool, a: i64, b: i64, x: i64, y: i64) -> (ConstraintSystem, Option<Assignment>) {
    let mut bld = Builder::new(prover);
    let wa = bld.weight(prover.then_some(a));
    let wb = bld.weight(prover.then_some(b));
    let wx = bld.witness(prover.then_some(x));
    let ax = bld.mul(wa, wx);
    bld.assert_zero(Lc::var(ax).plus(&Lc::var(wb)).plus_const(-y));
    bld.bits(&Lc::var(wx), 8);
    bld.finish()
}

fn commit(params: Params, a: &Assignment) -> (VectorCommitment, VectorSecret) {
    commit_vector(params, &a.vals[Space::Weight as usize], [7; 32]).unwrap()
}

#[test]
fn honest_proof_verifies() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    assert!(check(&cs, &a).is_ok());
    let (wc, ws) = commit(SMALL, &a);
    let proof = prove(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17").unwrap();
    let (verifier_cs, _) = toy(false, 0, 0, 0, 17);
    assert_eq!(verify(&SMALL, &verifier_cs, &[&wc], b"y=17", &proof), Ok(()));
}

#[test]
fn rejects_every_kind_of_bad_witness() {
    let (cs, good) = toy(true, 3, 5, 4, 17);
    let good = good.unwrap();
    let mut bad_bit = good.clone();
    bad_bit.vals[Space::Bit as usize][0] = Fp::new(2);
    let mut bad_product = good.clone();
    bad_product.vals[Space::Prod as usize][0] += Fp::ONE;
    let (_, bad_linear) = toy(true, 3, 5, 5, 17); // consistent gates and bits, but 3*5 + 5 != 17
    for (name, a) in [("bit", bad_bit), ("product", bad_product), ("linear", bad_linear.unwrap())] {
        assert!(check(&cs, &a).is_err());
        let (wc, ws) = commit(SMALL, &a);
        let proof = prove(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17").unwrap();
        assert!(verify(&SMALL, &cs, &[&wc], b"y=17", &proof).is_err(), "accepted a bad {name}");
    }
}

#[test]
fn rejects_tampering_and_transplants() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    let (wc, ws) = commit(SMALL, &a);
    let proof = prove(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17").unwrap();
    let mut tampered: Vec<(&str, Proof)> = Vec::new();
    let mut p = proof.clone();
    p.reps[0].code[3] += Fp::ONE;
    tampered.push(("code poly", p));
    let mut p = proof.clone();
    p.reps[1].linear[0] += Fp::ONE;
    tampered.push(("linear poly", p));
    let mut p = proof.clone();
    p.reps[0].quadratic[5] += Fp::ONE;
    tampered.push(("quadratic poly", p));
    let mut p = proof.clone();
    p.open_u[2].values[0] += Fp::ONE;
    tampered.push(("opened value", p));
    let mut p = proof.clone();
    p.open_ext[0][0].salt[0] ^= 1;
    tampered.push(("salt", p));
    let mut p = proof.clone();
    p.open_u[1].path[0][0] ^= 1;
    tampered.push(("merkle path", p));
    let mut p = proof.clone();
    p.root_u[0] ^= 1;
    tampered.push(("root", p));
    let mut p = proof.clone();
    p.nonce += 1;
    tampered.push(("nonce", p));
    for (name, p) in tampered {
        assert!(verify(&SMALL, &cs, &[&wc], b"y=17", &p).is_err(), "accepted tampered {name}");
    }
    assert!(verify(&SMALL, &cs, &[&wc], b"y=18", &proof).is_err(), "accepted under another statement");
    let (other_wc, _) = commit_vector(SMALL, &a.vals[Space::Weight as usize], [8; 32]).unwrap();
    assert!(verify(&SMALL, &cs, &[&other_wc], b"y=17", &proof).is_err(), "accepted under another commitment");
}

/// A cheating prover makes gate 0 hold in the X/Y/Z rows with forged input copies that
/// still multiply to the claimed output. Only the copy constraints stop it.
#[test]
fn rejects_a_forged_gate_input_copy() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    let (wc, ws) = commit(SMALL, &a);
    // Keep Z[0] = 12 (so ax + b = 17 still holds) but forge X[0] = 6, Y[0] = 2: 6*2 = 12.
    let forged = |rows: &mut [Vec<Fp>]| {
        let (x_row, y_row) = (2, 3); // one witness row, one bit row, then X, Y, Z
        rows[x_row][0] = Fp::new(6);
        rows[y_row][0] = Fp::new(2);
    };
    let proof = prove_tampered(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17", &Tamper { messages: &forged, ..Tamper::default() }).unwrap();
    assert!(verify(&SMALL, &cs, &[&wc], b"y=17", &proof).is_err());
    // Sanity: the untampered rows verify through the same path.
    let proof = prove_tampered(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17", &Tamper::default()).unwrap();
    assert_eq!(verify(&SMALL, &cs, &[&wc], b"y=17", &proof), Ok(()));
}

/// A proof that is right in every way but its proof of work is rejected by the work
/// check itself: the nonce is absorbed as usual, so the transcript stays consistent.
#[test]
fn rejects_a_proof_without_work() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    let (wc, ws) = commit(SMALL, &a);
    let lazy = prove_tampered(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17", &Tamper { skip_work: true, ..Tamper::default() }).unwrap();
    assert_eq!(verify(&SMALL, &cs, &[&wc], b"y=17", &lazy), Err("the proof of work doesn't check".into()));
}

/// A prover holding a satisfying witness for *different* weights (a = 4, x = 3) can't
/// prove against the commitment to a = 3.
#[test]
fn rejects_a_witness_for_uncommitted_weights() {
    let (cs, honest) = toy(true, 3, 5, 4, 17);
    let (wc, ws) = commit(SMALL, &honest.unwrap());
    let (_, other) = toy(true, 4, 5, 3, 17);
    let other = other.unwrap();
    assert!(check(&cs, &other).is_ok(), "the other witness satisfies the circuit on its own");
    assert!(prove(&SMALL, &cs, &other, &[(&wc, &ws)], b"y=17").is_err(), "the honest prover refuses");
    let proof = prove_tampered(&SMALL, &cs, &other, &[(&wc, &ws)], b"y=17", &Tamper::default()).unwrap();
    assert!(verify(&SMALL, &cs, &[&wc], b"y=17", &proof).is_err());
}

/// A witness whose only defect is a non-boolean bit (the bit is in no linear
/// constraint), so only the quadratic test's zero check can catch it.
#[test]
fn rejects_a_non_boolean_bit_alone() {
    let mut b = Builder::new(true);
    b.weight(Some(1));
    b.bit(Some(true));
    let (cs, a) = b.finish();
    let mut a = a.unwrap();
    a.vals[Space::Bit as usize][0] = Fp::new(2);
    let (wc, ws) = commit(SMALL, &a);
    let proof = prove(&SMALL, &cs, &a, &[(&wc, &ws)], b"bit").unwrap();
    assert!(verify(&SMALL, &cs, &[&wc], b"bit", &proof).is_err());
}

/// Forged test polynomials that pass their own algebraic check, absorbed before any
/// later challenge so the transcript stays consistent. Only the column checks remain.
#[test]
fn rejects_forged_polynomials_at_the_columns() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    let (wc, ws) = commit(SMALL, &a);
    let k = SMALL.k();
    type Forge<'a> = &'a dyn Fn(&mut Vec<Fp>);
    let forgeries: [(TestKind, Forge); 3] = [
        (TestKind::Code, &|p| p[0] += Fp::ONE),                          // still degree < k
        (TestKind::Linear, &|p| p[1] += Fp::ONE),                        // sum_H X = 0: the sum is unchanged
        (TestKind::Quadratic, &|p| { p[0] -= Fp::ONE; p[k] += Fp::ONE }), // + Z_H, still zero on H
    ];
    for (kind, forge) in forgeries {
        let poly = |test: TestKind, p: &mut Vec<Fp>| {
            if test == kind {
                forge(p);
            }
        };
        let tamper = Tamper { poly: &poly, ..Tamper::default() };
        let proof = prove_tampered(&SMALL, &cs, &a, &[(&wc, &ws)], b"y=17", &tamper).unwrap();
        let err = verify(&SMALL, &cs, &[&wc], b"y=17", &proof).unwrap_err();
        assert!(err.contains("fails at column"), "{kind:?} forgery caught by the wrong check: {err}");
    }
}

#[test]
fn bytes_round_trip() {
    let (cs, a) = toy(true, 3, 5, 4, 17);
    let a = a.unwrap();
    let (wc, ws) = commit(SMALL, &a);
    let proof = prove(&SMALL, &cs, &a, &[(&wc, &ws)], b"s").unwrap();
    let bytes = proof.to_bytes();
    assert_eq!(Proof::from_bytes(&bytes).unwrap(), proof);
    assert!(Proof::from_bytes(&bytes[..bytes.len() - 1]).is_err());
}

#[test]
fn proves_a_certificate_and_reuses_the_weight_commitment() {
    let mut rng = Rng::new(5);
    let (model, x) = loop {
        let model = Model::random(&mut rng, 2, 2, 2, 24);
        let x: Vec<u8> = (0..8).map(|_| rng.range(97, 122) as u8).collect();
        if model.flags(&x) {
            break (model, x);
        }
    };
    let alphabet = Alphabet::from_bytes(b"abc");
    let radius = redline_cert::certify_with(&model, &x, 6, &alphabet, redline_cert::Method::Interval).unwrap().radius;
    let values: Vec<Fp> = weights::values(&model).into_iter().map(Fp::from_i64).collect();
    let (wc, ws) = commit_vector(MID, &values, [9; 32]).unwrap();

    // Two statements, one commitment.
    for r in [0, radius] {
        let st = ibp::CertStatement { shape: Shape::of(&model), x: x.clone(), alphabet: alphabet.clone(), radius: r };
        let circuit = ibp::build(&st, Some(&model)).unwrap();
        let a = circuit.assignment.unwrap();
        assert!(check(&circuit.cs, &a).is_ok());
        let proof = prove(&MID, &circuit.cs, &a, &[(&wc, &ws)], &st.to_bytes()).unwrap();
        let verifier_cs = ibp::build(&st, None).unwrap().cs;
        assert_eq!(verify(&MID, &verifier_cs, &[&wc], &st.to_bytes(), &proof), Ok(()), "radius {r}");
    }

    // Overclaiming the radius: the honest witness fails, and so does its proof.
    let st = ibp::CertStatement { shape: Shape::of(&model), x: x.clone(), alphabet, radius: radius + 1 };
    if x.len() + radius < model.max_len {
        let circuit = ibp::build(&st, Some(&model)).unwrap();
        let a = circuit.assignment.unwrap();
        let proof = prove(&MID, &circuit.cs, &a, &[(&wc, &ws)], &st.to_bytes()).unwrap();
        assert!(verify(&MID, &circuit.cs, &[&wc], &st.to_bytes(), &proof).is_err());
    }
}

/// A counterexample with the suffix committed separately: the proof verifies against
/// (C_G, h), fails against a commitment to any other suffix or without h, and opening h
/// (alpha plus its seed) reproduces the root.
#[test]
fn proves_a_hidden_counterexample() {
    use redline_circuit::counterexample::{CounterStatement, build};
    let alphabet = Alphabet::from_bytes(b"abcdef");
    let mut rng = Rng::new(11);
    let (model, x, suffix) = 'found: loop {
        let model = Model::random(&mut rng, 2, 2, 2, 24);
        let x: Vec<u8> = (0..6).map(|_| rng.range(97, 102) as u8).collect();
        if !model.flags(&x) {
            continue;
        }
        for a in b"abcdef" {
            for b in b"abcdef" {
                if !model.flags(&[x.as_slice(), &[*a, *b]].concat()) {
                    break 'found (model, x, vec![*a, *b]);
                }
            }
        }
    };
    let st = CounterStatement { shape: Shape::of(&model), x: x.clone(), alphabet, length: 2 };
    let (cs, a) = build(&st, Some((&model, &suffix))).unwrap();
    let a = a.unwrap();
    assert!(check(&cs, &a).is_ok());
    let weights: Vec<Fp> = weights::values(&model).into_iter().map(Fp::from_i64).collect();
    let (wc, ws) = commit_vector(MID, &weights, [1; 32]).unwrap();
    let alpha: Vec<Fp> = suffix.iter().map(|&t| Fp::new(t as u64)).collect();
    let (h, hs) = commit_vector(MID, &alpha, [2; 32]).unwrap();

    let proof = prove(&MID, &cs, &a, &[(&wc, &ws), (&h, &hs)], &st.to_bytes()).unwrap();
    let verifier_cs = build(&st, None).unwrap().0;
    assert_eq!(verify(&MID, &verifier_cs, &[&wc, &h], &st.to_bytes(), &proof), Ok(()));

    let other: Vec<Fp> = alpha.iter().map(|&v| v + Fp::ONE).collect();
    let (h2, _) = commit_vector(MID, &other, [2; 32]).unwrap();
    assert!(verify(&MID, &verifier_cs, &[&wc, &h2], &st.to_bytes(), &proof).is_err(), "other suffix");
    assert!(verify(&MID, &verifier_cs, &[&wc], &st.to_bytes(), &proof).is_err(), "missing h");
    assert_eq!(commit_vector(MID, &alpha, [2; 32]).unwrap().0, h, "opening reproduces h");
}

/// A fresh commitment to the same weights, proven equal to the old one: a circuit with
/// no gates or bits, only copy constraints across two external matrices.
#[test]
fn proves_a_recommitment() {
    use redline_circuit::recommit::{RecommitStatement, build};
    let model = Model::random(&mut Rng::new(12), 2, 2, 2, 16);
    let st = RecommitStatement { shape: Shape::of(&model) };
    let (cs, a) = build(&st, Some(&model)).unwrap();
    let a = a.unwrap();
    let weights: Vec<Fp> = weights::values(&model).into_iter().map(Fp::from_i64).collect();
    let (old, olds) = commit_vector(MID, &weights, [1; 32]).unwrap();
    let (new, news) = commit_vector(MID, &weights, [9; 32]).unwrap();
    assert_ne!(old.root, new.root, "a fresh seed gives a fresh root");

    let proof = prove(&MID, &cs, &a, &[(&old, &olds), (&new, &news)], &st.to_bytes()).unwrap();
    let verifier_cs = build(&st, None).unwrap().0;
    assert_eq!(verify(&MID, &verifier_cs, &[&old, &new], &st.to_bytes(), &proof), Ok(()));

    // A new commitment to different weights, with a witness that matches it (the honest
    // prover refuses a mismatched one) and so breaks one equality.
    let mut other = weights.clone();
    other[3] += Fp::ONE;
    let (bad, bads) = commit_vector(MID, &other, [9; 32]).unwrap();
    let mut lying = a.clone();
    lying.vals[Space::Input as usize][3] += Fp::ONE;
    assert!(check(&cs, &lying).is_err());
    let forged = prove(&MID, &cs, &lying, &[(&old, &olds), (&bad, &bads)], &st.to_bytes()).unwrap();
    assert!(verify(&MID, &verifier_cs, &[&old, &bad], &st.to_bytes(), &forged).is_err(), "different weights");
    assert!(verify(&MID, &verifier_cs, &[&old, &bad], &st.to_bytes(), &proof).is_err(), "proof transplanted to another root");
}
