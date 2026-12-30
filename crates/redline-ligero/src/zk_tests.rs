//! Hiding and binding tests (docs/review-findings-1.md, Z5 and Z6).
//!
//! Zero knowledge rests on randomness the verifier never sees: the random slots of every
//! row and the mask rows. An honest proof verifies just as well without them, so no
//! soundness test notices if they go missing. These tests compute, from the prover's
//! side, what the proof would show without each source of randomness, and check that
//! the proof shows something else.

use std::cell::RefCell;

use redline_circuit::{Assignment, Builder, ConstraintSystem, Lc, Space};
use redline_crypto::Fp;
use redline_crypto::ntt::{intt, ntt};
use redline_crypto::rng::HashRng;

use crate::layout::{Layout, combine};
use crate::matrix::Matrix;
use crate::proof::Proof;
use crate::tests::SMALL;
use crate::verify::replay;
use crate::{Code, Tamper, VectorCommitment, VectorSecret, commit_vector, prove_tampered, verify};

const STATEMENT: &[u8] = b"y = 17";

/// Weights (a, b), witness x with a*x + b = 17, and x as 8 bits: weights, witness,
/// bits and a gate, so every row kind is present.
fn toy(a: i64, x: i64) -> (ConstraintSystem, Assignment) {
    let mut bld = Builder::new(true);
    let wa = bld.weight(Some(a));
    let wb = bld.weight(Some(5));
    let wx = bld.witness(Some(x));
    let ax = bld.mul(wa, wx);
    bld.assert_zero(Lc::var(ax).plus(&Lc::var(wb)).plus_const(-17));
    bld.bits(&Lc::var(wx), 8);
    let (cs, assignment) = bld.finish();
    (cs, assignment.unwrap())
}

fn weights(a: &Assignment) -> &[Fp] {
    &a.vals[Space::Weight as usize]
}

/// A proof, and every row of its matrix as values on H.
fn prove_observed(cs: &ConstraintSystem, a: &Assignment, wc: &VectorCommitment, ws: &VectorSecret) -> (Proof, Vec<Vec<Fp>>) {
    let rows = RefCell::new(vec![]);
    let observe = |r: &[Vec<Fp>]| *rows.borrow_mut() = r.to_vec();
    let proof = prove_tampered(&SMALL, cs, a, &[(wc, ws)], STATEMENT, &Tamper { observe: &observe, ..Tamper::default() }).unwrap();
    assert_eq!(verify(&SMALL, cs, &[wc], STATEMENT, &proof), Ok(()));
    (proof, rows.into_inner())
}

fn layout(cs: &ConstraintSystem, wc: &VectorCommitment) -> Layout {
    Layout::new(cs, SMALL.ell, vec![wc.rows()], SMALL.sigma)
}

/// The codeword of a row with `values`' message slots and zeros where its randomness goes.
fn without_randomness(code: &Code, values: &[Fp]) -> Vec<Fp> {
    let mut v = values[..values.len().min(code.ell)].to_vec();
    v.resize(code.k, Fp::ZERO);
    code.encode(&v).1
}

/// Coefficients from evaluations on D = <omega_2k>, and evaluations from coefficients.
fn coeffs_from_d(mut v: Vec<Fp>) -> Vec<Fp> {
    intt(&mut v);
    v
}

fn on_d(c: &[Fp], k: usize) -> Vec<Fp> {
    let mut v = c.to_vec();
    v.resize(2 * k, Fp::ZERO);
    ntt(&mut v);
    v
}

fn all_nonzero(v: &[Fp]) -> bool {
    v.iter().all(|&x| x != Fp::ZERO)
}

/// Opened columns are not what the rows' messages alone would give: each row's random
/// slots are there, in the weight commitment and in the proof's own matrix.
#[test]
fn opened_columns_carry_each_rows_randomness() {
    let (cs, a) = toy(3, 4);
    let code = Code::new(&SMALL);
    let (wc, ws) = commit_vector(SMALL, weights(&a), [7; 32]).unwrap();
    let (proof, rows) = prove_observed(&cs, &a, &wc, &ws);
    let lay = layout(&cs, &wc);
    let (_, cols, _) = replay(&SMALL, &cs, &lay, &[&wc], STATEMENT, &proof);

    let weight_rows: Vec<Vec<Fp>> = weights(&a).chunks(SMALL.ell).map(|m| without_randomness(&code, m)).collect();
    let data_rows: Vec<Vec<Fp>> = rows[..lay.data_rows].iter().map(|r| without_randomness(&code, r)).collect();
    for (q, &j) in cols.iter().enumerate() {
        for (i, w) in weight_rows.iter().enumerate() {
            assert_ne!(proof.open_ext[0][q].values[i], w[j], "weight row {i} opens unpadded at column {j}");
        }
        for (i, w) in data_rows.iter().enumerate() {
            assert_ne!(proof.open_u[q].values[i], w[j], "proof row {i} opens unpadded at column {j}");
        }
    }
}

/// Each test polynomial differs from the one the unmasked rows give by a polynomial with
/// no zero coefficient: a uniform mask, which leaves nothing of the witness to read off.
#[test]
fn test_polynomials_are_masked() {
    let (cs, a) = toy(3, 4);
    let code = Code::new(&SMALL);
    let k = code.k;
    let (wc, ws) = commit_vector(SMALL, weights(&a), [7; 32]).unwrap();
    let (proof, rows) = prove_observed(&cs, &a, &wc, &ws);
    let lay = layout(&cs, &wc);
    let (challenges, _, _) = replay(&SMALL, &cs, &lay, &[&wc], STATEMENT, &proof);
    let ext = lay.ext_total();
    let u_coeffs: Vec<Vec<Fp>> = rows.iter().map(|r| code.encode(r).0).collect();
    let all: Vec<&Vec<Fp>> = ws.matrix.coeffs.iter().chain(&u_coeffs).collect();
    let d_all: Vec<Vec<Fp>> = all.iter().map(|c| on_d(c, k)).collect();

    for (rep_idx, (rep, (r_code, r_lin, r_quad))) in proof.reps.iter().zip(&challenges).enumerate() {
        let mask_row = ext + lay.masks(rep_idx).code;
        // Code test: every row but this repetition's mask, with its challenge weight.
        let mut code_poly = vec![Fp::ZERO; k];
        for (_, (&r, c)) in r_code.iter().zip(&all).enumerate().filter(|&(i, _)| i != mask_row) {
            for (acc, &ci) in code_poly.iter_mut().zip(c.iter()) {
                *acc += r * ci;
            }
        }
        let diff: Vec<Fp> = rep.code.iter().zip(&code_poly).map(|(&p, &u)| p - u).collect();
        assert!(all_nonzero(&diff), "code polynomial unmasked (repetition {rep_idx})");

        // Linear test: sum_i a_hat_i * p_i over the weight rows and the proof's data rows.
        let comb = combine(&cs, &lay, r_lin);
        let mut acc = vec![Fp::ZERO; 2 * k];
        for (coef, d) in comb.ext.iter().flatten().chain(&comb.u).zip(&d_all) {
            let mut ahat = coef.clone();
            ahat.resize(k, Fp::ZERO);
            intt(&mut ahat);
            for (x, (&ai, &di)) in acc.iter_mut().zip(on_d(&ahat, k).iter().zip(d)) {
                *x += ai * di;
            }
        }
        let unmasked = coeffs_from_d(acc);
        let diff: Vec<Fp> = rep.linear.iter().zip(&unmasked).map(|(&p, &u)| p - u).collect();
        assert!(all_nonzero(&diff), "linear polynomial unmasked (repetition {rep_idx})");

        // Quadratic test: sum_i r_i * (p_x * p_y - p_z) over gate and bit rows.
        let du = &d_all[ext..];
        let mut acc = vec![Fp::ZERO; 2 * k];
        for (&r, &(x, y, z)) in r_quad.iter().zip(&lay.quad_triples()) {
            for (i, a) in acc.iter_mut().enumerate() {
                *a += r * (du[x][i] * du[y][i] - du[z][i]);
            }
        }
        let unmasked = coeffs_from_d(acc);
        let diff: Vec<Fp> = rep.quadratic.iter().zip(&unmasked).map(|(&p, &u)| p - u).collect();
        assert!(all_nonzero(&diff), "quadratic polynomial unmasked (repetition {rep_idx})");
    }
}

/// The randomness the prover draws looks uniform: the top four bits of every random slot
/// and mask value, over many proofs, fill sixteen buckets evenly.
#[test]
fn prover_randomness_is_spread_evenly() {
    let (cs, a) = toy(3, 4);
    let (wc, ws) = commit_vector(SMALL, weights(&a), [7; 32]).unwrap();
    let lay = layout(&cs, &wc);
    let mut buckets = [0usize; 16];
    for _ in 0..30 {
        let (_, rows) = prove_observed(&cs, &a, &wc, &ws);
        let random_slots = rows[..lay.data_rows].iter().flat_map(|r| &r[SMALL.ell..]);
        let masks = rows[lay.data_rows..].iter().flatten();
        for v in random_slots.chain(masks) {
            buckets[(v.value() >> 60) as usize] += 1;
        }
    }
    let n: usize = buckets.iter().sum();
    let expected = n as f64 / 16.0;
    for (b, &count) in buckets.iter().enumerate() {
        assert!((count as f64 - expected).abs() < 0.2 * expected, "bucket {b}: {count} of {n}");
    }
}

/// Rank of a matrix over F_p, by Gaussian elimination.
fn rank(mut m: Vec<Vec<Fp>>) -> usize {
    let cols = m.first().map_or(0, Vec::len);
    let mut r = 0;
    for c in 0..cols {
        let Some(p) = (r..m.len()).find(|&i| m[i][c] != Fp::ZERO) else { continue };
        m.swap(r, p);
        let inv = m[r][c].inverse().unwrap();
        let pivot: Vec<Fp> = m[r].iter().map(|&v| v * inv).collect();
        for (i, row) in m.iter_mut().enumerate() {
            if i != r && row[c] != Fp::ZERO {
                let f = row[c];
                for (x, &p) in row.iter_mut().zip(&pivot) {
                    *x -= f * p;
                }
            }
        }
        m[r] = pivot;
        r += 1;
    }
    r
}

/// The proof budget, checked with linear algebra rather than its formula. A row is a
/// polynomial f of degree < k: its values on H's first ell points are the messages, on
/// the other k - ell points they are random. Openings at points eta reveal nothing about
/// the messages exactly when the random values alone can explain any openings, that is,
/// when the matrix [L_s(eta_j)] for random slots s has full row rank. That holds up to
/// (k - ell) / t proofs and fails one proof later.
#[test]
fn the_proof_budget_is_where_openings_start_to_pin_the_weights() {
    let (cs, a) = toy(3, 4);
    let code = Code::new(&SMALL);
    let (k, ell) = (code.k, code.ell);
    let budget = SMALL.proofs_per_commitment();
    assert_eq!(budget, (k - ell) / SMALL.t);
    let (wc, ws) = commit_vector(SMALL, weights(&a), [7; 32]).unwrap();
    let lay = layout(&cs, &wc);
    let h: Vec<Fp> = (0..k as u64).map(|s| code.omega_k.pow(s)).collect();
    // Row j: the Lagrange basis of H at eta_j, L_s(eta) = (eta^k - 1) * omega^s / (k * (eta - omega^s)).
    let basis = |j: usize| -> Vec<Fp> {
        let e = code.eta(j);
        let ek = e.pow(k as u64);
        h.iter().map(|&w| (ek - Fp::ONE) * w * (Fp::new(k as u64) * (e - w)).inverse().unwrap()).collect()
    };
    let mut opened: Vec<usize> = vec![];
    for proofs in 1..=budget + 1 {
        let (proof, _) = prove_observed(&cs, &a, &wc, &ws);
        opened.extend(replay(&SMALL, &cs, &lay, &[&wc], STATEMENT, &proof).1);
        opened.sort();
        opened.dedup();
        let full: Vec<Vec<Fp>> = opened.iter().map(|&j| basis(j)).collect();
        let random_part: Vec<Vec<Fp>> = full.iter().map(|row| row[ell..].to_vec()).collect();
        let (t, r_random, r_full) = (opened.len(), rank(random_part), rank(full));
        if proofs <= budget {
            assert_eq!(r_random, t, "{proofs} proofs: {t} openings must be explained by randomness alone");
        } else {
            assert!(t > k - ell, "{proofs} proofs opened only {t} distinct columns; pick another seed");
            assert!(r_random < t && r_full > r_random, "{proofs} proofs: the openings must fix some function of the weights");
        }
    }
}

/// A weight "matrix" that encodes W1 on half its columns and W2 on the other half, so
/// that proofs opening different columns might read different weights. Whichever weights
/// the prover claims, some opened column shows the other ones, and no proof verifies.
#[test]
fn a_two_faced_weight_matrix_supports_no_proof() {
    let code = Code::new(&SMALL);
    let (cs, a1) = toy(3, 4);
    let (cs2, a2) = toy(4, 3); // 4*3 + 5 = 17 too: both statements are true
    assert_eq!(cs, cs2);
    let mut verified = 0;
    for seed in 0..10u8 {
        let mut rng = HashRng::from_seed([seed; 32]);
        let encode = |w: &[Fp], rng: &mut HashRng| {
            let mut row = w.to_vec();
            row.resize(code.ell, Fp::ZERO);
            row.extend(rng.fps(code.k - code.ell));
            code.encode(&row)
        };
        let ((c1, w1), (c2, w2)) = (encode(weights(&a1), &mut rng), encode(weights(&a2), &mut rng));
        let mixed: Vec<Fp> = (0..code.n).map(|j| if j < code.n / 2 { w1[j] } else { w2[j] }).collect();
        let salts: Vec<[u8; 32]> = (0..code.n).map(|_| rng.bytes32()).collect();
        let face = |coeffs: Vec<Fp>, a: &Assignment| VectorSecret {
            values: weights(a).to_vec(),
            seed: [seed; 32],
            matrix: Matrix::from_parts(vec![coeffs], vec![mixed.clone()], salts.clone()),
        };
        let (s1, s2) = (face(c1, &a1), face(c2, &a2));
        let wc = VectorCommitment { params: SMALL, root: s1.matrix.root(), count: 2 };
        assert_eq!(wc.root, s2.matrix.root(), "one commitment, two faces");
        for (a, s) in [(&a1, &s1), (&a2, &s2)] {
            let proof = prove_tampered(&SMALL, &cs, a, &[(&wc, s)], STATEMENT, &Tamper::default()).unwrap();
            verified += verify(&SMALL, &cs, &[&wc], STATEMENT, &proof).is_ok() as usize;
        }
    }
    assert_eq!(verified, 0);
}

/// The same faces, honestly committed, both verify: the test above fails for the reason
/// it means to.
#[test]
fn each_face_alone_verifies() {
    let (cs, a1) = toy(3, 4);
    let (_, a2) = toy(4, 3);
    for a in [&a1, &a2] {
        let (wc, ws) = commit_vector(SMALL, weights(a), [1; 32]).unwrap();
        prove_observed(&cs, a, &wc, &ws);
    }
}
