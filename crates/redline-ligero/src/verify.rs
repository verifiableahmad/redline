//! The verifier.

use redline_circuit::ConstraintSystem;
use redline_crypto::Fp;
use redline_crypto::field::batch_inverse;
use redline_crypto::ntt::ntt;

use crate::layout::{Layout, check_externals, combine, num_linear};
use crate::matrix::verify_opening;
use crate::proof::Proof;
use crate::{Code, Params, VectorCommitment, eval, protocol};

/// One repetition's challenges: code, linear and quadratic.
pub(crate) type RepChallenges = (Vec<Fp>, Vec<Fp>, Vec<Fp>);

/// Replay the transcript to recover every challenge and the opened columns, and check
/// the proof of work.
pub(crate) fn replay(
    params: &Params,
    cs: &ConstraintSystem,
    layout: &Layout,
    externals: &[&VectorCommitment],
    statement: &[u8],
    proof: &Proof,
) -> (Vec<RepChallenges>, Vec<usize>, bool) {
    let ext_total = layout.ext_total();
    let mut t = protocol::start(params, statement, externals, &proof.root_u);
    let mut challenges = Vec::with_capacity(proof.reps.len());
    for (i, rep) in proof.reps.iter().enumerate() {
        let mut r_code = protocol::expand(&mut t, b"code", ext_total + layout.u_rows());
        r_code[ext_total + layout.masks(i).code] = Fp::ONE;
        t.absorb_fps(b"code-poly", &rep.code);
        let r_lin = protocol::expand(&mut t, b"linear", num_linear(cs));
        t.absorb_fps(b"linear-poly", &rep.linear);
        let r_quad = protocol::expand(&mut t, b"quadratic", layout.quad_triples().len());
        t.absorb_fps(b"quadratic-poly", &rep.quadratic);
        challenges.push((r_code, r_lin, r_quad));
    }
    let worked = protocol::check_work(&mut t, params.pow_bits, proof.nonce);
    (challenges, protocol::columns(&mut t, params.n(), params.t), worked)
}

/// Check `proof` for the circuit `cs` (rebuilt by the verifier from public data), the
/// public statement bytes, and the external commitments: the weights, then the input
/// if the circuit has one.
pub fn verify(params: &Params, cs: &ConstraintSystem, externals: &[&VectorCommitment], statement: &[u8], proof: &Proof) -> Result<(), String> {
    params.validate()?;
    check_externals(params, cs, externals)?;
    let code = Code::new(params);
    let layout = Layout::new(cs, params.ell, externals.iter().map(|c| c.rows()).collect(), params.sigma);
    let (k, n, ell) = (code.k, code.n, code.ell);
    let ext_total = layout.ext_total();
    let shapes_ok = proof.reps.len() == params.sigma
        && proof.reps.iter().all(|r| r.code.len() == k && r.linear.len() == 2 * k && r.quadratic.len() == 2 * k)
        && proof.open_ext.len() == externals.len()
        && proof.open_ext.iter().all(|o| o.len() == params.t)
        && proof.open_u.len() == params.t;
    if !shapes_ok {
        return Err("malformed proof".into());
    }

    let (challenges, cols, worked) = replay(params, cs, &layout, externals, statement, proof);
    if !worked {
        return Err("the proof of work doesn't check".into());
    }

    // Openings are the committed columns.
    // A proof made for another statement or commitment was challenged at other columns,
    // so this is also where transplanted proofs fail.
    for (q, &j) in cols.iter().enumerate() {
        for (e, (c, rows)) in externals.iter().zip(&layout.ext_rows).enumerate() {
            if !verify_opening(&c.root, n, j, *rows, &proof.open_ext[e][q]) {
                return Err(format!("external {e} column {j} doesn't open (wrong statement or commitment, or a tampered proof)"));
            }
        }
        if !verify_opening(&proof.root_u, n, j, layout.u_rows(), &proof.open_u[q]) {
            return Err(format!("proof column {j} doesn't open (wrong statement or commitment, or a tampered proof)"));
        }
    }
    // Each opened column in global row order: externals, then U.
    let columns: Vec<Vec<Fp>> = (0..cols.len())
        .map(|q| proof.open_ext.iter().flat_map(|o| o[q].values.iter().copied()).chain(proof.open_u[q].values.iter().copied()).collect())
        .collect();
    let col = |q: usize, row: usize| -> Fp { columns[q][row] };
    let etas: Vec<Fp> = cols.iter().map(|&j| code.eta(j)).collect();
    let eta_k: Vec<Fp> = etas.iter().map(|e| e.pow(k as u64)).collect();

    // Lagrange basis of H at each eta, on the message points: L_s(eta) = (eta^k - 1)*omega^s / (k*(eta - omega^s)).
    let h: Vec<Fp> = (0..ell as u64).map(|s| code.omega_k.pow(s)).collect();
    let lagrange: Vec<Vec<Fp>> = etas
        .iter()
        .zip(&eta_k)
        .map(|(&e, &ek)| {
            let kf = Fp::new(k as u64);
            let mut den: Vec<Fp> = h.iter().map(|&w| kf * (e - w)).collect();
            batch_inverse(&mut den);
            h.iter().zip(den).map(|(&w, d)| (ek - Fp::ONE) * w * d).collect()
        })
        .collect();

    let triples = layout.quad_triples();
    for (rep_idx, (rep, (r_code, r_lin, r_quad))) in proof.reps.iter().zip(&challenges).enumerate() {
        let masks = layout.masks(rep_idx);
        let mask = |q: usize, row: usize| col(q, ext_total + row);

        // Code test at every opened column.
        for (q, &e) in etas.iter().enumerate() {
            let expected: Fp = r_code.iter().enumerate().map(|(i, &r)| r * col(q, i)).sum();
            if eval(&rep.code, e) != expected {
                return Err(format!("code test fails at column {} (repetition {rep_idx})", cols[q]));
            }
        }

        // Linear test: sum_H q = k*(q_0 + q_k) must equal r^Tb, and q must match the columns.
        let comb = combine(cs, &layout, r_lin);
        if Fp::new(k as u64) * (rep.linear[0] + rep.linear[k]) != comb.beta {
            return Err(format!("linear constraints don't hold (repetition {rep_idx})"));
        }
        for (q, &e) in etas.iter().enumerate() {
            let mut expected = mask(q, masks.lin_a) + eta_k[q] * mask(q, masks.lin_b);
            for (i, coef) in comb.ext.iter().flatten().chain(&comb.u).enumerate() {
                let a_at_eta: Fp = coef.iter().zip(&lagrange[q]).map(|(&c, &l)| c * l).sum();
                expected += a_at_eta * col(q, i);
            }
            if eval(&rep.linear, e) != expected {
                return Err(format!("linear test fails at column {} (repetition {rep_idx})", cols[q]));
            }
        }

        // Quadratic test: zero on the message points of H (the even points of D) and
        // consistent with the columns.
        let mut on_d = rep.quadratic.clone();
        ntt(&mut on_d);
        if (0..ell).any(|s| on_d[2 * s] != Fp::ZERO) {
            return Err(format!("multiplication or bit constraints don't hold (repetition {rep_idx})"));
        }
        for (q, &e) in etas.iter().enumerate() {
            let mut expected = mask(q, masks.quad_a) + eta_k[q] * mask(q, masks.quad_b);
            for (&r, &(x, y, z)) in r_quad.iter().zip(&triples) {
                let (x, y, z) = (mask(q, x), mask(q, y), mask(q, z));
                expected += r * (x * y - z);
            }
            if eval(&rep.quadratic, e) != expected {
                return Err(format!("quadratic test fails at column {} (repetition {rep_idx})", cols[q]));
            }
        }
    }
    Ok(())
}
