//! The prover.

use redline_circuit::{Assignment, ConstraintSystem};
use redline_crypto::Fp;
use redline_crypto::ntt::{intt, ntt};
use redline_crypto::rng::HashRng;

use crate::layout::{EXTERNAL, Layout, check_externals, combine, num_linear};
use crate::matrix::{Matrix, data_row};
use crate::proof::{Proof, RepPolys};
use crate::{Code, Params, VectorCommitment, VectorSecret, protocol};

/// One external commitment and the prover's opening of it.
pub type External<'a> = (&'a VectorCommitment, &'a VectorSecret);

/// Prove that `assignment` satisfies `cs`, with the weight variables (and input
/// variables, if any) equal to the vectors committed in `externals`, in that order.
/// `statement` binds the public inputs into the transcript. An unsatisfying assignment
/// still yields a proof, which verification rejects.
pub fn prove(params: &Params, cs: &ConstraintSystem, assignment: &Assignment, externals: &[External], statement: &[u8]) -> Result<Proof, String> {
    for ((_, secret), space) in externals.iter().zip(EXTERNAL) {
        if secret.values != assignment.vals[space as usize] {
            return Err(format!("the circuit's {space:?} values differ from the committed ones"));
        }
    }
    prove_tampered(params, cs, assignment, externals, statement, &Tamper::default())
}

#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TestKind {
    Code,
    Linear,
    Quadratic,
}

/// Test hook for playing a cheating prover that keeps the transcript consistent:
/// `messages` rewrites the data rows before commitment, and `poly` rewrites each test
/// polynomial *before* it is absorbed, so every later challenge follows from the lie.
/// `observe` sees every row of the proof matrix, randomness and masks included, as
/// values on H, so hiding tests can tell what the proof would look like without them.
#[doc(hidden)]
pub struct Tamper<'a> {
    pub messages: &'a dyn Fn(&mut [Vec<Fp>]),
    pub poly: &'a dyn Fn(TestKind, &mut Vec<Fp>),
    pub observe: &'a dyn Fn(&[Vec<Fp>]),
    /// Absorb a nonce whose work fails, instead of grinding one that passes.
    pub skip_work: bool,
}

impl Default for Tamper<'_> {
    fn default() -> Self {
        fn rows(_: &mut [Vec<Fp>]) {}
        fn poly(_: TestKind, _: &mut Vec<Fp>) {}
        fn observe(_: &[Vec<Fp>]) {}
        Tamper { messages: &rows, poly: &poly, observe: &observe, skip_work: false }
    }
}

/// [`prove`] without the committed-values check, under `tamper`. The result must never
/// verify unless `tamper` does nothing.
#[doc(hidden)]
pub fn prove_tampered(
    params: &Params,
    cs: &ConstraintSystem,
    assignment: &Assignment,
    externals: &[External],
    statement: &[u8],
    tamper: &Tamper,
) -> Result<Proof, String> {
    params.validate()?;
    let commitments: Vec<&VectorCommitment> = externals.iter().map(|(c, _)| *c).collect();
    check_externals(params, cs, &commitments)?;
    let code = Code::new(params);
    let layout = Layout::new(cs, params.ell, commitments.iter().map(|c| c.rows()).collect(), params.sigma);
    let mut rng = HashRng::from_os();
    let (k, ell) = (code.k, code.ell);

    // Data rows, then five mask rows per repetition.
    let mut messages = layout.u_messages(cs, &assignment.vals);
    (tamper.messages)(&mut messages);
    let mut rows: Vec<Vec<Fp>> = messages.iter().map(|m| data_row(&code, m, &mut rng)).collect();
    for _ in 0..params.sigma {
        rows.push(rng.fps(k)); // code mask: any codeword
        // Linear mask A + X^k*B must sum to zero over H: sum_H A + sum_H B = 0.
        let mut a = rng.fps(k);
        let b = rng.fps(k);
        let total: Fp = a[..k - 1].iter().chain(&b).copied().sum();
        a[k - 1] = -total;
        rows.push(a);
        rows.push(b);
        // Quadratic mask A + X^k*B must vanish on the message points: A = -B there.
        let b = rng.fps(k);
        let mut a = rng.fps(k);
        for s in 0..ell {
            a[s] = -b[s];
        }
        rows.push(a);
        rows.push(b);
    }
    (tamper.observe)(&rows);
    let u = Matrix::commit(&code, rows, &mut rng);
    let mut t = protocol::start(params, statement, &commitments, &u.root());
    // Every row's coefficients in global order: externals, then U.
    let all_coeffs: Vec<&Vec<Fp>> = externals.iter().flat_map(|(_, s)| &s.matrix.coeffs).chain(&u.coeffs).collect();
    let ext_total = layout.ext_total();

    // Every row's evaluations on D = <omega_2k>, reused by both tests in every repetition.
    let on_d = |c: &[Fp]| {
        let mut v = c.to_vec();
        v.resize(2 * k, Fp::ZERO);
        ntt(&mut v);
        v
    };
    let d_all: Vec<Vec<Fp>> = all_coeffs.iter().map(|c| on_d(c)).collect();
    let du = &d_all[ext_total..];

    let mut reps = Vec::with_capacity(params.sigma);
    for rep in 0..params.sigma {
        let masks = layout.masks(rep);

        // Code test: sum r_i*p_i over all rows, with this repetition's code mask at weight 1.
        let mut r = protocol::expand(&mut t, b"code", ext_total + layout.u_rows());
        r[ext_total + masks.code] = Fp::ONE;
        let mut code_poly = vec![Fp::ZERO; k];
        for (ri, c) in r.iter().zip(&all_coeffs) {
            for (acc, &ci) in code_poly.iter_mut().zip(c.iter()) {
                *acc += *ri * ci;
            }
        }
        (tamper.poly)(TestKind::Code, &mut code_poly);
        t.absorb_fps(b"code-poly", &code_poly);

        // Linear test: q = sum_i a_hat_i*p_i, where a_hat_i interpolates row i of r^TA on H.
        let r = protocol::expand(&mut t, b"linear", num_linear(cs));
        let comb = combine(cs, &layout, &r);
        let mut acc = vec![Fp::ZERO; 2 * k];
        for (coef, d) in comb.ext.iter().flatten().chain(&comb.u).zip(&d_all) {
            if coef.iter().all(|&c| c == Fp::ZERO) {
                continue;
            }
            let mut a = coef.clone();
            a.resize(k, Fp::ZERO);
            intt(&mut a);
            for (x, (&ai, &di)) in acc.iter_mut().zip(on_d(&a).iter().zip(d)) {
                *x += ai * di;
            }
        }
        let mut linear = masked(acc, &u.coeffs[masks.lin_a], &u.coeffs[masks.lin_b]);
        (tamper.poly)(TestKind::Linear, &mut linear);
        t.absorb_fps(b"linear-poly", &linear);

        // Quadratic test: sum_i r_i*(p_x*p_y - p_z) over gate triples and bit rows.
        let triples = layout.quad_triples();
        let r = protocol::expand(&mut t, b"quadratic", triples.len());
        let mut acc = vec![Fp::ZERO; 2 * k];
        for (&ri, &(x, y, z)) in r.iter().zip(&triples) {
            for (i, a) in acc.iter_mut().enumerate() {
                *a += ri * (du[x][i] * du[y][i] - du[z][i]);
            }
        }
        let mut quadratic = masked(acc, &u.coeffs[masks.quad_a], &u.coeffs[masks.quad_b]);
        (tamper.poly)(TestKind::Quadratic, &mut quadratic);
        t.absorb_fps(b"quadratic-poly", &quadratic);

        reps.push(RepPolys { code: code_poly, linear, quadratic });
    }

    let nonce = if tamper.skip_work {
        protocol::first_nonce(&mut t, params.pow_bits, false)
    } else {
        protocol::grind(&mut t, params.pow_bits)
    };
    let cols = protocol::columns(&mut t, code.n, params.t);
    Ok(Proof {
        root_u: u.root(),
        reps,
        nonce,
        open_ext: externals.iter().map(|(_, s)| cols.iter().map(|&j| s.matrix.open(j)).collect()).collect(),
        open_u: cols.iter().map(|&j| u.open(j)).collect(),
    })
}

/// Coefficients from evaluations on D, plus the mask A + X^k*B.
fn masked(mut evals: Vec<Fp>, a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    intt(&mut evals);
    let k = a.len();
    for i in 0..k {
        evals[i] += a[i];
        evals[k + i] += b[i];
    }
    evals
}
