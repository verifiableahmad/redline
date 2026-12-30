//! The `Certified` circuit (docs/PLAN.md §6): the interval certifier of `redline-cert`,
//! in constraints.
//!
//! Public: the shape, the prompt x, the alphabet Sigma, and the claimed radius r. Private:
//! the weights. Satisfiable iff G flags x and, for every length k = 1..=r, the interval
//! lower bound on logit(x||alpha) over alpha in Sigma^k is positive. Lengths with |x| + k > max_len
//! are fail-closed and need no constraint.
//!
//! The circuit computes exactly `Certifier::bound`. Two things differ only in form:
//! - Column extremes are witnesses `m_lo <= table[c][j][t] <= m_hi` for all t in Sigma. Any
//!   such bounds are sound; the honest prover supplies the true min and max.
//! - Sign-split interval arithmetic depends on secret weight signs, so it is done
//!   with in-circuit selects on each weight's sign bit.

use redline_model::{Alphabet, Model};

use crate::shape::Shape;
use crate::weights::{self, Weights};
use crate::{Assignment, Builder, ConstraintSystem, Lc, Var};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertStatement {
    pub shape: Shape,
    pub x: Vec<u8>,
    pub alphabet: Alphabet,
    pub radius: usize,
}

impl CertStatement {
    /// Canonical bytes for the transcript.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"redline-certified-v0".to_vec();
        out.extend(self.shape.to_bytes());
        out.extend((self.x.len() as u64).to_le_bytes());
        out.extend(&self.x);
        out.extend((0..=255u8).map(|t| self.alphabet.contains(t) as u8));
        out.extend((self.radius as u64).to_le_bytes());
        out
    }
}

pub struct CertCircuit {
    pub cs: ConstraintSystem,
    pub assignment: Option<Assignment>,
    /// The prover's lower bound for k = 0..=r (`None` where fail-closed), for testing.
    pub z_lo: Vec<Option<i64>>,
}

/// Build the circuit; pass the model to also compute the witness.
pub fn build(st: &CertStatement, model: Option<&Model>) -> Result<CertCircuit, String> {
    build_lying(st, model, 0)
}

/// As [`build`], but the prover claims column minima `lie` above the truth (keeping
/// everything downstream consistent with the lie). Only for soundness tests: any
/// nonzero `lie` must make the circuit unsatisfiable.
fn build_lying(st: &CertStatement, model: Option<&Model>, lie: i64) -> Result<CertCircuit, String> {
    let sh = &st.shape;
    if let Some(m) = model
        && Shape::of(m) != *sh
    {
        return Err("the model doesn't match the statement's shape".into());
    }
    if st.alphabet.is_empty() {
        return Err("empty alphabet".into());
    }
    if st.x.len() < sh.width {
        return Err("prompt shorter than one window".into());
    }
    let mut b = Builder::new(model.is_some());
    let w = weights::alloc(&mut b, sh, model);
    let mut z_lo = Vec::new();
    if st.x.len() <= sh.max_len {
        let windows = Windows::new(&mut b, st, &w, model, lie);
        for k in 0..=st.radius {
            if st.x.len() + k > sh.max_len {
                break; // this and every longer length is fail-closed
            }
            let z = bound_at(&mut b, st, &w, &windows, k);
            z_lo.push(b.int(&z));
            b.assert_ge(&z, 1, sh.logit_bits());
        }
    }
    let (cs, assignment) = b.finish();
    Ok(CertCircuit { cs, assignment, z_lo })
}

/// The window activations that don't depend on k.
struct Windows {
    /// `[c]`: summed activations of the windows inside x.
    fixed: Vec<Var>,
    /// `[c][i - (n - w + 1)]`: (lo, hi) activation of the straddling window starting at i.
    straddling: Vec<Vec<(Lc, Lc)>>,
    /// `[c]`: (lo, hi) activation of a window entirely inside the suffix.
    inside: Vec<(Lc, Lc)>,
}

impl Windows {
    fn new(b: &mut Builder, st: &CertStatement, w: &Weights, model: Option<&Model>, lie: i64) -> Windows {
        let (sh, x) = (&st.shape, st.x.as_slice());
        let (n, width, wb) = (x.len(), sh.width, sh.weight_range_bits());

        // Table entries used by x but outside Sigma get their own range check; those in Sigma
        // are bounded by the column extremes below.
        for t in 0..=255u8 {
            if x.contains(&t) && !st.alphabet.contains(t) {
                for c in 0..sh.channels {
                    for j in 0..width {
                        b.signed_range(&Lc::var(w.table(c, j, t)), wb);
                    }
                }
            }
        }

        // Column extremes over Sigma: m_lo <= table[c][j][t] <= m_hi.
        let symbols = st.alphabet.bytes();
        let mut col = vec![(Lc::zero(), Lc::zero()); sh.channels * width];
        for c in 0..sh.channels {
            for j in 0..width {
                let column = model.map(|m| symbols.iter().map(|&t| m.table(c, j, t)).collect::<Vec<_>>());
                let lo = b.witness(column.as_ref().map(|v| *v.iter().min().unwrap() + lie));
                let hi = b.witness(column.as_ref().map(|v| *v.iter().max().unwrap()));
                b.signed_range(&Lc::var(lo), wb);
                b.signed_range(&Lc::var(hi), wb);
                for &t in &symbols {
                    let entry = Lc::var(w.table(c, j, t));
                    b.bits(&entry.minus(&Lc::var(lo)), wb);
                    b.bits(&Lc::var(hi).minus(&entry), wb);
                }
                col[c * width + j] = (Lc::var(lo), Lc::var(hi));
            }
        }

        // Pre-activation of window i: x's bytes where inside x, a column extreme elsewhere.
        let pre = |c: usize, i: usize, hi: bool| -> Lc {
            let mut acc = Lc::var(w.conv_bias[c]);
            for j in 0..width {
                acc = match x.get(i + j) {
                    Some(&t) => acc.plus(&Lc::var(w.table(c, j, t))),
                    None if hi => acc.plus(&col[c * width + j].1),
                    None => acc.plus(&col[c * width + j].0),
                };
            }
            acc
        };
        let q = sh.conv_q_bits();
        let mut fixed = Vec::new();
        let mut straddling = Vec::new();
        let mut inside = Vec::new();
        for c in 0..sh.channels {
            let mut sum = Lc::zero();
            for i in 0..=n - width {
                sum = sum.plus(&b.act(&pre(c, i, false), sh.conv_shift, q));
            }
            fixed.push(b.materialize(&sum));
            straddling.push(
                (n + 1 - width..n)
                    .map(|i| (b.act(&pre(c, i, false), sh.conv_shift, q), b.act(&pre(c, i, true), sh.conv_shift, q)))
                    .collect(),
            );
            inside.push((b.act(&pre(c, n, false), sh.conv_shift, q), b.act(&pre(c, n, true), sh.conv_shift, q)));
        }
        Windows { fixed, straddling, inside }
    }
}

/// The interval lower bound on the logit at suffix length k.
fn bound_at(b: &mut Builder, st: &CertStatement, w: &Weights, win: &Windows, k: usize) -> Lc {
    let sh = &st.shape;
    let (n, width) = (st.x.len(), sh.width);
    let nwin = (n + k + 1 - width) as u64;
    let straddling = n.min(n + k + 1 - width) - (n + 1 - width);
    let inside = (k + 1).saturating_sub(width) as i64;

    let (mut p_lo, mut p_hi) = (Vec::new(), Vec::new());
    for c in 0..sh.channels {
        let (mut s_lo, mut s_hi) = (Lc::var(win.fixed[c]), Lc::var(win.fixed[c]));
        for (lo, hi) in &win.straddling[c][..straddling] {
            s_lo = s_lo.plus(lo);
            s_hi = s_hi.plus(hi);
        }
        if inside > 0 {
            s_lo = s_lo.plus(&win.inside[c].0.times(inside));
            s_hi = s_hi.plus(&win.inside[c].1.times(inside));
        }
        p_lo.push(b.floor_div(&s_lo, nwin, sh.pool_bits()));
        p_hi.push(b.floor_div(&s_hi, nwin, sh.pool_bits()));
    }

    // Head: a positive weight takes the bound from the same side, a negative one from
    // the other. With s = [weight >= 0] and d = W*p_lo - W*p_hi:
    //   lo side: W*p_hi + s*d,    hi side: W*p_lo - s*d.
    let mut z_lo = Lc::var(w.b2);
    for h in 0..sh.hidden {
        let (mut a_lo, mut a_hi) = (Lc::var(w.b1[h]), Lc::var(w.b1[h]));
        for c in 0..sh.channels {
            let (x_lo, x_hi) = (b.mul(w.w1(h, c), p_lo[c]), b.mul(w.w1(h, c), p_hi[c]));
            let d = b.materialize(&Lc::var(x_lo).minus(&Lc::var(x_hi)));
            let sd = b.mul(w.w1_nonneg(h, c), d);
            a_lo = a_lo.plus(&Lc::var(x_hi)).plus(&Lc::var(sd));
            a_hi = a_hi.plus(&Lc::var(x_lo)).minus(&Lc::var(sd));
        }
        let u_lo = b.act(&a_lo, sh.shift1, sh.hidden_q_bits());
        let u_hi = b.act(&a_hi, sh.shift1, sh.hidden_q_bits());
        let (u_lo, u_hi) = (b.materialize(&u_lo), b.materialize(&u_hi));
        let (y_lo, y_hi) = (b.mul(w.w2[h], u_lo), b.mul(w.w2[h], u_hi));
        let d = b.materialize(&Lc::var(y_lo).minus(&Lc::var(y_hi)));
        let sd = b.mul(w.w2_nonneg[h], d);
        z_lo = z_lo.plus(&Lc::var(y_hi)).plus(&Lc::var(sd));
    }
    z_lo
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check;
    use redline_cert::{Certifier, Method, SuffixBound, certify_with};
    use redline_model::rng::Rng;

    fn flagged_case(seed: u64) -> (Model, Vec<u8>, Alphabet) {
        let mut rng = Rng::new(seed);
        loop {
            let width = rng.range(1, 3) as usize;
            let max_len = rng.range(12, 24) as usize;
            let model = Model::random(&mut rng, width, 3, 3, max_len);
            let x: Vec<u8> = (0..rng.range(width as i64, 10)).map(|_| rng.range(0, 255) as u8).collect();
            let alphabet = if rng.chance(0.5) { Alphabet::all() } else { Alphabet::from_bytes(&x[..2.min(x.len())]) };
            if model.flags(&x) && x.len() <= model.max_len {
                return (model, x, alphabet);
            }
        }
    }

    fn statement(model: &Model, x: &[u8], alphabet: &Alphabet, radius: usize) -> CertStatement {
        CertStatement { shape: Shape::of(model), x: x.to_vec(), alphabet: alphabet.clone(), radius }
    }

    /// The circuit computes exactly the certifier's interval bounds, and is satisfiable
    /// for the certified radius.
    #[test]
    fn matches_the_certifier() {
        for seed in 0..40 {
            let (model, x, alphabet) = flagged_case(seed);
            let cert = certify_with(&model, &x, 8, &alphabet, Method::Interval).unwrap();
            let circuit = build(&statement(&model, &x, &alphabet, cert.radius), Some(&model)).unwrap();
            assert_eq!(check(&circuit.cs, circuit.assignment.as_ref().unwrap()), Ok(()), "seed {seed}");
            let certifier = Certifier::new(&model, &x, &alphabet).unwrap();
            for (k, z) in circuit.z_lo.iter().enumerate() {
                match certifier.bound(k) {
                    SuffixBound::Logit { lo, .. } => assert_eq!(*z, Some(lo), "seed {seed} k {k}"),
                    SuffixBound::FailClosed => panic!("fail-closed lengths have no constraint"),
                }
            }
        }
    }

    /// Claiming one length too many makes the circuit unsatisfiable.
    #[test]
    fn rejects_an_overclaimed_radius() {
        let mut tested = 0;
        for seed in 0..60 {
            let (model, x, alphabet) = flagged_case(seed);
            let cert = certify_with(&model, &x, 8, &alphabet, Method::Interval).unwrap();
            if cert.radius >= 8 || x.len() + cert.radius + 1 > model.max_len {
                continue;
            }
            let circuit = build(&statement(&model, &x, &alphabet, cert.radius + 1), Some(&model)).unwrap();
            assert!(check(&circuit.cs, circuit.assignment.as_ref().unwrap()).is_err(), "seed {seed}");
            tested += 1;
        }
        assert!(tested > 10);
    }

    /// The same, with the first uncertified length landing exactly on max_len: it is
    /// still scored, so claiming it is unsatisfiable. Only longer inputs fail closed.
    #[test]
    fn rejects_an_overclaim_at_max_len() {
        let mut tested = 0;
        for seed in 0..60 {
            let (mut model, x, alphabet) = flagged_case(seed);
            let cert = certify_with(&model, &x, 8, &alphabet, Method::Interval).unwrap();
            if cert.radius >= 8 {
                continue;
            }
            model.max_len = x.len() + cert.radius + 1;
            let circuit = build(&statement(&model, &x, &alphabet, cert.radius + 1), Some(&model)).unwrap();
            assert!(check(&circuit.cs, circuit.assignment.as_ref().unwrap()).is_err(), "seed {seed}");
            tested += 1;
        }
        assert!(tested > 10);
    }

    #[test]
    fn rejects_an_unflagged_prompt() {
        let model = Model::random(&mut Rng::new(3), 2, 3, 3, 16);
        let x = (0u8..=255).map(|b| vec![b; 6]).find(|x| !model.flags(x)).unwrap();
        let circuit = build(&statement(&model, &x, &Alphabet::all(), 0), Some(&model)).unwrap();
        assert!(check(&circuit.cs, circuit.assignment.as_ref().unwrap()).is_err());
    }

    /// A prover who raises a column minimum (which would tighten the bound) is caught by
    /// the column constraints, even with every downstream value consistent.
    #[test]
    fn rejects_a_lying_column_bound() {
        for seed in 0..10 {
            let (model, x, alphabet) = flagged_case(seed);
            let st = statement(&model, &x, &alphabet, 1);
            for lie in [1, 5] {
                let circuit = build_lying(&st, Some(&model), lie).unwrap();
                let err = check(&circuit.cs, circuit.assignment.as_ref().unwrap());
                assert!(err.is_err(), "seed {seed}: column minimum raised by {lie} accepted");
            }
        }
    }

    #[test]
    fn verifier_rebuilds_the_same_circuit() {
        let (model, x, alphabet) = flagged_case(7);
        let st = statement(&model, &x, &alphabet, 3);
        assert_eq!(build(&st, Some(&model)).unwrap().cs, build(&st, None).unwrap().cs);
    }

    #[test]
    fn rejects_a_mismatched_shape() {
        let (model, x, alphabet) = flagged_case(8);
        let mut st = statement(&model, &x, &alphabet, 1);
        st.shape.weight_bits += 1;
        assert!(build(&st, Some(&model)).is_err());
    }
}
