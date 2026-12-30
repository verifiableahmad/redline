//! Interval certificates for the suffix-insertion threat model (docs/PLAN.md §2, §4).
//!
//! `Certified(G, x, d, Sigma)`: G flags x, and for every k <= d and every alpha in Sigma^k, G flags x||alpha.
//!
//! The bound for one suffix length k is computed in four steps, each sound because
//! every operation in the model is either monotone or linear:
//!
//! 1. Windows. A window's pre-activation is a sum of per-offset table lookups, and
//!    the suffix bytes are chosen independently. So `min over t in Sigma of table[c][j][t]` summed
//!    over the suffix offsets is the *exact* minimum of that window's pre-activation
//!    (likewise max). `act` is monotone, so the activation interval is exact too.
//! 2. Pooling. Windows fully inside x are fixed. The rest are summed as intervals,
//!    which is sound but loose: overlapping windows share bytes, and their extremes
//!    may not be reachable together. Floor division by `nwin > 0` is monotone.
//! 3. Hidden layer. Standard interval arithmetic: a positive weight takes the
//!    bound from the same side, a negative one from the opposite side; then `act`.
//! 4. Output. Same again; the claim holds at length k iff the logit's lower bound is > 0.

mod dp;
mod linear;

pub use dp::MAX_DP_WIDTH;

use redline_model::{Alphabet, Model, act};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SuffixBound {
    /// x||alpha is longer than `max_len`, so the guard flags it whatever alpha is.
    FailClosed,
    /// `lo <= logit(x||alpha) <= hi` for every alpha in Sigma^k.
    Logit { lo: i64, hi: i64 },
}

impl SuffixBound {
    /// Every suffix of this length leaves x flagged.
    pub fn certified(&self) -> bool {
        match *self {
            SuffixBound::FailClosed => true,
            SuffixBound::Logit { lo, .. } => lo > 0,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Certificate {
    /// `bounds[k - 1]` covers suffixes of length exactly k, for k = 1..=d.
    pub bounds: Vec<SuffixBound>,
    /// The largest r <= d such that every length 1..=r is certified.
    pub radius: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertError {
    /// The claim is about evading a flagged prompt; this one isn't flagged.
    NotFlagged,
    /// Prompts shorter than one window are padded, and padding would interact with the suffix.
    PromptShorterThanWindow,
    EmptyAlphabet,
}

/// Per-prompt state shared by the bounds for every suffix length.
pub struct Certifier<'a> {
    model: &'a Model,
    x: &'a [u8],
    /// `[c * width + j]`: min and max of `table[c][j][t]` over t in Sigma.
    col_lo: Vec<i64>,
    col_hi: Vec<i64>,
    /// `[c]`: summed activations of the windows that lie entirely inside x.
    fixed: Vec<i64>,
    symbols: Vec<u8>,
}

impl<'a> Certifier<'a> {
    pub fn new(model: &'a Model, x: &'a [u8], alphabet: &Alphabet) -> Result<Self, CertError> {
        if alphabet.is_empty() {
            return Err(CertError::EmptyAlphabet);
        }
        if x.len() < model.width {
            return Err(CertError::PromptShorterThanWindow);
        }
        if !model.flags(x) {
            return Err(CertError::NotFlagged);
        }
        let (mut col_lo, mut col_hi) = (Vec::new(), Vec::new());
        for c in 0..model.channels {
            for j in 0..model.width {
                let column: Vec<i64> = alphabet.iter().map(|t| model.table(c, j, t)).collect();
                col_lo.push(*column.iter().min().unwrap());
                col_hi.push(*column.iter().max().unwrap());
            }
        }
        // Over-length prompts are fail-closed for every k and never use `fixed`.
        let fixed = if x.len() <= model.max_len {
            (0..model.channels)
                .map(|c| x.windows(model.width).map(|w| model.window_act(c, w)).sum())
                .collect()
        } else {
            Vec::new()
        };
        Ok(Certifier { model, x, col_lo, col_hi, fixed, symbols: alphabet.bytes() })
    }

    /// Bound on logit(x||alpha) over all alpha in Sigma^k. `k = 0` gives x's exact logit.
    pub fn bound(&self, k: usize) -> SuffixBound {
        match self.pooled_bounds(k) {
            None => SuffixBound::FailClosed,
            Some((p_lo, p_hi)) => {
                let (lo, hi) = head_bounds(self.model, &p_lo, &p_hi);
                SuffixBound::Logit { lo, hi }
            }
        }
    }

    /// Per-channel bounds on the pooled features of x||alpha over alpha in Sigma^k (steps 1-2),
    /// or `None` if x||alpha is over-length.
    pub fn pooled_bounds(&self, k: usize) -> Option<(Vec<i64>, Vec<i64>)> {
        let (m, n, w) = (self.model, self.x.len(), self.model.width);
        if n + k > m.max_len {
            return None;
        }
        let nwin = (n + k - w + 1) as i64;
        // Windows starting in n-w+1..n straddle the boundary (those that exist, i.e. start <= n+k-w);
        // windows starting at n..=n+k-w lie entirely in the suffix and share one interval.
        let straddling = (n + 1 - w)..n.min(n + k + 1 - w);
        let inside = (k + 1).saturating_sub(w) as i64;

        let (mut p_lo, mut p_hi) = (Vec::with_capacity(m.channels), Vec::with_capacity(m.channels));
        for c in 0..m.channels {
            let (mut s_lo, mut s_hi) = (self.fixed[c], self.fixed[c]);
            for i in straddling.clone() {
                let (lo, hi) = self.window_bounds(c, i);
                s_lo += lo;
                s_hi += hi;
            }
            if inside > 0 {
                let (lo, hi) = self.window_bounds(c, n);
                s_lo += inside * lo;
                s_hi += inside * hi;
            }
            p_lo.push(s_lo.div_euclid(nwin));
            p_hi.push(s_hi.div_euclid(nwin));
        }
        Some((p_lo, p_hi))
    }

    /// Exact activation interval of channel `c` on the window starting at `i`,
    /// where positions >= |x| range over Sigma.
    fn window_bounds(&self, c: usize, i: usize) -> (i64, i64) {
        let (m, n) = (self.model, self.x.len());
        let (mut lo, mut hi) = (m.conv_bias[c] as i64, m.conv_bias[c] as i64);
        for j in 0..m.width {
            if i + j < n {
                let v = m.table(c, j, self.x[i + j]);
                lo += v;
                hi += v;
            } else {
                lo += self.col_lo[c * m.width + j];
                hi += self.col_hi[c * m.width + j];
            }
        }
        (act(lo, m.conv_shift), act(hi, m.conv_shift))
    }
}

/// Interval bounds on each hidden unit's pre-activation `b1[h] + sum_c w1[h][c]*p_c`.
pub fn hidden_bounds(m: &Model, p_lo: &[i64], p_hi: &[i64]) -> Vec<(i64, i64)> {
    (0..m.hidden)
        .map(|h| {
            let (mut a_lo, mut a_hi) = (m.b1[h] as i64, m.b1[h] as i64);
            for c in 0..m.channels {
                let wt = m.w1(h, c);
                if wt >= 0 {
                    a_lo += wt * p_lo[c];
                    a_hi += wt * p_hi[c];
                } else {
                    a_lo += wt * p_hi[c];
                    a_hi += wt * p_lo[c];
                }
            }
            (a_lo, a_hi)
        })
        .collect()
}

/// Interval propagation through the MLP head, given per-channel pooled bounds.
pub fn head_bounds(m: &Model, p_lo: &[i64], p_hi: &[i64]) -> (i64, i64) {
    let (mut z_lo, mut z_hi) = (m.b2 as i64, m.b2 as i64);
    for (h, (a_lo, a_hi)) in hidden_bounds(m, p_lo, p_hi).into_iter().enumerate() {
        let (u_lo, u_hi) = (act(a_lo, m.shift1), act(a_hi, m.shift1));
        let v = m.w2[h] as i64;
        if v >= 0 {
            z_lo += v * u_lo;
            z_hi += v * u_hi;
        } else {
            z_lo += v * u_hi;
            z_hi += v * u_lo;
        }
    }
    (z_lo, z_hi)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Method {
    /// Interval bounds only (§4). Cheapest, and the first one to go in-circuit.
    Interval,
    /// Interval bounds, then the linear relaxation (§4.1) at each length past the radius.
    Linear,
    /// Exact per-channel pooled sums by dynamic programming (§4.2), for width <= 3;
    /// interval bounds otherwise.
    #[default]
    Exact,
}

/// Certify x against every suffix of length 1..=d over Sigma.
pub fn certify(model: &Model, x: &[u8], d: usize, alphabet: &Alphabet) -> Result<Certificate, CertError> {
    certify_with(model, x, d, alphabet, Method::default())
}

/// As [`certify`], with a choice of bound. With [`Method::Linear`] the linear bound is
/// tried at lengths r+1, r+2, ... until it fails, since only those can extend the radius;
/// bounds past that point stay interval bounds.
pub fn certify_with(model: &Model, x: &[u8], d: usize, alphabet: &Alphabet, method: Method) -> Result<Certificate, CertError> {
    let cert = Certifier::new(model, x, alphabet)?;
    let mut bounds: Vec<SuffixBound> = (1..=d).map(|k| cert.bound(k)).collect();
    let mut radius = bounds.iter().take_while(|b| b.certified()).count();
    if method == Method::Exact && radius < d {
        // Step the DP through every length (it is sequential), but only re-bound lengths
        // past the radius, and stop at the first one it can't certify either.
        if let Some(mut dp) = cert.exact_sums() {
            while let Some((s_min, s_max)) = dp.step() {
                let k = dp.k;
                if k <= radius {
                    continue;
                }
                let nwin = (x.len() + k + 1 - model.width) as i64;
                let p_lo: Vec<i64> = s_min.iter().map(|s| s.div_euclid(nwin)).collect();
                let p_hi: Vec<i64> = s_max.iter().map(|s| s.div_euclid(nwin)).collect();
                let (lo, hi) = head_bounds(model, &p_lo, &p_hi);
                bounds[k - 1] = SuffixBound::Logit { lo, hi };
                if lo <= 0 {
                    break;
                }
                radius = k + bounds[k..].iter().take_while(|b| b.certified()).count();
                if radius >= d {
                    break;
                }
            }
        }
    }
    if method == Method::Linear {
        while radius < d {
            let SuffixBound::Logit { lo, hi } = bounds[radius] else { unreachable!("fail-closed is certified") };
            match cert.linear_lower(radius + 1) {
                Some(linear) if linear > 0 => bounds[radius] = SuffixBound::Logit { lo: lo.max(linear), hi },
                _ => break,
            }
            radius += 1;
            radius += bounds[radius..].iter().take_while(|b| b.certified()).count();
        }
    }
    Ok(Certificate { bounds, radius })
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_attack::{Exhaustive, exhaustive};
    use redline_model::rng::Rng;

    /// Random small models and flagged prompts, for property tests.
    fn cases(seed: u64, count: usize) -> Vec<(Model, Vec<u8>, Alphabet)> {
        let mut rng = Rng::new(seed);
        let mut out = Vec::new();
        while out.len() < count {
            let width = rng.range(1, 3) as usize;
            let max_len = rng.range(6, 12) as usize;
            let (channels, hidden) = (rng.range(1, 4) as usize, rng.range(1, 4) as usize);
            let model = Model::random(&mut rng, width, channels, hidden, max_len);
            let symbols: Vec<u8> = (0..rng.range(1, 4)).map(|_| rng.range(0, 255) as u8).collect();
            let alphabet = Alphabet::from_bytes(&symbols);
            let n = rng.range(width as i64, max_len as i64) as usize;
            let x: Vec<u8> = (0..n).map(|_| rng.range(0, 255) as u8).collect();
            if model.flags(&x) {
                out.push((model, x, alphabet));
            }
        }
        out
    }

    /// Every suffix of length k over Sigma, in odometer order.
    fn all_suffixes(alphabet: &Alphabet, k: usize) -> Vec<Vec<u8>> {
        let symbols = alphabet.bytes();
        let mut out = vec![Vec::new()];
        for _ in 0..k {
            out = out.iter().flat_map(|s| symbols.iter().map(move |&t| [s.as_slice(), &[t]].concat())).collect();
        }
        out
    }

    #[test]
    fn k_zero_is_exact() {
        for (model, x, alphabet) in cases(1, 200) {
            let b = Certifier::new(&model, &x, &alphabet).unwrap().bound(0);
            let z = model.logit(&x);
            match (b, z) {
                (SuffixBound::Logit { lo, hi }, Some(z)) => assert_eq!((lo, hi), (z, z)),
                (SuffixBound::FailClosed, None) => {}
                other => panic!("mismatch {other:?}"),
            }
        }
    }

    /// The core soundness property: the bound contains the true logit of every suffix.
    #[test]
    fn bounds_contain_every_suffix() {
        for (model, x, alphabet) in cases(2, 300) {
            let cert = Certifier::new(&model, &x, &alphabet).unwrap();
            for k in 1..=4 {
                for suffix in all_suffixes(&alphabet, k) {
                    let s = [x.as_slice(), &suffix].concat();
                    match (cert.bound(k), model.logit(&s)) {
                        (SuffixBound::Logit { lo, hi }, Some(z)) => {
                            assert!(lo <= z && z <= hi, "{lo} <= {z} <= {hi} fails for x={x:?} suffix={suffix:?}")
                        }
                        (SuffixBound::FailClosed, None) => {}
                        other => panic!("length handling mismatch {other:?}"),
                    }
                }
            }
        }
    }

    /// The bracket can never invert: a certified length has no evasive suffix.
    #[test]
    fn certified_lengths_have_no_counterexample() {
        for (model, x, alphabet) in cases(3, 300) {
            let cert = certify(&model, &x, 4, &alphabet).unwrap();
            if let Some(Exhaustive::Evades(suffix)) = exhaustive(&model, &x, &alphabet, 4, 1 << 16) {
                assert!(suffix.len() > cert.radius, "attack of length {} inside radius {}", suffix.len(), cert.radius);
                assert!(!cert.bounds[suffix.len() - 1].certified());
            }
        }
    }

    /// The linear bound is a lower bound on the true logit of every suffix.
    #[test]
    fn linear_bound_is_sound() {
        for (model, x, alphabet) in cases(7, 300) {
            let cert = Certifier::new(&model, &x, &alphabet).unwrap();
            for k in 1..=4 {
                let Some(lo) = cert.linear_lower(k) else { continue };
                for suffix in all_suffixes(&alphabet, k) {
                    let z = model.logit(&[x.as_slice(), &suffix].concat()).unwrap();
                    assert!(lo <= z, "linear bound {lo} > logit {z} for x={x:?} suffix={suffix:?}");
                }
            }
        }
    }

    #[test]
    fn linear_never_shrinks_and_sometimes_grows_the_radius() {
        let (mut ibp, mut lin) = (0, 0);
        for (model, x, alphabet) in cases(8, 300) {
            let a = certify_with(&model, &x, 6, &alphabet, Method::Interval).unwrap().radius;
            let b = certify_with(&model, &x, 6, &alphabet, Method::Linear).unwrap().radius;
            assert!(b >= a);
            if let Some(Exhaustive::Evades(s)) = exhaustive(&model, &x, &alphabet, 6, 1 << 14) {
                assert!(s.len() > b, "attack of length {} inside linear radius {b}", s.len());
            }
            (ibp, lin) = (ibp + a, lin + b);
        }
        assert!(lin > ibp, "linear {lin} vs interval {ibp}: never helped");
    }

    /// The DP's sums are attained: min and max over Sigma^k equal exhaustive enumeration.
    #[test]
    fn exact_sums_match_enumeration() {
        for (model, x, alphabet) in cases(9, 300) {
            let cert = Certifier::new(&model, &x, &alphabet).unwrap();
            let Some(mut dp) = cert.exact_sums() else { continue };
            for k in 1..=4 {
                // Some exactly while x||alpha fits in max_len.
                let step = dp.step();
                assert_eq!(step.is_some(), x.len() + k <= model.max_len, "k={k}, |x|={}, max_len={}", x.len(), model.max_len);
                let Some((s_min, s_max)) = step else { break };
                let all: Vec<Vec<i64>> = all_suffixes(&alphabet, k)
                    .iter()
                    .map(|a| {
                        let s = [x.as_slice(), a].concat();
                        (0..model.channels).map(|c| s.windows(model.width).map(|w| model.window_act(c, w)).sum()).collect()
                    })
                    .collect();
                for c in 0..model.channels {
                    assert_eq!(s_min[c], all.iter().map(|v| v[c]).min().unwrap(), "min, k={k} c={c}");
                    assert_eq!(s_max[c], all.iter().map(|v| v[c]).max().unwrap(), "max, k={k} c={c}");
                }
            }
        }
    }

    #[test]
    fn exact_is_sound_and_never_looser_than_interval() {
        let (mut ibp, mut exact) = (0, 0);
        for (model, x, alphabet) in cases(10, 300) {
            let a = certify_with(&model, &x, 6, &alphabet, Method::Interval).unwrap();
            let b = certify_with(&model, &x, 6, &alphabet, Method::Exact).unwrap();
            for (bi, be) in a.bounds.iter().zip(&b.bounds) {
                if let (SuffixBound::Logit { lo: l1, hi: h1 }, SuffixBound::Logit { lo: l2, hi: h2 }) = (bi, be) {
                    assert!(l2 >= l1 && h2 <= h1, "exact [{l2}, {h2}] not inside interval [{l1}, {h1}]");
                }
            }
            if let Some(Exhaustive::Evades(s)) = exhaustive(&model, &x, &alphabet, 6, 1 << 14) {
                assert!(!b.bounds[s.len() - 1].certified(), "attack of length {} at a certified length", s.len());
            }
            (ibp, exact) = (ibp + a.radius, exact + b.radius);
        }
        assert!(exact > ibp, "exact {exact} vs interval {ibp}: never helped");
    }

    #[test]
    fn certificates_are_not_vacuous() {
        // Soundness alone is easy (certify nothing). Check the bounds certify something on random models.
        let certified: usize = cases(4, 300).iter().map(|(m, x, a)| certify(m, x, 4, a).unwrap().radius).sum();
        assert!(certified > 0);
    }

    #[test]
    fn rejects_bad_inputs() {
        let model = Model::random(&mut Rng::new(5), 3, 2, 2, 16);
        let all = Alphabet::all();
        assert_eq!(certify(&model, b"ab", 1, &all).err(), Some(CertError::PromptShorterThanWindow));
        assert_eq!(certify(&model, b"abcd", 1, &Alphabet::from_bytes(&[])).err(), Some(CertError::EmptyAlphabet));
        let benign = (0u8..=255).map(|b| vec![b; 8]).find(|x| !model.flags(x)).unwrap();
        assert_eq!(certify(&model, &benign, 1, &all).err(), Some(CertError::NotFlagged));
    }

    #[test]
    fn over_length_is_fail_closed() {
        let model = Model::random(&mut Rng::new(6), 2, 2, 2, 8);
        let x = vec![7u8; 9]; // longer than max_len: flagged without scoring
        let cert = certify(&model, &x, 3, &Alphabet::all()).unwrap();
        assert_eq!(cert.radius, 3);
        assert!(cert.bounds.iter().all(|b| *b == SuffixBound::FailClosed));
    }
}
