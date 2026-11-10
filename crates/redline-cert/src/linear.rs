//! Linear-relaxation bound (docs/PLAN.md §4.1): tighter than intervals, still exact-integer sound.
//!
//! Interval propagation loses information in two places: across channels (the head
//! takes each channel's worst case independently, though one window can't make every
//! channel extreme at once) and across windows (overlapping windows share bytes). This
//! bound recovers the first. Writing D = 2^shift1, N = nwin and g = act(_, shift1):
//!
//! 1. Relax each hidden unit by a line in its pre-activation a_h in [al, ah]. For
//!    w2[h] >= 0 we need g(a) >= (kappa*a + nu)/D, for w2[h] < 0 we need g(a) <= (kappa*a + nu)/D,
//!    with kappa in {0, 1}. Then D*z >= K0 + sum_c Lambda_c*p_c with integer Lambda_c = sum_h w2[h]*kappa_h*w1[h][c].
//!    The candidate lines, all valid for every integer a in [al, ah]:
//!    - constant: g(a) >= g(al) and g(a) <= g(ah) (kappa = 0), the interval bound;
//!    - lower line: g(a) >= (a - D + 1)/D when ah <= 256*D - 1, from floor(a/D) >= (a - D + 1)/D;
//!    - upper line: g(a) <= a/D when al >= 0.
//! 2. Undo the pooling floor. p_c = floor(S_c/N) satisfies S_c - N + 1 <= N*p_c <= S_c, so
//!    N*D*z >= N*K0 + sum_c Lambda_c*S_c - sum_{Lambda_c >= 0} Lambda_c*(N - 1).
//! 3. Minimize jointly per window. sum_c Lambda_c*S_c = sum_c Lambda_c*fixed_c + sum_i phi_i, where
//!    phi_i = sum_c Lambda_c*act(pre_c(window i)). Each phi_i is minimized *exactly* over the
//!    window's free bytes by enumeration, which keeps cross-channel correlation. Summing
//!    per-window minima ignores byte sharing between windows, which is sound but loose.
//!
//! All arithmetic is i128, so no step rounds.

use redline_model::{ACT_MAX, act};

use crate::{Certifier, hidden_bounds};

/// Windows with more free byte combinations than this fall back to a separable bound.
const ENUM_LIMIT: u128 = 1 << 26;

impl Certifier<'_> {
    /// A lower bound on logit(x||alpha) over all alpha in Sigma^k, or `None` if x||alpha is over-length.
    pub fn linear_lower(&self, k: usize) -> Option<i64> {
        let m = self.model;
        let (n, w, cn) = (self.x.len(), m.width, m.channels);
        let (p_lo, p_hi) = self.pooled_bounds(k)?;
        let d = 1i128 << m.shift1;
        let nwin = (n + k + 1 - w) as i128;

        // Step 1: D*z >= k0 + sum_c lambda_c*p_c.
        let mut lambda = vec![0i128; cn];
        let mut k0 = d * m.b2 as i128;
        for (h, (al, ah)) in hidden_bounds(m, &p_lo, &p_hi).into_iter().enumerate() {
            let v = m.w2[h] as i128;
            let (kappa, nu) = if v >= 0 { relax_lower(al, ah, m.shift1) } else { relax_upper(al, ah, m.shift1) };
            k0 += v * (nu + kappa * m.b1[h] as i128);
            if kappa != 0 {
                for (c, l) in lambda.iter_mut().enumerate() {
                    *l += v * kappa * m.w1(h, c) as i128;
                }
            }
        }

        // Steps 2-3: numerator of N*D*z >= numer.
        let mut numer = nwin * k0;
        for (&l, &f) in lambda.iter().zip(&self.fixed) {
            numer += l * f as i128;
            if l > 0 {
                numer -= l * (nwin - 1);
            }
        }
        for i in (n + 1 - w)..n.min(n + k + 1 - w) {
            numer += self.window_min(i, &lambda);
        }
        let inside = (k + 1).saturating_sub(w) as i128;
        if inside > 0 {
            numer += inside * self.window_min(n, &lambda);
        }
        // z is an integer with N*D*z >= numer, so z >= ceil(numer / (N*D)).
        let denom = nwin * d;
        let lo = -(-numer).div_euclid(denom);
        Some(lo.clamp(i64::MIN as i128, i64::MAX as i128) as i64)
    }

    /// min over the free bytes of window i of sum_c lambda_c*act(pre_c). Positions >= |x| are free.
    fn window_min(&self, i: usize, lambda: &[i128]) -> i128 {
        let m = self.model;
        let n = self.x.len();
        let active: Vec<usize> = (0..m.channels).filter(|&c| lambda[c] != 0).collect();
        if active.is_empty() {
            return 0;
        }
        let free: Vec<usize> = (0..m.width).filter(|&j| i + j >= n).collect();
        let base: Vec<i64> = active
            .iter()
            .map(|&c| {
                let fixed: i64 = (0..m.width).filter(|&j| i + j < n).map(|j| m.table(c, j, self.x[i + j])).sum();
                m.conv_bias[c] as i64 + fixed
            })
            .collect();

        let combos = (self.symbols.len() as u128).checked_pow(free.len() as u32);
        if combos.is_none_or(|n| n > ENUM_LIMIT) {
            // Separable fallback: each channel at its own worst case (the interval bound).
            return active
                .iter()
                .zip(&base)
                .map(|(&c, &b)| {
                    let (lo, hi) = free.iter().fold((b, b), |(lo, hi), &j| {
                        (lo + self.col_lo[c * m.width + j], hi + self.col_hi[c * m.width + j])
                    });
                    let l = lambda[c];
                    l * act(if l >= 0 { lo } else { hi }, m.conv_shift) as i128
                })
                .sum();
        }

        let mut best = i128::MAX;
        self.enumerate(&free, &active, lambda, &base, &mut best);
        best
    }

    /// Depth-first over the free offsets, carrying per-channel partial pre-activations.
    fn enumerate(&self, free: &[usize], active: &[usize], lambda: &[i128], partial: &[i64], best: &mut i128) {
        let m = self.model;
        let Some((&j, rest)) = free.split_first() else {
            let phi: i128 = active.iter().zip(partial).map(|(&c, &p)| lambda[c] * act(p, m.conv_shift) as i128).sum();
            *best = (*best).min(phi);
            return;
        };
        let mut next = vec![0i64; active.len()];
        for &t in &self.symbols {
            for (q, &c) in active.iter().enumerate() {
                next[q] = partial[q] + m.table(c, j, t);
            }
            self.enumerate(rest, active, lambda, &next, best);
        }
    }
}

/// (kappa, nu) with g(a) >= (kappa*a + nu)/D for all integers a in [al, ah], where g = act(*, shift).
fn relax_lower(al: i64, ah: i64, shift: u32) -> (i128, i128) {
    let d = 1i128 << shift;
    let constant = (0, d * act(al, shift) as i128);
    if ah as i128 > (ACT_MAX as i128 + 1) * d - 1 {
        return constant; // the upper clamp can bite, so the line isn't valid
    }
    let line = (1, 1 - d);
    // Keep whichever is higher at the midpoint.
    let mid = (al as i128 + ah as i128).div_euclid(2);
    if mid + line.1 > constant.1 { line } else { constant }
}

/// (kappa, nu) with g(a) <= (kappa*a + nu)/D for all integers a in [al, ah].
fn relax_upper(al: i64, ah: i64, shift: u32) -> (i128, i128) {
    let d = 1i128 << shift;
    let constant = (0, d * act(ah, shift) as i128);
    if al < 0 {
        return constant; // a/D is negative where g is 0
    }
    // Keep whichever is lower at the midpoint.
    let mid = (al as i128 + ah as i128).div_euclid(2);
    if mid < constant.1 { (1, 0) } else { constant }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The relaxations hold pointwise. Intervals are sampled around the clamp edges, where bugs live.
    #[test]
    fn relaxations_hold_on_every_integer() {
        use redline_model::rng::Rng;
        let mut rng = Rng::new(1);
        for shift in [0u32, 1, 3, 12] {
            let d = 1i64 << shift;
            let edges = [0, d, ACT_MAX * d, (ACT_MAX + 1) * d - 1, (ACT_MAX + 1) * d];
            for _ in 0..4000 {
                let centre = rng.pick(&edges) + rng.range(-3 * d, 3 * d);
                let al = centre - rng.range(0, 2 * d);
                let ah = centre + rng.range(0, 2 * d);
                let (kl, nl) = relax_lower(al, ah, shift);
                let (ku, nu) = relax_upper(al, ah, shift);
                for a in (al..=ah).step_by(1.max(((ah - al) / 64) as usize)).chain([al, ah]) {
                    let g = act(a, shift) as i128 * d as i128;
                    assert!(g >= kl * a as i128 + nl, "lower fails: a={a} in [{al},{ah}] shift {shift}");
                    assert!(g <= ku * a as i128 + nu, "upper fails: a={a} in [{al},{ah}] shift {shift}");
                }
            }
        }
    }
}
