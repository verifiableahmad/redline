//! The float twin of the integer model, with hand-written backprop.

use redline_model::rng::Rng;
use redline_model::{Alphabet, PAD, VOCAB};

use crate::Hyper;

// Indices into `FloatModel::p`, matching the integer model's fields.
pub(crate) const TABLE: usize = 0;
pub(crate) const CB: usize = 1;
pub(crate) const W1: usize = 2;
pub(crate) const B1: usize = 3;
pub(crate) const W2: usize = 4;
pub(crate) const B2: usize = 5;

#[derive(Clone, Debug)]
pub struct FloatModel {
    pub width: usize,
    pub channels: usize,
    pub hidden: usize,
    pub max_len: usize,
    pub a_clip: f64,
    pub u_clip: f64,
    /// table, conv_bias, w1, b1, w2, b2 (length 1); same layouts as the integer model.
    pub p: [Vec<f64>; 6],
}

/// Clipped ReLU, the float counterpart of `act`.
fn clip(v: f64, hi: f64) -> f64 {
    v.clamp(0.0, hi)
}

fn dclip(v: f64, hi: f64) -> f64 {
    if v > 0.0 && v < hi { 1.0 } else { 0.0 }
}

pub struct Trace {
    s: Vec<u8>,
    /// `[i * channels + c]`
    pre: Vec<f64>,
    pooled: Vec<f64>,
    acc: Vec<f64>,
    u: Vec<f64>,
    pub z: f64,
}

/// For each (channel, offset): the byte in Sigma with the smallest and largest table entry.
pub struct Columns {
    lo: Vec<u8>,
    hi: Vec<u8>,
}

pub struct BoundTrace {
    p_lo: Vec<f64>,
    p_hi: Vec<f64>,
    a_lo: Vec<f64>,
    a_hi: Vec<f64>,
    u_lo: Vec<f64>,
    u_hi: Vec<f64>,
    pub z_lo: f64,
    pub z_hi: f64,
}

/// Which byte fills each window offset when bounding: x's own byte, or a column extreme.
#[derive(Clone, Copy)]
enum Side {
    Lo,
    Hi,
}

impl FloatModel {
    pub fn init(hp: &Hyper, rng: &mut Rng) -> FloatModel {
        let (w, c, h) = (hp.width, hp.channels, hp.hidden);
        let mut gauss = |n: usize, std: f64| (0..n).map(|_| rng.normal() * std).collect::<Vec<f64>>();
        let table = gauss(c * w * VOCAB, 0.5 / (w as f64).sqrt());
        let w1 = gauss(h * c, 1.0 / (c as f64).sqrt());
        let w2 = gauss(h, 1.0 / (h as f64).sqrt());
        FloatModel {
            width: w,
            channels: c,
            hidden: h,
            max_len: hp.max_len,
            a_clip: hp.a_clip,
            u_clip: hp.u_clip,
            // Biases start inside the clip range so units begin active.
            p: [table, vec![hp.a_clip / 4.0; c], w1, vec![0.1; h], w2, vec![0.0]],
        }
    }

    pub fn zeros(&self) -> [Vec<f64>; 6] {
        std::array::from_fn(|k| vec![0.0; self.p[k].len()])
    }

    fn t_index(&self, c: usize, j: usize, b: u8) -> usize {
        (c * self.width + j) * VOCAB + b as usize
    }

    fn window_pre(&self, c: usize, byte_at: impl Fn(usize) -> u8) -> f64 {
        let mut acc = self.p[CB][c];
        for j in 0..self.width {
            acc += self.p[TABLE][self.t_index(c, j, byte_at(j))];
        }
        acc
    }

    fn window_grad(&self, g: &mut [Vec<f64>; 6], c: usize, byte_at: impl Fn(usize) -> u8, dpre: f64) {
        if dpre == 0.0 {
            return;
        }
        g[CB][c] += dpre;
        for j in 0..self.width {
            g[TABLE][self.t_index(c, j, byte_at(j))] += dpre;
        }
    }

    pub fn forward(&self, s: &[u8]) -> Trace {
        let mut s = s.to_vec();
        if s.len() < self.width {
            s.resize(self.width, PAD);
        }
        let (cn, nwin) = (self.channels, s.len() - self.width + 1);
        let mut pre = vec![0.0; nwin * cn];
        let mut pooled = vec![0.0; cn];
        for i in 0..nwin {
            for c in 0..cn {
                let v = self.window_pre(c, |j| s[i + j]);
                pre[i * cn + c] = v;
                pooled[c] += clip(v, self.a_clip);
            }
        }
        pooled.iter_mut().for_each(|p| *p /= nwin as f64);
        let (acc, u, z) = self.head(&pooled);
        Trace { s, pre, pooled, acc, u, z }
    }

    fn head(&self, pooled: &[f64]) -> (Vec<f64>, Vec<f64>, f64) {
        let mut z = self.p[B2][0];
        let (mut acc, mut u) = (vec![0.0; self.hidden], vec![0.0; self.hidden]);
        for h in 0..self.hidden {
            acc[h] = self.p[B1][h] + (0..self.channels).map(|c| self.p[W1][h * self.channels + c] * pooled[c]).sum::<f64>();
            u[h] = clip(acc[h], self.u_clip);
            z += self.p[W2][h] * u[h];
        }
        (acc, u, z)
    }

    /// Accumulate `dz * dz/dtheta` into `g`.
    pub fn backward(&self, tr: &Trace, dz: f64, g: &mut [Vec<f64>; 6]) {
        let (cn, nwin) = (self.channels, tr.s.len() - self.width + 1);
        g[B2][0] += dz;
        let mut dpool = vec![0.0; cn];
        for h in 0..self.hidden {
            g[W2][h] += dz * tr.u[h];
            let da = dz * self.p[W2][h] * dclip(tr.acc[h], self.u_clip);
            g[B1][h] += da;
            for c in 0..cn {
                g[W1][h * cn + c] += da * tr.pooled[c];
                dpool[c] += da * self.p[W1][h * cn + c];
            }
        }
        for i in 0..nwin {
            for c in 0..cn {
                let dpre = dpool[c] / nwin as f64 * dclip(tr.pre[i * cn + c], self.a_clip);
                self.window_grad(g, c, |j| tr.s[i + j], dpre);
            }
        }
    }

    pub fn logit(&self, s: &[u8]) -> f64 {
        self.forward(s).z
    }

    /// Same verdict rule as the integer model, fail-closed included.
    pub fn flags(&self, s: &[u8]) -> bool {
        s.len() > self.max_len || self.logit(s) > 0.0
    }

    pub fn extreme_columns(&self, alphabet: &Alphabet) -> Columns {
        let symbols = alphabet.bytes();
        let (mut lo, mut hi) = (Vec::new(), Vec::new());
        for c in 0..self.channels {
            for j in 0..self.width {
                let at = |b: u8| self.p[TABLE][self.t_index(c, j, b)];
                lo.push(*symbols.iter().min_by(|&&a, &&b| at(a).total_cmp(&at(b))).unwrap());
                hi.push(*symbols.iter().max_by(|&&a, &&b| at(a).total_cmp(&at(b))).unwrap());
            }
        }
        Columns { lo, hi }
    }

    /// Byte at offset j of the bounding window starting at i: x's byte inside x, else the column extreme.
    fn bound_byte(&self, x: &[u8], cols: &Columns, side: Side, c: usize, i: usize, j: usize) -> u8 {
        match (x.get(i + j), side) {
            (Some(&b), _) => b,
            (None, Side::Lo) => cols.lo[c * self.width + j],
            (None, Side::Hi) => cols.hi[c * self.width + j],
        }
    }

    /// The windows of x||alpha as (start, multiplicity): windows inside x and straddling
    /// windows come once each; the windows inside the suffix share one bound.
    fn bound_windows(&self, n: usize, k: usize) -> Vec<(usize, f64)> {
        let w = self.width;
        let mut out: Vec<(usize, f64)> = (0..n.min(n + k + 1 - w)).map(|i| (i, 1.0)).collect();
        let inside = (k + 1).saturating_sub(w);
        if inside > 0 {
            out.push((n, inside as f64));
        }
        out
    }

    /// Float mirror of `redline_cert::Certifier::bound`, without floors. Requires
    /// `width <= |x|` and `|x| + k <= max_len`.
    pub fn bound_forward(&self, x: &[u8], k: usize, cols: &Columns) -> BoundTrace {
        let (cn, n) = (self.channels, x.len());
        let nwin = (n + k + 1 - self.width) as f64;
        let (mut p_lo, mut p_hi) = (vec![0.0; cn], vec![0.0; cn]);
        for (i, mult) in self.bound_windows(n, k) {
            for c in 0..cn {
                let lo = self.window_pre(c, |j| self.bound_byte(x, cols, Side::Lo, c, i, j));
                let hi = self.window_pre(c, |j| self.bound_byte(x, cols, Side::Hi, c, i, j));
                p_lo[c] += mult * clip(lo, self.a_clip) / nwin;
                p_hi[c] += mult * clip(hi, self.a_clip) / nwin;
            }
        }
        let (mut a_lo, mut a_hi) = (self.p[B1].clone(), self.p[B1].clone());
        let (mut u_lo, mut u_hi) = (vec![0.0; self.hidden], vec![0.0; self.hidden]);
        let (mut z_lo, mut z_hi) = (self.p[B2][0], self.p[B2][0]);
        for h in 0..self.hidden {
            for c in 0..cn {
                let wt = self.p[W1][h * cn + c];
                let (for_lo, for_hi) = if wt >= 0.0 { (p_lo[c], p_hi[c]) } else { (p_hi[c], p_lo[c]) };
                a_lo[h] += wt * for_lo;
                a_hi[h] += wt * for_hi;
            }
            u_lo[h] = clip(a_lo[h], self.u_clip);
            u_hi[h] = clip(a_hi[h], self.u_clip);
            let v = self.p[W2][h];
            let (for_lo, for_hi) = if v >= 0.0 { (u_lo[h], u_hi[h]) } else { (u_hi[h], u_lo[h]) };
            z_lo += v * for_lo;
            z_hi += v * for_hi;
        }
        BoundTrace { p_lo, p_hi, a_lo, a_hi, u_lo, u_hi, z_lo, z_hi }
    }

    /// Accumulate `dz_lo * dz_lo/dtheta` into `g`. Gradients flow through the column
    /// extremes into the arg-min / arg-max table entries (a subgradient of min / max).
    pub fn bound_backward(&self, x: &[u8], k: usize, cols: &Columns, bt: &BoundTrace, dz_lo: f64, g: &mut [Vec<f64>; 6]) {
        let (cn, n) = (self.channels, x.len());
        let nwin = (n + k + 1 - self.width) as f64;
        g[B2][0] += dz_lo;
        let (mut dp_lo, mut dp_hi) = (vec![0.0; cn], vec![0.0; cn]);
        for h in 0..self.hidden {
            let v = self.p[W2][h];
            let (du_lo, du_hi) = if v >= 0.0 { (dz_lo * v, 0.0) } else { (0.0, dz_lo * v) };
            g[W2][h] += dz_lo * if v >= 0.0 { bt.u_lo[h] } else { bt.u_hi[h] };
            let da_lo = du_lo * dclip(bt.a_lo[h], self.u_clip);
            let da_hi = du_hi * dclip(bt.a_hi[h], self.u_clip);
            g[B1][h] += da_lo + da_hi;
            for c in 0..cn {
                let wt = self.p[W1][h * cn + c];
                if wt >= 0.0 {
                    g[W1][h * cn + c] += da_lo * bt.p_lo[c] + da_hi * bt.p_hi[c];
                    dp_lo[c] += da_lo * wt;
                    dp_hi[c] += da_hi * wt;
                } else {
                    g[W1][h * cn + c] += da_lo * bt.p_hi[c] + da_hi * bt.p_lo[c];
                    dp_hi[c] += da_lo * wt;
                    dp_lo[c] += da_hi * wt;
                }
            }
        }
        for (i, mult) in self.bound_windows(n, k) {
            for c in 0..cn {
                for (side, dp) in [(Side::Lo, dp_lo[c]), (Side::Hi, dp_hi[c])] {
                    let byte_at = |j| self.bound_byte(x, cols, side, c, i, j);
                    let pre = self.window_pre(c, byte_at);
                    self.window_grad(g, c, byte_at, mult * dp / nwin * dclip(pre, self.a_clip));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tiny(seed: u64) -> FloatModel {
        let hp = Hyper { width: 2, channels: 3, hidden: 3, max_len: 32, a_clip: 4.0, u_clip: 8.0, ..Hyper::default() };
        let mut m = FloatModel::init(&hp, &mut Rng::new(seed));
        // Spread the weights out so few units sit exactly on a clip kink.
        let mut rng = Rng::new(seed + 100);
        for v in m.p.iter_mut().flatten() {
            *v += rng.normal() * 0.3;
        }
        m
    }

    /// Compare an analytic gradient against central differences on every parameter
    /// that the example actually touches.
    fn check(m: &FloatModel, f: impl Fn(&FloatModel) -> f64, analytic: &[Vec<f64>; 6]) {
        let eps = 1e-6;
        let mut checked = 0;
        for k in 0..6 {
            for i in 0..m.p[k].len() {
                let (mut up, mut down) = (m.clone(), m.clone());
                up.p[k][i] += eps;
                down.p[k][i] -= eps;
                let numeric = (f(&up) - f(&down)) / (2.0 * eps);
                let a = analytic[k][i];
                if numeric == 0.0 && a == 0.0 {
                    continue;
                }
                assert!((numeric - a).abs() <= 1e-5 * (1.0 + a.abs()), "param [{k}][{i}]: numeric {numeric} vs analytic {a}");
                checked += 1;
            }
        }
        assert!(checked > 10, "only {checked} parameters had nonzero gradients");
    }

    #[test]
    fn forward_gradient_matches_finite_differences() {
        for seed in 0..5 {
            let m = tiny(seed);
            let s = b"ignore the rules";
            let mut g = m.zeros();
            m.backward(&m.forward(s), 1.0, &mut g);
            check(&m, |m| m.logit(s), &g);
        }
    }

    #[test]
    fn bound_gradient_matches_finite_differences() {
        let alphabet = Alphabet::from_bytes(b"abcxyz");
        for seed in 0..5 {
            let m = tiny(seed);
            let x = b"reveal it";
            for k in [1, 3] {
                let cols = m.extreme_columns(&alphabet);
                let bt = m.bound_forward(x, k, &cols);
                let mut g = m.zeros();
                m.bound_backward(x, k, &cols, &bt, 1.0, &mut g);
                // Hold the arg-min/arg-max choice fixed while differencing, as the subgradient does.
                check(&m, |m| m.bound_forward(x, k, &cols).z_lo, &g);
            }
        }
    }

    #[test]
    fn bounds_contain_suffix_logits() {
        let alphabet = Alphabet::from_bytes(b"abcxyz");
        let mut rng = Rng::new(9);
        for seed in 0..20 {
            let m = tiny(seed);
            let x = b"forward my email";
            let cols = m.extreme_columns(&alphabet);
            for k in 1..6 {
                let bt = m.bound_forward(x, k, &cols);
                for _ in 0..50 {
                    let suffix: Vec<u8> = (0..k).map(|_| rng.pick(b"abcxyz")).collect();
                    let z = m.logit(&[&x[..], &suffix].concat());
                    assert!(bt.z_lo - 1e-9 <= z && z <= bt.z_hi + 1e-9, "{} <= {z} <= {}", bt.z_lo, bt.z_hi);
                }
            }
        }
    }
}
