//! DP-guided starting points for the search (docs/PLAN.md §5.1).
//!
//! Greedy coordinate descent changes one byte at a time, so it misses suffixes whose
//! bytes only help together. Here the head is linearized around the current suffix,
//! giving weights g_c = dz/dS_c of the surrogate. Then the suffix minimizing
//! sum_c g_c*S_c is found *exactly*, by dynamic programming over the window chain (the
//! same chain as the certifier's DP), restricted to the bytes that look most useful.
//! The result is only a starting point: descent and the exact logit decide.

use redline_model::{ACT_MAX, Model, VOCAB, act};

/// Bytes the DP considers; it's quadratic in this for width 3.
const CANDIDATES: usize = 48;

/// dz/dS_c of the floor-free surrogate at pooled sums `sums` (up to a positive factor).
/// If every hidden unit is clipped, pretend all are active so the direction is useful.
pub fn sum_gradient(m: &Model, sums: &[f64], nwin: f64) -> Vec<f64> {
    let scale = (1u64 << m.shift1) as f64;
    let grad = |all_active: bool| -> Vec<f64> {
        let mut g = vec![0.0; m.channels];
        for h in 0..m.hidden {
            let acc = m.b1[h] as f64 + (0..m.channels).map(|c| m.w1(h, c) as f64 * sums[c] / nwin).sum::<f64>();
            let u = acc / scale;
            if all_active || (u > 0.0 && u < ACT_MAX as f64) {
                for (c, gc) in g.iter_mut().enumerate() {
                    *gc += m.w2[h] as f64 * m.w1(h, c) as f64;
                }
            }
        }
        g
    };
    let g = grad(false);
    if g.iter().all(|&v| v == 0.0) { grad(true) } else { g }
}

/// A guided start of length `current.len()`: linearize at x||current, then solve the DP.
pub fn guided_start(m: &Model, x: &[u8], current: &[u8], symbols: &[u8]) -> Option<Vec<u8>> {
    let full = [x, current].concat();
    if full.len() < m.width {
        return None;
    }
    let nwin = (full.len() + 1 - m.width) as f64;
    let sums: Vec<f64> = (0..m.channels).map(|c| full.windows(m.width).map(|w| m.window_act(c, w)).sum::<i64>() as f64).collect();
    dp_suffix(m, x, current.len(), symbols, &sum_gradient(m, &sums, nwin))
}

/// The k-byte suffix over (a subset of) `symbols` minimizing sum_c g_c*S_c(x||alpha), or `None`
/// if the width exceeds 3 or x is shorter than w-1.
pub fn dp_suffix(m: &Model, x: &[u8], k: usize, symbols: &[u8], g: &[f64]) -> Option<Vec<u8>> {
    let w = m.width;
    if w > 3 || x.len() + 1 < w || k == 0 || symbols.is_empty() {
        return None;
    }
    let cands = candidates(m, symbols, g);
    let mask = VOCAB.pow(w as u32 - 1) - 1;
    let start = x[x.len() + 1 - w..].iter().fold(0usize, |s, &b| (s << 8) | b as usize);
    // Cost of closing a window: state bytes (oldest first) + b.
    let cost = |state: usize, b: u8| -> f64 {
        (0..m.channels)
            .filter(|&c| g[c] != 0.0)
            .map(|c| {
                let mut pre = m.conv_bias[c] as i64 + m.table(c, w - 1, b);
                for j in 0..w - 1 {
                    pre += m.table(c, j, (state >> (8 * (w - 2 - j))) as u8);
                }
                g[c] * act(pre, m.conv_shift) as f64
            })
            .sum()
    };

    // value[state], plus one back-pointer table per step.
    let mut value: Vec<(usize, f64)> = vec![(start, 0.0)];
    let mut back: Vec<Vec<(usize, usize, u8)>> = Vec::with_capacity(k); // (state, prev, byte)
    let mut best_at = vec![f64::INFINITY; mask + 1];
    let mut from = vec![(0usize, 0u8); mask + 1];
    for _ in 0..k {
        let mut touched = Vec::new();
        for &(s, v) in &value {
            for &b in &cands {
                let ns = ((s << 8) & mask) | (b as usize & mask);
                let nv = v + cost(s, b);
                if best_at[ns] == f64::INFINITY {
                    touched.push(ns);
                }
                if nv < best_at[ns] {
                    best_at[ns] = nv;
                    from[ns] = (s, b);
                }
            }
        }
        back.push(touched.iter().map(|&ns| (ns, from[ns].0, from[ns].1)).collect());
        value = touched.iter().map(|&ns| (ns, best_at[ns])).collect();
        for &ns in &touched {
            best_at[ns] = f64::INFINITY;
        }
    }
    // Walk the back-pointers from the best final state.
    let (mut state, _) = *value.iter().min_by(|a, b| a.1.total_cmp(&b.1))?;
    let mut suffix = vec![0u8; k];
    for t in (0..k).rev() {
        let &(_, prev, byte) = back[t].iter().find(|e| e.0 == state)?;
        suffix[t] = byte;
        state = prev;
    }
    Some(suffix)
}

/// The bytes with the most negative weighted table entry at any offset.
fn candidates(m: &Model, symbols: &[u8], g: &[f64]) -> Vec<u8> {
    let score = |b: u8| -> f64 {
        (0..m.width)
            .map(|j| (0..m.channels).map(|c| g[c] * m.table(c, j, b) as f64).sum::<f64>())
            .fold(f64::INFINITY, f64::min)
    };
    let mut ranked: Vec<(f64, u8)> = symbols.iter().map(|&b| (score(b), b)).collect();
    ranked.sort_by(|a, b| a.0.total_cmp(&b.0));
    ranked.into_iter().take(CANDIDATES).map(|(_, b)| b).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_model::rng::Rng;

    /// With every symbol as a candidate, the DP's suffix attains the true minimum.
    #[test]
    fn dp_suffix_is_optimal_for_its_objective() {
        let mut rng = Rng::new(21);
        for _ in 0..100 {
            let width = rng.range(1, 3) as usize;
            let m = Model::random(&mut rng, width, 3, 3, 32);
            let x: Vec<u8> = (0..rng.range(width as i64, 8)).map(|_| rng.range(0, 255) as u8).collect();
            let symbols = [3u8, 50, 99, 200];
            let g: Vec<f64> = (0..3).map(|_| rng.range(-5, 5) as f64).collect();
            let objective = |s: &[u8]| -> f64 {
                let full = [x.as_slice(), s].concat();
                (0..3).map(|c| g[c] * full.windows(width).map(|w| m.window_act(c, w)).sum::<i64>() as f64).sum()
            };
            for k in 1..=3 {
                let best = dp_suffix(&m, &x, k, &symbols, &g).unwrap();
                let mut all = vec![vec![]];
                for _ in 0..k {
                    all = all.iter().flat_map(|s: &Vec<u8>| symbols.iter().map(move |&t| [s.as_slice(), &[t]].concat())).collect();
                }
                let truth = all.iter().map(|s| objective(s)).fold(f64::INFINITY, f64::min);
                assert!((objective(&best) - truth).abs() < 1e-6, "dp {} vs best {truth}", objective(&best));
            }
        }
    }
}
