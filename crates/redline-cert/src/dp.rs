//! Exact per-channel pooled sums by dynamic programming over the suffix (docs/PLAN.md §4.2).
//!
//! The interval bound lets every window touching the suffix pick its own worst bytes,
//! although neighbouring windows share bytes. Here the bytes are chosen once. Channel
//! c's sum over the windows touching the suffix is a chain: each new suffix byte b
//! closes one window, made of the previous w-1 bytes (the *state*) and b. So
//!
//! ```text
//! V_t(state') = min over (state, b) with state' = shift(state, b) of  V_{t-1}(state) + act(pre_c(state, b))
//! ```
//!
//! starting from the single state "last w-1 bytes of x", and `fixed_c + min V_k` is the
//! exact minimum of S_c over alpha in Sigma^k (likewise max). Each step yields the next k.
//!
//! The state space is 256^(w-1), so this runs only for w <= 3. The bound is still not
//! exact overall: each channel is optimized separately, and the head combines them.

use redline_model::{VOCAB, act};

use crate::Certifier;

/// The DP needs 256^(w-1) states per channel; past this width it's too big.
pub const MAX_DP_WIDTH: usize = 3;

/// Unreachable-state markers. Sums stay below 2^24 (docs/PLAN.md §3.3), far from these.
const NONE_LO: i32 = i32::MAX;
const NONE_HI: i32 = i32::MIN;

/// The DP for every channel, advanced one suffix byte per [`ExactSums::step`].
pub struct ExactSums<'c, 'a> {
    cert: &'c Certifier<'a>,
    mask: usize,
    /// `[c][state]`: conv_bias + the table entries of the state's w-1 bytes.
    base: Vec<Vec<i64>>,
    /// `[c][byte]`: the table entry of the closing byte, at offset w-1.
    last: Vec<Vec<i64>>,
    lo: Vec<Vec<i32>>,
    hi: Vec<Vec<i32>>,
    next_lo: Vec<i32>,
    next_hi: Vec<i32>,
    reachable: Vec<usize>,
    /// The suffix length the last step produced.
    pub k: usize,
}

impl<'a> Certifier<'a> {
    /// `None` if the width exceeds [`MAX_DP_WIDTH`].
    pub fn exact_sums(&self) -> Option<ExactSums<'_, 'a>> {
        let m = self.model;
        let (n, w) = (self.x.len(), m.width);
        if w > MAX_DP_WIDTH {
            return None;
        }
        let states = VOCAB.pow(w as u32 - 1);
        let start = self.x[n + 1 - w..].iter().fold(0usize, |s, &b| (s << 8) | b as usize);
        let base = (0..m.channels)
            .map(|c| {
                (0..states)
                    .map(|s| {
                        // Byte j of the state, oldest first, sits at bits 8*(w-2-j).
                        m.conv_bias[c] as i64 + (0..w - 1).map(|j| m.table(c, j, (s >> (8 * (w - 2 - j))) as u8)).sum::<i64>()
                    })
                    .collect()
            })
            .collect();
        let last = (0..m.channels).map(|c| (0..=255u8).map(|b| m.table(c, w - 1, b)).collect()).collect();
        let mut lo = vec![vec![NONE_LO; states]; m.channels];
        let mut hi = vec![vec![NONE_HI; states]; m.channels];
        for c in 0..m.channels {
            lo[c][start] = 0;
            hi[c][start] = 0;
        }
        Some(ExactSums {
            cert: self,
            mask: states - 1,
            base,
            last,
            lo,
            hi,
            next_lo: vec![NONE_LO; states],
            next_hi: vec![NONE_HI; states],
            reachable: vec![start],
            k: 0,
        })
    }
}

impl ExactSums<'_, '_> {
    /// Advance to the next suffix length k and return `(s_min, s_max)` per channel:
    /// the exact extremes of S_c(x||alpha) over alpha in Sigma^k. `None` once x||alpha would exceed max_len.
    pub fn step(&mut self) -> Option<(Vec<i64>, Vec<i64>)> {
        let cert = self.cert;
        let m = cert.model;
        if cert.x.len() + self.k + 1 > m.max_len {
            return None;
        }
        self.k += 1;
        let (mut s_min, mut s_max) = (Vec::with_capacity(m.channels), Vec::with_capacity(m.channels));
        for c in 0..m.channels {
            self.next_lo.fill(NONE_LO);
            self.next_hi.fill(NONE_HI);
            let (lo, hi, base, last) = (&self.lo[c], &self.hi[c], &self.base[c], &self.last[c]);
            for &s in &self.reachable {
                let (vl, vh, b0) = (lo[s], hi[s], base[s]);
                let shifted = (s << 8) & self.mask;
                for &b in &cert.symbols {
                    let a = act(b0 + last[b as usize], m.conv_shift) as i32;
                    let ns = shifted | (b as usize & self.mask);
                    self.next_lo[ns] = self.next_lo[ns].min(vl + a);
                    self.next_hi[ns] = self.next_hi[ns].max(vh + a);
                }
            }
            std::mem::swap(&mut self.lo[c], &mut self.next_lo);
            std::mem::swap(&mut self.hi[c], &mut self.next_hi);
        }
        // Reachability doesn't depend on the channel.
        let lo0 = &self.lo[0];
        self.reachable = (0..lo0.len()).filter(|&s| lo0[s] != NONE_LO).collect();
        for c in 0..m.channels {
            let (lo, hi) = (&self.lo[c], &self.hi[c]);
            let (a, b) = self.reachable.iter().fold((i32::MAX, i32::MIN), |(a, b), &s| (a.min(lo[s]), b.max(hi[s])));
            s_min.push(cert.fixed[c] + a as i64);
            s_max.push(cert.fixed[c] + b as i64);
        }
        Some((s_min, s_max))
    }
}
