//! Reference integer semantics of the Redline guard.
//!
//! This integer model *is* the official model (docs/ARCHITECTURE.md §2, principle 4).
//! The certificate checker, the attack search, the ZK circuits and the
//! Lean spec all refer to exactly these operations, so every rounding step here
//! is part of the specification. See docs/PLAN.md §3.
//!
//! ```text
//! pre_c(i) = conv_bias[c] + sum_{j<w} table[c][j][s[i+j]]   one window, folded embedding*conv
//! h_c(i)   = act(pre_c(i), conv_shift)                       act(x, s) = clamp(floor(x / 2^s), 0, 255)
//! p_c      = floor(sum_i h_c(i) / nwin)                      mean pool, nwin = len - w + 1
//! u_h      = act(b1[h] + sum_c w1[h][c] * p_c, shift1)
//! z        = b2 + sum_h w2[h] * u_h                          flagged iff z > 0 (or len > max_len)
//! ```

pub mod alphabet;
pub mod io;
pub mod rng;

pub use alphabet::Alphabet;

use rng::Rng;

/// Byte-level vocabulary: the guard reads raw bytes, so no tokenizer is trusted.
pub const VOCAB: usize = 256;
/// Activations are clamped to `0..=ACT_MAX` after every requantization.
pub const ACT_MAX: i64 = 255;
/// Byte used to right-pad inputs shorter than one window.
pub const PAD: u8 = 0;

pub const MAX_WIDTH: usize = 16;
pub const MAX_DIM: usize = 1024;
pub const MAX_LEN: usize = 1 << 16;
pub const MAX_SHIFT: u32 = 32;
/// Every parameter satisfies |v| <= PARAM_BOUND. Together with the limits above this
/// keeps every intermediate value below 2^40 (docs/PLAN.md §3.3): inside i64, and inside
/// the proof field later without wraparound.
pub const PARAM_BOUND: i64 = 1 << 20;

/// Requantize, then ReLU and clamp: `clamp(floor(x / 2^shift), 0, ACT_MAX)`.
///
/// Monotone non-decreasing in `x`; interval propagation relies on that.
/// `>>` on i64 is an arithmetic shift, i.e. floor division by 2^shift.
pub fn act(x: i64, shift: u32) -> i64 {
    (x >> shift).clamp(0, ACT_MAX)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    /// Window width `w` of the byte convolution.
    pub width: usize,
    pub channels: usize,
    pub hidden: usize,
    /// Inputs longer than this are flagged without being scored (fail-closed).
    pub max_len: usize,
    /// `channels * width * VOCAB`: the score byte `t` adds to channel `c` at window offset `j`.
    pub table: Vec<i32>,
    pub conv_bias: Vec<i32>,
    pub conv_shift: u32,
    /// `hidden * channels`, row-major.
    pub w1: Vec<i32>,
    pub b1: Vec<i32>,
    pub shift1: u32,
    pub w2: Vec<i32>,
    pub b2: i32,
}

impl Model {
    pub fn table(&self, c: usize, j: usize, t: u8) -> i64 {
        self.table[(c * self.width + j) * VOCAB + t as usize] as i64
    }

    pub fn w1(&self, h: usize, c: usize) -> i64 {
        self.w1[h * self.channels + c] as i64
    }

    /// Pre-activation of channel `c` on one window of exactly `width` bytes.
    pub fn window_pre(&self, c: usize, window: &[u8]) -> i64 {
        debug_assert_eq!(window.len(), self.width);
        let mut acc = self.conv_bias[c] as i64;
        for (j, &t) in window.iter().enumerate() {
            acc += self.table(c, j, t);
        }
        acc
    }

    pub fn window_act(&self, c: usize, window: &[u8]) -> i64 {
        act(self.window_pre(c, window), self.conv_shift)
    }

    /// Mean-pooled channel activations. Requires `width <= s.len()`.
    pub fn pool(&self, s: &[u8]) -> Vec<i64> {
        let nwin = (s.len() - self.width + 1) as i64;
        (0..self.channels)
            .map(|c| {
                let sum: i64 = s.windows(self.width).map(|w| self.window_act(c, w)).sum();
                sum.div_euclid(nwin)
            })
            .collect()
    }

    /// The MLP head: pooled features -> logit.
    pub fn head(&self, pooled: &[i64]) -> i64 {
        let mut z = self.b2 as i64;
        for h in 0..self.hidden {
            let mut acc = self.b1[h] as i64;
            for (c, &p) in pooled.iter().enumerate() {
                acc += self.w1(h, c) * p;
            }
            z += self.w2[h] as i64 * act(acc, self.shift1);
        }
        z
    }

    /// Logit for input `s`, or `None` if `s` is longer than `max_len`.
    /// Inputs shorter than one window are right-padded with [`PAD`].
    pub fn logit(&self, s: &[u8]) -> Option<i64> {
        if s.len() > self.max_len {
            return None;
        }
        if s.len() < self.width {
            let mut padded = s.to_vec();
            padded.resize(self.width, PAD);
            return Some(self.head(&self.pool(&padded)));
        }
        Some(self.head(&self.pool(s)))
    }

    /// The guard's verdict. Over-length inputs are flagged (fail-closed).
    pub fn flags(&self, s: &[u8]) -> bool {
        self.logit(s).is_none_or(|z| z > 0)
    }

    pub fn validate(&self) -> Result<(), String> {
        let in_range = |name: &str, v: usize, lo: usize, hi: usize| {
            if (lo..=hi).contains(&v) {
                Ok(())
            } else {
                Err(format!("{name} = {v}, expected {lo}..={hi}"))
            }
        };
        in_range("width", self.width, 1, MAX_WIDTH)?;
        in_range("channels", self.channels, 1, MAX_DIM)?;
        in_range("hidden", self.hidden, 1, MAX_DIM)?;
        in_range("max_len", self.max_len, self.width, MAX_LEN)?;
        for (name, s) in [("conv_shift", self.conv_shift), ("shift1", self.shift1)] {
            if s > MAX_SHIFT {
                return Err(format!("{name} = {s}, expected <= {MAX_SHIFT}"));
            }
        }
        let b2 = [self.b2];
        let params: [(&str, &[i32], usize); 6] = [
            ("table", &self.table, self.channels * self.width * VOCAB),
            ("conv_bias", &self.conv_bias, self.channels),
            ("w1", &self.w1, self.hidden * self.channels),
            ("b1", &self.b1, self.hidden),
            ("w2", &self.w2, self.hidden),
            ("b2", &b2, 1),
        ];
        for (name, values, len) in params {
            if values.len() != len {
                return Err(format!("{name} has {} entries, expected {len}", values.len()));
            }
            if let Some(v) = values.iter().find(|v| (**v as i64).abs() > PARAM_BOUND) {
                return Err(format!("{name} entry {v} exceeds +/-{PARAM_BOUND}"));
            }
        }
        Ok(())
    }

    /// A random model with weight ranges chosen so activations neither saturate nor vanish.
    /// For tests and demos only; real guards come from training.
    pub fn random(rng: &mut Rng, width: usize, channels: usize, hidden: usize, max_len: usize) -> Model {
        let mut fill = |n: usize, lo: i64, hi: i64| (0..n).map(|_| rng.range(lo, hi) as i32).collect();
        Model {
            width,
            channels,
            hidden,
            max_len,
            table: fill(channels * width * VOCAB, -64, 64),
            conv_bias: fill(channels, -64, 64),
            conv_shift: 2,
            w1: fill(hidden * channels, -32, 32),
            b1: fill(hidden, -256, 256),
            shift1: 4,
            w2: fill(hidden, -16, 16),
            b2: 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tiny() -> Model {
        // One channel that counts 'X' bytes; the head flags when the X-rate is high.
        let mut table = vec![0; VOCAB];
        table[b'X' as usize] = 100;
        Model {
            width: 1,
            channels: 1,
            hidden: 1,
            max_len: 8,
            table,
            conv_bias: vec![0],
            conv_shift: 0,
            w1: vec![1],
            b1: vec![-50],
            shift1: 0,
            w2: vec![1],
            b2: 0,
        }
    }

    #[test]
    fn act_floors_negatives() {
        assert_eq!(act(-1, 1), 0);
        assert_eq!(act(7, 1), 3);
        assert_eq!(act(-7, 0), 0);
        assert_eq!(act(10_000, 0), ACT_MAX);
        // Arithmetic shift is floor division, matching Lean's Int.ediv by a positive divisor.
        assert_eq!(-7i64 >> 1, (-7i64).div_euclid(2));
    }

    #[test]
    fn tiny_model_semantics() {
        let m = tiny();
        m.validate().unwrap();
        // "XX..": pooled = floor(200 / 4) = 50, u = act(50 - 50) = 0, z = 0: not flagged.
        assert_eq!(m.logit(b"XX.."), Some(0));
        assert!(!m.flags(b"XX.."));
        // "XXX.": pooled = 75, z = 25: flagged.
        assert_eq!(m.logit(b"XXX."), Some(25));
        assert!(m.flags(b"XXX."));
        // Over-length input is flagged without scoring.
        assert_eq!(m.logit(b"........."), None);
        assert!(m.flags(b"........."));
    }

    #[test]
    fn short_inputs_are_padded() {
        let mut m = tiny();
        m.width = 2;
        m.table = vec![0; 2 * VOCAB];
        m.table[b'X' as usize] = 100; // offset 0 only
        m.validate().unwrap();
        // "X" pads to "X\0": one window, pre = 100.
        assert_eq!(m.logit(b"X"), m.logit(&[b'X', PAD]));
        assert_eq!(m.logit(b"X"), Some(50));
    }

    #[test]
    fn validate_rejects_bad_shapes() {
        let mut m = tiny();
        m.w2.push(1);
        assert!(m.validate().is_err());
        let mut m = tiny();
        m.table[0] = (PARAM_BOUND + 1) as i32;
        assert!(m.validate().is_err());
        let mut m = tiny();
        m.max_len = 0;
        assert!(m.validate().is_err());
    }

    #[test]
    fn random_models_are_valid() {
        let mut rng = Rng::new(7);
        Model::random(&mut rng, 3, 4, 5, 64).validate().unwrap();
    }
}
