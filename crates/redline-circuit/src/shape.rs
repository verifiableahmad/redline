//! The public part of a committed guard: its dimensions, shifts and a weight bound.
//!
//! Every range check's width comes from here, so the verifier can rebuild the circuit
//! without seeing a weight. `weight_bits` is declared at commitment time (the smallest
//! b with every |weight| < 2^b) and enforced in-circuit; all the widths below follow
//! from it by worst-case arithmetic.

use redline_model::{ACT_MAX, Model};

use crate::gadgets::signed_bits;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub width: usize,
    pub channels: usize,
    pub hidden: usize,
    pub max_len: usize,
    pub conv_shift: u32,
    pub shift1: u32,
    /// Every weight satisfies |w| < 2^weight_bits.
    pub weight_bits: u32,
}

impl Shape {
    pub fn of(m: &Model) -> Shape {
        let all = m.table.iter().chain(&m.conv_bias).chain(&m.w1).chain(&m.b1).chain(&m.w2).chain([&m.b2]);
        let max_abs = all.map(|&v| (v as i64).abs()).max().unwrap_or(0);
        Shape {
            width: m.width,
            channels: m.channels,
            hidden: m.hidden,
            max_len: m.max_len,
            conv_shift: m.conv_shift,
            shift1: m.shift1,
            weight_bits: signed_bits(max_abs) - 1, // |w| <= max_abs < 2^weight_bits
        }
    }

    pub fn num_weights(&self) -> usize {
        let (w, c, h) = (self.width, self.channels, self.hidden);
        c * w * 256 + c + h * c + h + h + 1
    }

    /// Canonical bytes for transcripts and commitments.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.width, self.channels, self.hidden, self.max_len]
            .iter()
            .flat_map(|&v| (v as u64).to_le_bytes())
            .chain([self.conv_shift, self.shift1, self.weight_bits].iter().flat_map(|v| v.to_le_bytes()))
            .collect()
    }

    /// Signed range for a weight: |w| < 2^weight_bits.
    pub fn weight_range_bits(&self) -> u32 {
        self.weight_bits + 1
    }

    fn bound(&self) -> i64 {
        1i64 << self.weight_bits
    }

    /// For `act` on a window pre-activation: |pre| < (w+1)*2^wb, so |floor(pre/2^s)| <= that >> s.
    pub fn conv_q_bits(&self) -> u32 {
        signed_bits((((self.width as i64 + 1) * self.bound()) >> self.conv_shift) + 1)
    }

    /// For `act` on a hidden pre-activation: |a| < (1 + 255*C)*2^wb.
    pub fn hidden_q_bits(&self) -> u32 {
        signed_bits((((1 + ACT_MAX * self.channels as i64) * self.bound()) >> self.shift1) + 1)
    }

    /// Pooled features lie in 0..=255.
    pub fn pool_bits(&self) -> u32 {
        8
    }

    /// |z| < (1 + 255*H)*2^wb.
    pub fn logit_bits(&self) -> u32 {
        signed_bits((1 + ACT_MAX * self.hidden as i64) * self.bound())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_model::rng::Rng;

    #[test]
    fn weight_bits_is_tight() {
        let mut m = Model::random(&mut Rng::new(1), 2, 2, 2, 16);
        m.table.iter_mut().for_each(|v| *v = 0);
        m.conv_bias.iter_mut().for_each(|v| *v = 0);
        m.w1.iter_mut().for_each(|v| *v = 0);
        m.b1.iter_mut().for_each(|v| *v = 0);
        m.w2.iter_mut().for_each(|v| *v = 0);
        for (v, bits) in [(0, 0), (1, 1), (-1, 1), (7, 3), (8, 4), (-8, 4), (1 << 20, 21)] {
            m.b2 = v;
            assert_eq!(Shape::of(&m).weight_bits, bits, "b2 = {v}");
        }
    }

    #[test]
    fn widths_fit_the_extremes() {
        let s = Shape { width: 3, channels: 16, hidden: 16, max_len: 256, conv_shift: 8, shift1: 12, weight_bits: 20 };
        let max_pre = 4 * ((1i64 << 20) - 1);
        assert!((max_pre >> 8) < 1 << (s.conv_q_bits() - 1));
        let max_z = (1 + 255 * 16) * ((1i64 << 20) - 1);
        assert!(max_z < 1 << (s.logit_bits() - 1));
        assert!(s.logit_bits() < 62, "values must stay far below p/2");
    }
}
