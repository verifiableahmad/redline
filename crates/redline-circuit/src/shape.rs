//! The public part of a committed guard: its dimensions, shifts and a weight bound.
//!
//! Every range check's width comes from here, so the verifier can rebuild the circuit
//! without seeing a weight. `weight_bits` is declared at commitment time (the smallest
//! b with every |weight| < 2^b) and enforced in-circuit; all the widths below follow
//! from it by worst-case arithmetic.

use redline_model::{ACT_MAX, MAX_DIM, MAX_LEN, MAX_SHIFT, MAX_WIDTH, Model, PARAM_BOUND};

use crate::gadgets::signed_bits;

/// The largest declared weight bound: |w| <= PARAM_BOUND < 2^MAX_WEIGHT_BITS.
pub const MAX_WEIGHT_BITS: u32 = PARAM_BOUND.ilog2() + 1;

/// No range check may be wider than this. It leaves a wide margin below p/2 (about
/// 2^63), so every relation the gadgets check over F_p also holds over the integers.
pub const MAX_RANGE_BITS: u32 = 48;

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

    /// Check a shape that came from outside, such as a commitment file. A verifier builds
    /// the circuit from the shape alone, so this must pass before any other method is
    /// called: the widths below are only meaningful (and only free of overflow) within
    /// these limits. They are the limits `Model::validate` puts on real guards.
    ///
    /// `Shape.WellFormed` in `lean/Redline/Shape.lean` is this check, and from it the
    /// Lean proofs derive the room below p that every `act` and pooling division needs.
    pub fn validate(&self) -> Result<(), String> {
        let within = |name: &str, v: usize, lo: usize, hi: usize| {
            if (lo..=hi).contains(&v) { Ok(()) } else { Err(format!("shape: {name} = {v}, expected {lo}..={hi}")) }
        };
        within("width", self.width, 1, MAX_WIDTH)?;
        within("channels", self.channels, 1, MAX_DIM)?;
        within("hidden", self.hidden, 1, MAX_DIM)?;
        within("max_len", self.max_len, self.width, MAX_LEN)?;
        within("conv_shift", self.conv_shift as usize, 0, MAX_SHIFT as usize)?;
        within("shift1", self.shift1 as usize, 0, MAX_SHIFT as usize)?;
        within("weight_bits", self.weight_bits as usize, 0, MAX_WEIGHT_BITS as usize)?;
        // Implied by the limits above; checked so that raising one can't break the margin.
        for (name, bits) in [("conv_q", self.conv_q_bits()), ("hidden_q", self.hidden_q_bits()), ("logit", self.logit_bits())] {
            within(name, bits as usize, 1, MAX_RANGE_BITS as usize)?;
        }
        Ok(())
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

    fn largest() -> Shape {
        Shape {
            width: MAX_WIDTH,
            channels: MAX_DIM,
            hidden: MAX_DIM,
            max_len: MAX_LEN,
            conv_shift: MAX_SHIFT,
            shift1: MAX_SHIFT,
            weight_bits: MAX_WEIGHT_BITS,
        }
    }

    #[test]
    fn validate_accepts_the_limits_and_nothing_past_them() {
        assert_eq!(largest().validate(), Ok(()));
        // The widest ranges come with no shift.
        assert_eq!(Shape { conv_shift: 0, shift1: 0, ..largest() }.validate(), Ok(()));
        assert_eq!(Shape { width: 1, channels: 1, hidden: 1, max_len: 1, conv_shift: 0, shift1: 0, weight_bits: 0 }.validate(), Ok(()));
        for (name, bad) in [
            ("width 0", Shape { width: 0, ..largest() }),
            ("width", Shape { width: MAX_WIDTH + 1, ..largest() }),
            ("channels 0", Shape { channels: 0, ..largest() }),
            ("channels", Shape { channels: MAX_DIM + 1, ..largest() }),
            ("hidden 0", Shape { hidden: 0, ..largest() }),
            ("hidden", Shape { hidden: MAX_DIM + 1, ..largest() }),
            ("max_len < width", Shape { max_len: MAX_WIDTH - 1, ..largest() }),
            ("max_len", Shape { max_len: MAX_LEN + 1, ..largest() }),
            ("conv_shift", Shape { conv_shift: MAX_SHIFT + 1, ..largest() }),
            ("shift1", Shape { shift1: MAX_SHIFT + 1, ..largest() }),
            ("weight_bits", Shape { weight_bits: MAX_WEIGHT_BITS + 1, ..largest() }),
        ] {
            assert!(bad.validate().is_err(), "{name} accepted");
        }
    }

    /// Declared by a commitment file, this once overflowed i64 in `hidden_q_bits`.
    #[test]
    fn validate_rejects_a_shape_that_would_wrap_the_field() {
        let s = Shape { width: 3, channels: 32, hidden: 1, max_len: 256, conv_shift: 8, shift1: 12, weight_bits: 52 };
        assert!(s.validate().is_err());
    }

    #[test]
    fn shapes_of_valid_models_are_valid() {
        let mut rng = Rng::new(2);
        for _ in 0..50 {
            let width = rng.range(1, 5) as usize;
            let (c, h) = (rng.range(1, 6) as usize, rng.range(1, 6) as usize);
            let mut m = Model::random(&mut rng, width, c, h, 32);
            m.b2 = PARAM_BOUND as i32 * if rng.chance(0.5) { 1 } else { -1 };
            m.validate().unwrap();
            assert_eq!(Shape::of(&m).validate(), Ok(()));
        }
    }
}
