//! Gadgets for the guard's integer semantics (docs/PLAN.md §3, §6.1).
//!
//! Field arithmetic wraps mod p and integer arithmetic doesn't. The gadgets keep the two
//! equal by range-checking every value they introduce, so that every relation holds
//! over the integers *without* wraparound. All values stay below 2^41 in magnitude
//! (docs/PLAN.md §3.3), far from p/2 ~ 2^63.
//!
//! None of them panic on bad values. A dishonest or buggy witness yields an assignment
//! that fails [`crate::check`], which is exactly what the proof system then rejects.

use redline_crypto::Fp;

use crate::{Builder, Lc, Var};

/// Bits needed for a signed range check covering |x| <= max_abs: |x| < 2^(bits-1).
pub fn signed_bits(max_abs: i64) -> u32 {
    64 - max_abs.unsigned_abs().leading_zeros() + 1
}

// `lean/Redline/Gadgets.lean` proves each gadget below sound over F_p: its constraints,
// given room below p, imply the integer operation (`bits_sound`, `signed_range_sound`,
// `range_sound`, `floor_shift_sound`, `act_sound`, `floor_div_sound`, `select_sound`).
impl Builder {
    /// `nbits` fresh bits holding `value` (least significant first), and their recomposition.
    fn alloc_bits(&mut self, value: Option<i64>, nbits: u32) -> (Vec<Var>, Lc) {
        // Unreachable from public input: `Shape::validate` caps every width at MAX_RANGE_BITS.
        assert!(nbits <= 62, "range checks are limited to 62 bits");
        let bits: Vec<Var> = (0..nbits).map(|i| self.bit(value.map(|v| (v >> i) & 1 == 1))).collect();
        let mut lc = Lc::zero();
        for (i, &b) in bits.iter().enumerate() {
            lc.add_term(b, Fp::new(1 << i));
        }
        (bits, lc)
    }

    /// Assert 0 <= x < 2^nbits. Returns the bits, least significant first.
    pub fn bits(&mut self, x: &Lc, nbits: u32) -> Vec<Var> {
        let (bits, recomposed) = self.alloc_bits(self.int(x), nbits);
        self.assert_zero(recomposed.minus(x));
        bits
    }

    /// Assert -2^(nbits-1) <= x < 2^(nbits-1). Returns the sign bit [x >= 0].
    pub fn signed_range(&mut self, x: &Lc, nbits: u32) -> Var {
        assert!(nbits >= 1);
        // x + 2^(nbits-1) in [0, 2^nbits); its top bit is set exactly when x >= 0.
        *self.bits(&x.plus_const(1 << (nbits - 1)), nbits).last().unwrap()
    }

    /// Assert lo <= x < hi, with hi > lo.
    pub fn range(&mut self, x: &Lc, lo: i64, hi: i64) {
        assert!(hi > lo);
        let span = (hi - lo) as u64;
        let nbits = 64 - (span - 1).leading_zeros();
        self.bits(&x.plus_const(-lo), nbits); // x - lo in [0, 2^nbits)
        if !span.is_power_of_two() {
            self.bits(&Lc::constant(hi - 1).minus(x), nbits); // hi - 1 - x in [0, 2^nbits)
        }
    }

    /// Assert x >= lo, given that x - lo < 2^nbits.
    pub fn assert_ge(&mut self, x: &Lc, lo: i64, nbits: u32) {
        self.bits(&x.plus_const(-lo), nbits);
    }

    /// q = floor(v / 2^s) with |q| < 2^(qbits-1). Returns (q, [q >= 0]).
    ///
    /// Sound because v = q*2^s + r with 0 <= r < 2^s (r is exactly s bits) and q
    /// range-checked holds over the integers, and that determines q.
    pub fn floor_shift(&mut self, v: &Lc, s: u32, qbits: u32) -> (Var, Var) {
        let val = self.int(v);
        #[allow(unused_mut)]
        let (mut qv, mut rv) = (val.map(|v| Fp::from_i64(v >> s)), val.map(|v| v & ((1 << s) - 1)));
        #[cfg(test)]
        if let Some(v) = val {
            match self.lie {
                crate::Lie::Quotient(d) => (qv, rv) = (Some(Fp::from_i64((v >> s) + d)), Some(v - ((v >> s) + d) * (1 << s))),
                crate::Lie::FieldQuotient if s > 0 => {
                    let r = (v & ((1 << s) - 1)) ^ 1;
                    let inv = Fp::new(1 << s).inverse().unwrap();
                    (qv, rv) = (Some((Fp::from_i64(v) - Fp::from_i64(r)) * inv), Some(r));
                }
                _ => {}
            }
        }
        let q = self.witness_fp(qv);
        let (_, r) = self.alloc_bits(rv, s);
        self.assert_zero(Lc::var(q).times(1 << s).plus(&r).minus(v));
        let sign = self.signed_range(&Lc::var(q), qbits);
        #[cfg(test)]
        if self.lie == crate::Lie::FlipSign
            && let Some(b) = self.eval(&Lc::var(sign))
        {
            self.set(sign, Fp::ONE - b);
        }
        (q, sign)
    }

    /// The model's `act(v, s) = clamp(floor(v / 2^s), 0, 255)`, with |floor(v / 2^s)| < 2^(qbits-1).
    pub fn act(&mut self, v: &Lc, s: u32, qbits: u32) -> Lc {
        let qbits = qbits.max(10); // d below must fit: needs 2^(qbits-1) > 255
        let (q, nonneg) = self.floor_shift(v, s, qbits);
        let a = self.mul(nonneg, q); // max(q, 0)
        // d = a - 255; s2 = [d >= 0]; out = s2 ? 255 : a = a - s2*a + 255*s2.
        let s2 = self.signed_range(&Lc::var(a).plus_const(-255), qbits);
        let e = self.mul(s2, a);
        Lc::var(a).minus(&Lc::var(e)).plus(&Lc::var(s2).times(255))
    }

    /// q = floor(v / d) for a public divisor d > 0 and 0 <= q < 2^qbits (so v >= 0).
    pub fn floor_div(&mut self, v: &Lc, d: u64, qbits: u32) -> Var {
        assert!(d > 0);
        let val = self.int(v);
        #[allow(unused_mut)]
        let mut delta = 0;
        #[cfg(test)]
        if let crate::Lie::Quotient(dq) = self.lie {
            delta = dq;
        }
        let q = self.witness(val.map(|v| v.div_euclid(d as i64) + delta));
        let r = self.witness(val.map(|v| v.rem_euclid(d as i64) - delta * d as i64));
        self.range(&Lc::var(r), 0, d as i64);
        self.bits(&Lc::var(q), qbits);
        self.assert_zero(Lc::var(q).times(d as i64).plus(&Lc::var(r)).minus(v));
        q
    }

    /// `bit ? a : b`, for a boolean `bit`.
    pub fn select(&mut self, bit: Var, a: &Lc, b: &Lc) -> Lc {
        let diff = self.materialize(&a.minus(b));
        let chosen = self.mul(bit, diff);
        b.plus(&Lc::var(chosen))
    }
}

#[cfg(test)]
mod tests {
    use crate::{Builder, Lc, Lie, check};
    use redline_model::act;

    /// Build a gadget on input `x`, check the result value and that the constraints hold.
    fn run(x: i64, f: impl Fn(&mut Builder, &Lc) -> Lc) -> (i64, bool) {
        let mut b = Builder::new(true);
        let v = Lc::var(b.witness(Some(x)));
        let out = f(&mut b, &v);
        let value = b.int(&out).unwrap();
        let (cs, a) = b.finish();
        (value, check(&cs, &a.unwrap()).is_ok())
    }

    #[test]
    fn act_matches_the_model() {
        for s in [0u32, 3, 8] {
            for x in [-100_000i64, -257, -1, 0, 1, 7, 255, 256, 2040, 2047, 2048, 65_535, 1 << 20] {
                let (v, ok) = run(x, |b, v| b.act(v, s, 24));
                assert!(ok, "constraints fail for act({x}, {s})");
                assert_eq!(v, act(x, s), "act({x}, {s})");
            }
        }
    }

    #[test]
    fn floor_div_matches_integer_division() {
        for d in [1u64, 2, 3, 7, 64, 100] {
            for x in [0i64, 1, 5, 99, 100, 101, 25_500] {
                let (v, ok) = run(x, |b, v| Lc::var(b.floor_div(v, d, 16)));
                assert!(ok && v == x / d as i64, "{x} / {d}");
            }
        }
        // A negative dividend is outside the gadget's range: constraints must fail.
        assert!(!run(-1, |b, v| Lc::var(b.floor_div(v, 3, 16))).1);
    }

    #[test]
    fn range_checks_reject_out_of_range() {
        for (x, ok) in [(0i64, true), (9, true), (10, false), (-1, false)] {
            assert_eq!(run(x, |b, v| { b.range(v, 0, 10); Lc::zero() }).1, ok, "x = {x}");
        }
        for (x, ok) in [(-128i64, true), (127, true), (128, false), (-129, false)] {
            assert_eq!(run(x, |b, v| { b.signed_range(v, 8); Lc::zero() }).1, ok, "x = {x}");
        }
    }

    #[test]
    fn select_picks_by_bit() {
        for bit in [false, true] {
            let mut b = Builder::new(true);
            let s = b.bit(Some(bit));
            let out = b.select(s, &Lc::constant(11), &Lc::constant(22));
            assert_eq!(b.int(&out), Some(if bit { 11 } else { 22 }));
            let (cs, a) = b.finish();
            assert!(check(&cs, &a.unwrap()).is_ok());
        }
    }

    /// Run a gadget as a cheating prover and report whether the constraints still hold.
    fn lying(lie: Lie, f: impl Fn(&mut Builder, &Lc)) -> bool {
        let mut b = Builder::new(true);
        b.lie = lie;
        let v = Lc::var(b.witness(Some(1000)));
        f(&mut b, &v);
        let (cs, a) = b.finish();
        check(&cs, &a.unwrap()).is_ok()
    }

    #[test]
    fn honest_gadgets_hold_for_the_lie_harness() {
        assert!(lying(Lie::None, |b, v| { b.act(v, 3, 16); }));
        assert!(lying(Lie::None, |b, v| { b.floor_div(v, 7, 16); }));
    }

    /// Each lie is consistent everywhere except at the constraint that should stop it.
    #[test]
    fn act_rejects_every_lie() {
        for lie in [Lie::Quotient(1), Lie::Quotient(-1), Lie::FieldQuotient, Lie::FlipSign] {
            assert!(!lying(lie, |b, v| { b.act(v, 3, 16); }), "act accepted {lie:?}");
        }
    }

    #[test]
    fn floor_div_rejects_a_shifted_quotient() {
        for lie in [Lie::Quotient(1), Lie::Quotient(-1)] {
            assert!(!lying(lie, |b, v| { b.floor_div(v, 7, 16); }), "floor_div accepted {lie:?}");
        }
    }
}
