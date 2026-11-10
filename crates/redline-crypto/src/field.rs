//! The Goldilocks field, p = 2^64 - 2^32 + 1.
//!
//! Chosen because products fit in u128 and reduce with a few adds (no bignum), and
//! p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537 gives roots of unity of order up to 2^32
//! for NTTs. The guard's integers stay below 2^40 (docs/PLAN.md §3.3), so they embed with
//! [`Fp::from_i64`] and come back with [`Fp::signed`] without wraparound.

use std::fmt;
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

pub const P: u64 = 0xffff_ffff_0000_0001;
/// 2^64 - p = 2^32 - 1, so 2^64 = EPSILON (mod p).
const EPSILON: u64 = 0xffff_ffff;

/// An element of F_p, always stored canonically (< p).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);
    pub const NEG_ONE: Fp = Fp(P - 1);
    /// Generates the multiplicative group F_p^*.
    pub const GENERATOR: Fp = Fp(7);
    /// 2^32 is the largest power of two dividing p - 1.
    pub const TWO_ADICITY: u32 = 32;

    /// Reduce any u64 (at most one subtraction, since 2^64 < 2p).
    pub const fn new(v: u64) -> Fp {
        Fp(if v >= P { v - P } else { v })
    }

    pub fn from_i64(v: i64) -> Fp {
        if v >= 0 { Fp::new(v as u64) } else { -Fp::new(v.unsigned_abs()) }
    }

    /// The canonical representative in `0..p`.
    pub const fn value(self) -> u64 {
        self.0
    }

    /// The representative in (-p/2, p/2]: inverts `from_i64` for |v| < p/2.
    pub fn signed(self) -> i64 {
        if self.0 <= P / 2 { self.0 as i64 } else { -((P - self.0) as i64) }
    }

    pub fn pow(self, mut e: u64) -> Fp {
        let (mut base, mut acc) = (self, Fp::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc *= base;
            }
            base *= base;
            e >>= 1;
        }
        acc
    }

    /// By Fermat: a^(p-2). `None` for zero.
    pub fn inverse(self) -> Option<Fp> {
        (self != Fp::ZERO).then(|| self.pow(P - 2))
    }

    /// A primitive 2^log_n-th root of unity, for log_n <= 32.
    pub fn root_of_unity(log_n: u32) -> Fp {
        assert!(log_n <= Self::TWO_ADICITY, "F_p has no root of unity of order 2^{log_n}");
        Self::GENERATOR.pow((P - 1) >> log_n)
    }
}

/// Invert every element in place with one field inversion (Montgomery's trick).
/// Panics on zero.
pub fn batch_inverse(xs: &mut [Fp]) {
    let mut prefix = Vec::with_capacity(xs.len());
    let mut acc = Fp::ONE;
    for &x in xs.iter() {
        prefix.push(acc);
        acc *= x;
    }
    let mut inv = acc.inverse().expect("batch_inverse: zero element");
    for (x, before) in xs.iter_mut().zip(prefix).rev() {
        let next = inv * *x;
        *x = inv * before;
        inv = next;
    }
}

/// Reduce a 128-bit value mod p using 2^64 = 2^32 - 1 and 2^96 = -1.
fn reduce128(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let (hi_hi, hi_lo) = (hi >> 32, hi & EPSILON);
    // x = lo + 2^64*hi_lo + 2^96*hi_hi = lo - hi_hi + EPSILON*hi_lo (mod p).
    let (mut t0, borrow) = lo.overflowing_sub(hi_hi);
    if borrow {
        t0 = t0.wrapping_sub(EPSILON); // we wrapped by +2^64 = +EPSILON; t0 >= 2^64 - 2^32 here, so no underflow
    }
    let t1 = hi_lo * EPSILON; // < 2^64
    let (mut t2, carry) = t0.overflowing_add(t1);
    if carry {
        t2 = t2.wrapping_add(EPSILON); // we dropped 2^64 = EPSILON; t2 <= 2^64 - 2^33 here, so no overflow
    }
    if t2 >= P { t2 - P } else { t2 }
}

impl Add for Fp {
    type Output = Fp;
    fn add(self, rhs: Fp) -> Fp {
        let s = self.0 as u128 + rhs.0 as u128;
        Fp(if s >= P as u128 { (s - P as u128) as u64 } else { s as u64 })
    }
}

impl Sub for Fp {
    type Output = Fp;
    fn sub(self, rhs: Fp) -> Fp {
        Fp(if self.0 >= rhs.0 { self.0 - rhs.0 } else { self.0 + (P - rhs.0) })
    }
}

impl Mul for Fp {
    type Output = Fp;
    fn mul(self, rhs: Fp) -> Fp {
        Fp(reduce128(self.0 as u128 * rhs.0 as u128))
    }
}

impl Neg for Fp {
    type Output = Fp;
    fn neg(self) -> Fp {
        Fp(if self.0 == 0 { 0 } else { P - self.0 })
    }
}

impl AddAssign for Fp {
    fn add_assign(&mut self, rhs: Fp) {
        *self = *self + rhs;
    }
}

impl SubAssign for Fp {
    fn sub_assign(&mut self, rhs: Fp) {
        *self = *self - rhs;
    }
}

impl MulAssign for Fp {
    fn mul_assign(&mut self, rhs: Fp) {
        *self = *self * rhs;
    }
}

impl Sum for Fp {
    fn sum<I: Iterator<Item = Fp>>(iter: I) -> Fp {
        iter.fold(Fp::ZERO, Add::add)
    }
}

impl Product for Fp {
    fn product<I: Iterator<Item = Fp>>(iter: I) -> Fp {
        iter.fold(Fp::ONE, Mul::mul)
    }
}

impl From<u64> for Fp {
    fn from(v: u64) -> Fp {
        Fp::new(v)
    }
}

impl fmt::Debug for Fp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl fmt::Display for Fp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// SplitMix64, local so this crate stays dependency-free.
    pub(crate) fn rand_u64(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[test]
    fn reduce128_matches_modulo() {
        let mut s = 1;
        let edges = [0u128, 1, P as u128 - 1, P as u128, P as u128 + 1, u64::MAX as u128, 1 << 96, (1 << 96) - 1, u128::MAX];
        let randoms = (0..100_000).map(|_| (rand_u64(&mut s) as u128) << 64 | rand_u64(&mut s) as u128);
        for x in edges.into_iter().chain(randoms) {
            assert_eq!(reduce128(x), (x % P as u128) as u64, "x = {x:#x}");
        }
        // Products of the largest elements, where every branch fires.
        for a in [P - 1, P - 2, EPSILON, EPSILON + 1, 1 << 63] {
            for b in [P - 1, P - 3, EPSILON, 1 << 32, 1 << 63] {
                let x = a as u128 * b as u128;
                assert_eq!(reduce128(x), (x % P as u128) as u64);
            }
        }
    }

    #[test]
    fn field_axioms_on_random_elements() {
        let mut s = 2;
        for _ in 0..10_000 {
            let (a, b, c) = (Fp::new(rand_u64(&mut s)), Fp::new(rand_u64(&mut s)), Fp::new(rand_u64(&mut s)));
            assert_eq!(a + b, b + a);
            assert_eq!(a * b, b * a);
            assert_eq!((a + b) + c, a + (b + c));
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a - b + b, a);
            assert_eq!(a + (-a), Fp::ZERO);
            if let Some(inv) = a.inverse() {
                assert_eq!(a * inv, Fp::ONE);
            }
        }
        assert_eq!(Fp::ZERO.inverse(), None);
    }

    #[test]
    fn known_constants() {
        assert_eq!(Fp::NEG_ONE + Fp::ONE, Fp::ZERO);
        assert_eq!(Fp::new(u64::MAX), Fp::new(EPSILON - 1)); // 2^64 - 1 = EPSILON - 1
        assert_eq!(Fp::new(2).pow(64), Fp::new(EPSILON));
        assert_eq!(Fp::new(2).pow(96), Fp::NEG_ONE);
    }

    #[test]
    fn generator_has_full_order() {
        // 7 generates F_p^* iff 7^((p-1)/q) != 1 for every prime q dividing p - 1.
        for q in [2u64, 3, 5, 17, 257, 65537] {
            assert_ne!(Fp::GENERATOR.pow((P - 1) / q), Fp::ONE, "q = {q}");
        }
        assert_eq!(Fp::GENERATOR.pow(P - 1), Fp::ONE);
    }

    #[test]
    fn roots_of_unity_have_exact_order() {
        for log_n in [1, 2, 10, 32] {
            let w = Fp::root_of_unity(log_n);
            assert_eq!(w.pow(1 << log_n), Fp::ONE);
            assert_eq!(w.pow(1 << (log_n - 1)), Fp::NEG_ONE);
        }
    }

    #[test]
    fn batch_inverse_matches_single() {
        let mut s = 9;
        let xs: Vec<Fp> = (0..100).map(|_| Fp::new(rand_u64(&mut s) | 1)).collect();
        let mut ys = xs.clone();
        batch_inverse(&mut ys);
        for (x, y) in xs.iter().zip(&ys) {
            assert_eq!(*x * *y, Fp::ONE);
        }
        batch_inverse(&mut []);
    }

    #[test]
    fn signed_round_trip() {
        for v in [0i64, 1, -1, 1 << 40, -(1 << 40), (P / 2) as i64, -((P / 2) as i64)] {
            assert_eq!(Fp::from_i64(v).signed(), v);
        }
        assert_eq!(Fp::from_i64(-5) + Fp::from_i64(7), Fp::new(2));
    }
}
