//! The cubic extension F_p^3 = F_p[X]/(X^3 - 7).
//!
//! Fiat-Shamir challenges live here. A 64-bit field gives a cheating prover roughly
//! deg/p ~ 2^-40 per random check at our sizes, which is too much; |F_p^3| ~ 2^192 is
//! plenty. X^3 - 7 is irreducible because p = 1 (mod 3) and 7, a generator of F_p^*,
//! is not a cube (tested below).

use std::fmt;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::field::{Fp, P};

/// X^3 = W.
const W: Fp = Fp::new(7);

/// `a0 + a1*X + a2*X^2`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Fp3(pub [Fp; 3]);

impl Fp3 {
    pub const ZERO: Fp3 = Fp3([Fp::ZERO; 3]);
    pub const ONE: Fp3 = Fp3([Fp::ONE, Fp::ZERO, Fp::ZERO]);

    pub fn from_base(a: Fp) -> Fp3 {
        Fp3([a, Fp::ZERO, Fp::ZERO])
    }

    /// Scale by a base-field element.
    pub fn scale(self, s: Fp) -> Fp3 {
        Fp3(self.0.map(|a| a * s))
    }

    pub fn pow(self, mut e: u64) -> Fp3 {
        let (mut base, mut acc) = (self, Fp3::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc *= base;
            }
            base *= base;
            e >>= 1;
        }
        acc
    }

    /// The Frobenius map a -> a^p. Since X^p = X*(X^3)^((p-1)/3) = zeta*X with zeta = W^((p-1)/3),
    /// it scales the X and X^2 coefficients by zeta and zeta^2.
    pub fn frobenius(self) -> Fp3 {
        let zeta = W.pow((P - 1) / 3);
        let [a0, a1, a2] = self.0;
        Fp3([a0, a1 * zeta, a2 * zeta * zeta])
    }

    /// a^-1 = phi(a)*phi^2(a) / N(a), where the norm N(a) = a*phi(a)*phi^2(a) lies in F_p.
    pub fn inverse(self) -> Option<Fp3> {
        if self == Fp3::ZERO {
            return None;
        }
        let f1 = self.frobenius();
        let conj = f1 * f1.frobenius();
        let norm = self * conj;
        debug_assert!(norm.0[1] == Fp::ZERO && norm.0[2] == Fp::ZERO, "norm must be in the base field");
        Some(conj.scale(norm.0[0].inverse()?))
    }
}

impl Add for Fp3 {
    type Output = Fp3;
    fn add(self, rhs: Fp3) -> Fp3 {
        Fp3([self.0[0] + rhs.0[0], self.0[1] + rhs.0[1], self.0[2] + rhs.0[2]])
    }
}

impl Sub for Fp3 {
    type Output = Fp3;
    fn sub(self, rhs: Fp3) -> Fp3 {
        Fp3([self.0[0] - rhs.0[0], self.0[1] - rhs.0[1], self.0[2] - rhs.0[2]])
    }
}

impl Neg for Fp3 {
    type Output = Fp3;
    fn neg(self) -> Fp3 {
        Fp3(self.0.map(|a| -a))
    }
}

impl Mul for Fp3 {
    type Output = Fp3;
    /// Schoolbook, then fold X^3 = W and X^4 = W*X.
    fn mul(self, rhs: Fp3) -> Fp3 {
        let ([a0, a1, a2], [b0, b1, b2]) = (self.0, rhs.0);
        Fp3([
            a0 * b0 + W * (a1 * b2 + a2 * b1),
            a0 * b1 + a1 * b0 + W * (a2 * b2),
            a0 * b2 + a1 * b1 + a2 * b0,
        ])
    }
}

impl AddAssign for Fp3 {
    fn add_assign(&mut self, rhs: Fp3) {
        *self = *self + rhs;
    }
}

impl SubAssign for Fp3 {
    fn sub_assign(&mut self, rhs: Fp3) {
        *self = *self - rhs;
    }
}

impl MulAssign for Fp3 {
    fn mul_assign(&mut self, rhs: Fp3) {
        *self = *self * rhs;
    }
}

impl From<Fp> for Fp3 {
    fn from(a: Fp) -> Fp3 {
        Fp3::from_base(a)
    }
}

impl fmt::Debug for Fp3 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({} + {}*X + {}*X^2)", self.0[0], self.0[1], self.0[2])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::tests::rand_u64;

    fn rand3(s: &mut u64) -> Fp3 {
        Fp3([Fp::new(rand_u64(s)), Fp::new(rand_u64(s)), Fp::new(rand_u64(s))])
    }

    #[test]
    fn modulus_is_irreducible() {
        // X^3 - W is irreducible over F_p iff W is not a cube, i.e. W^((p-1)/3) != 1 (as 3 | p - 1).
        assert_eq!((P - 1) % 3, 0);
        assert_ne!(W.pow((P - 1) / 3), Fp::ONE);
    }

    #[test]
    fn x_cubed_is_w() {
        let x = Fp3([Fp::ZERO, Fp::ONE, Fp::ZERO]);
        assert_eq!(x * x * x, Fp3::from_base(W));
    }

    #[test]
    fn field_axioms_and_inverse() {
        let mut s = 3;
        for _ in 0..2000 {
            let (a, b, c) = (rand3(&mut s), rand3(&mut s), rand3(&mut s));
            assert_eq!(a * b, b * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a - b + b, a);
            assert_eq!(a * a.inverse().unwrap(), Fp3::ONE);
        }
        assert_eq!(Fp3::ZERO.inverse(), None);
    }

    #[test]
    fn frobenius_is_the_p_power_map() {
        let mut s = 4;
        for _ in 0..20 {
            let a = rand3(&mut s);
            assert_eq!(a.frobenius(), a.pow(P));
            assert_eq!(a.frobenius().frobenius().frobenius(), a); // phi^3 = id on F_p^3
        }
    }
}
