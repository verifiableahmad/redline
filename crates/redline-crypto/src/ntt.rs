//! Number-theoretic transform over F_p, for Reed-Solomon encoding (docs/PLAN.md §6).
//!
//! `ntt` maps coefficients (a_0 ... a_{n-1}) to evaluations A_k = sum_j a_j*omega^{jk} at the
//! n-th roots of unity, for n a power of two <= 2^32. `coset_ntt` evaluates on the coset
//! s*<omega> instead, which keeps the evaluation domain disjoint from the interpolation one.

use crate::field::Fp;

/// In-place iterative Cooley-Tukey (decimation in time).
pub fn ntt(a: &mut [Fp]) {
    transform(a, false);
}

/// Inverse of [`ntt`]: evaluations at <omega> back to coefficients.
pub fn intt(a: &mut [Fp]) {
    transform(a, true);
    let n_inv = Fp::new(a.len() as u64).inverse().unwrap();
    a.iter_mut().for_each(|x| *x *= n_inv);
}

/// Evaluate the polynomial with coefficients `a` at s*omega^k for k = 0..n.
pub fn coset_ntt(a: &mut [Fp], shift: Fp) {
    let mut s = Fp::ONE;
    for x in a.iter_mut() {
        *x *= s;
        s *= shift;
    }
    ntt(a);
}

fn transform(a: &mut [Fp], inverse: bool) {
    let n = a.len();
    assert!(n.is_power_of_two(), "NTT length {n} is not a power of two");
    let log_n = n.trailing_zeros();
    if n == 1 {
        return;
    }
    // Bit-reversal permutation.
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - log_n);
        if i < j {
            a.swap(i, j);
        }
    }
    // Butterflies: merge halves of size `half` with twiddles omega_len^k.
    let mut half = 1;
    while half < n {
        let len = 2 * half;
        let mut w_len = Fp::root_of_unity(len.trailing_zeros());
        if inverse {
            w_len = w_len.inverse().unwrap();
        }
        for chunk in a.chunks_mut(len) {
            let mut w = Fp::ONE;
            for k in 0..half {
                let (u, v) = (chunk[k], chunk[k + half] * w);
                chunk[k] = u + v;
                chunk[k + half] = u - v;
                w *= w_len;
            }
        }
        half = len;
    }
}

/// Horner evaluation, for tests and single points.
pub fn evaluate(coeffs: &[Fp], x: Fp) -> Fp {
    coeffs.iter().rev().fold(Fp::ZERO, |acc, &c| acc * x + c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::tests::rand_u64;

    fn rand_vec(n: usize, s: &mut u64) -> Vec<Fp> {
        (0..n).map(|_| Fp::new(rand_u64(s))).collect()
    }

    #[test]
    fn matches_naive_evaluation() {
        let mut s = 5;
        for log_n in 0..8 {
            let n = 1 << log_n;
            let coeffs = rand_vec(n, &mut s);
            let mut fast = coeffs.clone();
            ntt(&mut fast);
            let w = Fp::root_of_unity(log_n);
            for (k, &v) in fast.iter().enumerate() {
                assert_eq!(v, evaluate(&coeffs, w.pow(k as u64)), "n={n} k={k}");
            }
            let shift = Fp::GENERATOR;
            let mut coset = coeffs.clone();
            coset_ntt(&mut coset, shift);
            for (k, &v) in coset.iter().enumerate() {
                assert_eq!(v, evaluate(&coeffs, shift * w.pow(k as u64)));
            }
        }
    }

    #[test]
    fn inverse_round_trips() {
        let mut s = 6;
        for log_n in 0..12 {
            let a = rand_vec(1 << log_n, &mut s);
            let mut b = a.clone();
            ntt(&mut b);
            intt(&mut b);
            assert_eq!(a, b);
        }
    }

    #[test]
    fn multiplies_polynomials() {
        let mut s = 7;
        let (p, q) = (rand_vec(5, &mut s), rand_vec(7, &mut s));
        let mut naive = [Fp::ZERO; 11];
        for (i, &a) in p.iter().enumerate() {
            for (j, &b) in q.iter().enumerate() {
                naive[i + j] += a * b;
            }
        }
        let (mut fp, mut fq) = (p.clone(), q.clone());
        fp.resize(16, Fp::ZERO);
        fq.resize(16, Fp::ZERO);
        ntt(&mut fp);
        ntt(&mut fq);
        let mut prod: Vec<Fp> = fp.iter().zip(&fq).map(|(&a, &b)| a * b).collect();
        intt(&mut prod);
        assert_eq!(&prod[..11], &naive[..]);
        assert!(prod[11..].iter().all(|&c| c == Fp::ZERO));
    }
}
