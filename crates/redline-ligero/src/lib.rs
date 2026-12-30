//! A Ligero-style zero-knowledge argument (Ames, Hazay, Ishai, Venkitasubramaniam,
//! CCS '17) for `redline-circuit` constraint systems. docs/PLAN.md §6.2, R5.
//!
//! Encoding. Each matrix row holds ell witness values. It is the polynomial of degree
//! < k taking those values on the first ell points of H = <omega_k> and *random* values on the
//! other k - ell points (that randomness is what hides the witness). The codeword is its
//! evaluation on the coset eta*<omega_n>, n = 4k, which is disjoint from H. Columns are
//! committed under a Merkle tree with a fresh 32-byte salt per leaf.
//!
//! External matrices. Vectors committed *before* the proof, each in its own matrix
//! ([`commit_vector`]): the weights (committed once, reused by many proofs) and,
//! optionally, a private input (a counterexample suffix, published as a commitment
//! first and opened later). Each proof also commits its own matrix holding the
//! witness, bits, gate inputs and outputs, and masks. All are opened at the same columns.
//!
//! Tests, repeated sigma times with Fiat-Shamir challenges:
//! - *code*: a random combination of all rows, plus a mask row, is a codeword;
//! - *linear*: for random r, sum_H of sum_i a_hat_i*p_i equals r*b, where a_hat_i interpolates row i
//!   of r^TA (this covers the circuit's linear constraints and gate-input copies);
//! - *quadratic*: sum_i r_i*(p_x*p_y - p_z) vanishes on the message points, for every
//!   gate row triple and every bit row (as x = y = z, i.e. b^2 = b).
//!
//! Each prover polynomial is masked by committed rows, then t random columns are opened
//! and every test is checked at those points.
//!
//! Randomness. Each proof draws its own from the operating system (`HashRng::from_os`
//! in `prove`): the random slots of its rows, its mask rows and its column salts. None of
//! it derives from a commitment's seed, so masks never repeat across proofs. A vector
//! commitment's randomness (its rows' random slots and salts) comes from its seed, which
//! the caller draws from the OS once and keeps secret: that is what lets the lab open
//! the same commitment in later proofs. `zk_tests` checks that each source is present.
//!
//! Soundness is about (1 - 1/4)^t from the column check at rate 1/4, so ~ 2^-78 for
//! t = 189, plus negligible terms from the sigma repeated tests over F_p. Zero-knowledge
//! needs t <= k - ell per matrix; the weight matrix is opened by every proof, so it stays
//! hidden for floor((k - ell)/t) proofs ([`Params::proofs_per_commitment`]), and so does any
//! other external vector. This is a research
//! implementation: unaudited, and the parameters follow the paper's analysis without a
//! fresh proof.

mod layout;
mod matrix;
mod proof;
mod prove;
mod verify;
#[cfg(test)]
mod zk_tests;

pub use matrix::{VectorCommitment, VectorSecret, commit_vector};
pub use proof::{ColumnOpening, Proof, RepPolys};
pub use prove::{External, Tamper, TestKind, prove, prove_tampered};
pub use verify::verify;

use redline_crypto::Fp;
use redline_crypto::ntt::{coset_ntt, intt};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// k = 2^log_k: polynomial degree bound, and the size of H.
    pub log_k: u32,
    /// Message slots per row; the other k - ell points of H hold randomness.
    pub ell: usize,
    /// n = k*2^log_blowup codeword length (rate 2^-log_blowup).
    pub log_blowup: u32,
    /// Opened columns.
    pub t: usize,
    /// Repetitions of the code, linear and quadratic tests.
    pub sigma: usize,
}

impl Params {
    pub const DEFAULT: Params = Params { log_k: 12, ell: 2048, log_blowup: 2, t: 189, sigma: 3 };

    pub fn k(&self) -> usize {
        1 << self.log_k
    }

    pub fn n(&self) -> usize {
        self.k() << self.log_blowup
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.log_k + self.log_blowup > 30 {
            return Err("domain too large".into());
        }
        if self.log_blowup < 1 {
            return Err("the tests need n >= 2k".into());
        }
        if self.ell == 0 || self.ell + self.t > self.k() {
            return Err(format!("need 0 < ell and ell + t <= k (ell = {}, t = {}, k = {})", self.ell, self.t, self.k()));
        }
        if self.t > self.n() || self.sigma == 0 {
            return Err("bad t or sigma".into());
        }
        Ok(())
    }

    /// Proofs a weight commitment supports before its openings could reveal the weights.
    pub fn proofs_per_commitment(&self) -> usize {
        (self.k() - self.ell) / self.t
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [self.log_k as u64, self.ell as u64, self.log_blowup as u64, self.t as u64, self.sigma as u64]
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect()
    }
}

/// The Reed-Solomon code: H = <omega_k> for values, eta_j = g*omega_n^j for the codeword.
pub(crate) struct Code {
    pub k: usize,
    pub n: usize,
    pub ell: usize,
    pub shift: Fp,
    pub omega_n: Fp,
    pub omega_k: Fp,
}

impl Code {
    pub fn new(p: &Params) -> Code {
        Code {
            k: p.k(),
            n: p.n(),
            ell: p.ell,
            // A generator of F_p^* lies outside every proper subgroup, so g*<omega_n> misses H.
            shift: Fp::GENERATOR,
            omega_n: Fp::root_of_unity(p.log_k + p.log_blowup),
            omega_k: Fp::root_of_unity(p.log_k),
        }
    }

    pub fn eta(&self, j: usize) -> Fp {
        self.shift * self.omega_n.pow(j as u64)
    }

    /// Values on H (k of them) -> (coefficients, codeword).
    pub fn encode(&self, values: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
        assert_eq!(values.len(), self.k);
        let mut coeffs = values.to_vec();
        intt(&mut coeffs);
        let mut code = coeffs.clone();
        code.resize(self.n, Fp::ZERO);
        coset_ntt(&mut code, self.shift);
        (coeffs, code)
    }
}

/// Horner evaluation.
pub(crate) fn eval(coeffs: &[Fp], x: Fp) -> Fp {
    coeffs.iter().rev().fold(Fp::ZERO, |acc, &c| acc * x + c)
}

/// The Fiat-Shamir protocol shared by prover and verifier: what is absorbed, and in
/// which order challenges are drawn.
pub(crate) mod protocol {
    use redline_crypto::rng::HashRng;
    use redline_crypto::transcript::Transcript;
    use redline_crypto::{Digest, Fp};

    use crate::{Params, VectorCommitment};

    pub fn start(params: &Params, statement: &[u8], externals: &[&VectorCommitment], root_u: &Digest) -> Transcript {
        let mut t = Transcript::new(b"redline-ligero-v1");
        t.absorb(b"params", &params.to_bytes());
        t.absorb(b"statement", statement);
        for e in externals {
            t.absorb(b"external", &e.to_bytes());
        }
        t.absorb(b"matrix", root_u);
        t
    }

    /// `len` challenges from one squeeze, expanded with SHA-256 in counter mode.
    pub fn expand(t: &mut Transcript, label: &[u8], len: usize) -> Vec<Fp> {
        HashRng::from_seed(t.squeeze(label)).fps(len)
    }

    /// `count` distinct column indices.
    pub fn columns(t: &mut Transcript, n: usize, count: usize) -> Vec<usize> {
        let mut seen = vec![false; n];
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            for j in t.challenge_indices(b"columns", n, count) {
                if !seen[j] && out.len() < count {
                    seen[j] = true;
                    out.push(j);
                }
            }
        }
        out
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) const SMALL: Params = Params { log_k: 6, ell: 16, log_blowup: 2, t: 20, sigma: 2 };

    #[test]
    fn default_params_are_valid() {
        Params::DEFAULT.validate().unwrap();
        SMALL.validate().unwrap();
        assert_eq!(Params::DEFAULT.proofs_per_commitment(), 10);
        assert!(Params { ell: 60, ..SMALL }.validate().is_err(), "ell + t > k leaves too little randomness");
    }

    #[test]
    fn codewords_are_low_degree_and_match_values_on_h() {
        let code = Code::new(&SMALL);
        let values: Vec<Fp> = (0..code.k as u64).map(|i| Fp::new(i * i + 3)).collect();
        let (coeffs, word) = code.encode(&values);
        for (s, &v) in values.iter().enumerate() {
            assert_eq!(eval(&coeffs, code.omega_k.pow(s as u64)), v);
        }
        for j in [0, 1, 77, code.n - 1] {
            assert_eq!(word[j], eval(&coeffs, code.eta(j)));
        }
    }

    #[test]
    fn evaluation_domain_misses_h() {
        let code = Code::new(&SMALL);
        let h: Vec<Fp> = (0..code.k as u64).map(|s| code.omega_k.pow(s)).collect();
        assert!((0..code.n).all(|j| !h.contains(&code.eta(j))));
    }
}
