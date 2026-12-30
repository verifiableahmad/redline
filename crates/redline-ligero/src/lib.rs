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
//! Each prover polynomial is masked by committed rows. The prover then grinds a
//! proof-of-work nonce (`pow_bits` leading zero bits), and only after that are t random
//! columns drawn, opened and checked against every test. The work makes each attempt
//! at a lucky set of columns cost 2^pow_bits hashes, which a cheating prover would
//! otherwise get for the price of re-salting one leaf.
//!
//! Randomness. Each proof draws its own from the operating system (`HashRng::from_os`
//! in `prove`): the random slots of its rows, its mask rows and its column salts. None of
//! it derives from a commitment's seed, so masks never repeat across proofs. A vector
//! commitment's randomness (its rows' random slots and salts) comes from its seed, which
//! the caller draws from the OS once and keeps secret: that is what lets the lab open
//! the same commitment in later proofs. `zk_tests` checks that each source is present.
//!
//! Soundness is derived in [`Params::soundness_bits`]. Zero-knowledge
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
    /// Leading zero bits of the proof-of-work hash before the column challenge.
    pub pow_bits: u32,
}

/// The least [`Params::soundness_bits`] a verifier should accept.
pub const TARGET_BITS: f64 = 128.0;

impl Params {
    /// 128 bits (docs/PLAN.md §6.2): 361 columns give about 108, and 20 bits of work the
    /// rest. That leaves floor(2048 / 361) = 5 proofs per weight commitment.
    pub const DEFAULT: Params = Params { log_k: 12, ell: 2048, log_blowup: 2, t: 361, sigma: 3, pow_bits: 20 };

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
        if self.pow_bits > MAX_POW_BITS {
            return Err(format!("pow_bits = {}, at most {MAX_POW_BITS}", self.pow_bits));
        }
        Ok(())
    }

    /// Bits of soundness against a prover that grinds Fiat-Shamir offline: it expects to
    /// spend about 2^bits hashes for each false proof that verifies. Merkle binding and
    /// the random-oracle model for SHA-256 are assumed; this counts the rest.
    ///
    /// Conservative: it uses the proximity lemma of the original Ligero analysis (Ames et
    /// al., CCS '17, Lemma 4.2), which holds for a matrix e < d/4 from the code, where
    /// d = n - k + 1. Later proximity-gap results allow larger e and so fewer columns.
    /// - Columns. A matrix e-far from the code passes the code test at a random column
    ///   with probability 1 - e/n. If it is e-close but its decoded rows break a linear
    ///   or quadratic constraint, the prover's polynomial (degree < 2k) differs from the
    ///   true one, so they agree on fewer than 2k points: a column passes with
    ///   probability at most (e + 2k)/n. t columns raise the worse of the two to the t.
    /// - Grinding. Re-salting one leaf gives fresh columns, so a prover can retry; the
    ///   proof of work makes each retry cost 2^pow_bits hashes.
    /// - Field. Each repetition of each test draws its challenges from F_p, and is
    ///   fooled with probability at most n/p (Lemma 4.2's (e+1)/p for the code test, and
    ///   less for the others). Three tests, sigma repetitions each.
    pub fn soundness_bits(&self) -> f64 {
        let (k, n) = (self.k() as f64, self.n() as f64);
        let e = ((n - k) / 4.0).floor(); // largest e < d/4, with d = n - k + 1
        let per_column = (1.0 - e / n).max((e + 2.0 * k) / n);
        let columns = (-(self.t as f64) * per_column.log2()).max(0.0) + self.pow_bits as f64;
        let field = self.sigma as f64 * ((redline_crypto::field::P as f64).log2() - n.log2()) - 3f64.log2();
        // -log2(2^-columns + 2^-field)
        columns.min(field) - (1.0 + (-(columns - field).abs()).exp2()).log2()
    }

    /// Proofs a weight commitment supports before its openings could reveal the weights.
    pub fn proofs_per_commitment(&self) -> usize {
        (self.k() - self.ell) / self.t
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [self.log_k as u64, self.ell as u64, self.log_blowup as u64, self.t as u64, self.sigma as u64, self.pow_bits as u64]
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect()
    }
}

/// Grinding costs the prover 2^pow_bits hashes; past this it is no longer a parameter
/// anyone would pick.
pub const MAX_POW_BITS: u32 = 40;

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
    use redline_crypto::sha256::Sha256;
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

    /// The proof of work: a nonce whose hash with this point of the transcript has
    /// `bits` leading zero bits. It is absorbed, so the columns depend on it.
    pub fn grind(t: &mut Transcript, bits: u32) -> u64 {
        first_nonce(t, bits, true)
    }

    /// The first nonce whose work checks (`ok`) or fails (`!ok`), absorbed as in [`grind`].
    /// A failing one lets tests make a proof that is right in every way but the work.
    pub(crate) fn first_nonce(t: &mut Transcript, bits: u32, ok: bool) -> u64 {
        let challenge = t.squeeze(b"pow");
        let nonce = (0..).find(|&n| pow_ok(&challenge, n, bits) == ok).unwrap();
        t.absorb(b"pow-nonce", &nonce.to_le_bytes());
        nonce
    }

    /// The verifier's side of [`grind`].
    pub fn check_work(t: &mut Transcript, bits: u32, nonce: u64) -> bool {
        let challenge = t.squeeze(b"pow");
        t.absorb(b"pow-nonce", &nonce.to_le_bytes());
        pow_ok(&challenge, nonce, bits)
    }

    fn pow_ok(challenge: &Digest, nonce: u64, bits: u32) -> bool {
        let mut h = Sha256::new();
        h.update(challenge);
        h.update(&nonce.to_le_bytes());
        let d = h.finalize();
        u128::from_be_bytes(d[..16].try_into().unwrap()).leading_zeros() >= bits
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

    pub(crate) const SMALL: Params = Params { log_k: 6, ell: 16, log_blowup: 2, t: 20, sigma: 2, pow_bits: 4 };

    #[test]
    fn default_params_are_valid() {
        Params::DEFAULT.validate().unwrap();
        SMALL.validate().unwrap();
        assert_eq!(Params::DEFAULT.proofs_per_commitment(), 5);
        assert!(Params { ell: 60, ..SMALL }.validate().is_err(), "ell + t > k leaves too little randomness");
    }

    /// The figures docs/PLAN.md §6.2 quotes.
    #[test]
    fn soundness_matches_the_derivation() {
        let old = Params { t: 189, pow_bits: 0, ..Params::DEFAULT };
        assert!((old.soundness_bits() - 56.6).abs() < 0.1, "{}", old.soundness_bits());
        let d = Params::DEFAULT.soundness_bits();
        assert!((TARGET_BITS..128.5).contains(&d), "{d}");
        // Each piece moves it the right way.
        assert!(Params { t: 360, ..Params::DEFAULT }.soundness_bits() < TARGET_BITS);
        assert_eq!(Params { pow_bits: 21, ..Params::DEFAULT }.soundness_bits().round(), d.round() + 1.0);
        assert!(Params { sigma: 1, ..Params::DEFAULT }.soundness_bits() < 50.0, "one repetition: the field term dominates");
        // Rate 1/2 leaves the quadratic check no room: columns prove nothing.
        assert!(Params { log_blowup: 1, ..Params::DEFAULT }.soundness_bits() <= 20.0 + 1e-9);
        assert!(Params { log_k: 2, ell: 1, log_blowup: 1, t: 1, sigma: 1, pow_bits: 1 }.soundness_bits() < 5.0);
    }

    #[test]
    fn work_is_needed_and_checked() {
        use redline_crypto::transcript::Transcript;
        let mut t = Transcript::new(b"pow");
        let nonce = protocol::grind(&mut t.clone(), 12);
        assert!(protocol::check_work(&mut t.clone(), 12, nonce));
        // Some nonce below it fails, or it wouldn't be the first.
        assert!((0..nonce).all(|n| !protocol::check_work(&mut t.clone(), 12, n)));
        let after = |n| {
            let mut t = t.clone();
            protocol::check_work(&mut t, 12, n);
            t.squeeze(b"next")
        };
        assert_ne!(after(nonce), after(nonce + 1), "the nonce is absorbed");
        let _ = t.squeeze(b"x");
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
