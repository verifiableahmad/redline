//! Fiat-Shamir transcript over SHA-256.
//!
//! The prover and verifier feed the same messages in the same order; challenges are
//! hashes of everything absorbed so far, so the prover can't pick them. Every message
//! is framed with its label and length, so two different message sequences never hash
//! the same way. A challenge is also absorbed back, so later challenges depend on it.
//!
//! ```text
//! new(domain):          state = H(0x10 || "redline-transcript-v0" || frame(domain))
//! absorb(label, data):  state = H(0x11 || state || frame(label) || frame(data))
//! squeeze(label):       out   = H(0x12 || state || frame(label));  state = H(0x13 || state || out)
//! frame(m) = u64_le(|m|) || m
//! ```

use crate::ext::Fp3;
use crate::field::{Fp, P};
use crate::sha256::{Digest, Sha256};

#[derive(Clone)]
pub struct Transcript {
    state: Digest,
}

fn frame(h: &mut Sha256, m: &[u8]) {
    h.update(&(m.len() as u64).to_le_bytes());
    h.update(m);
}

impl Transcript {
    pub fn new(domain: &[u8]) -> Transcript {
        let mut h = Sha256::new();
        h.update(&[0x10]);
        h.update(b"redline-transcript-v0");
        frame(&mut h, domain);
        Transcript { state: h.finalize() }
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        let mut h = Sha256::new();
        h.update(&[0x11]);
        h.update(&self.state);
        frame(&mut h, label);
        frame(&mut h, data);
        self.state = h.finalize();
    }

    pub fn absorb_fps(&mut self, label: &[u8], xs: &[Fp]) {
        let bytes: Vec<u8> = xs.iter().flat_map(|x| x.value().to_le_bytes()).collect();
        self.absorb(label, &bytes);
    }

    pub fn absorb_fp3s(&mut self, label: &[u8], xs: &[Fp3]) {
        let flat: Vec<Fp> = xs.iter().flat_map(|x| x.0).collect();
        self.absorb_fps(label, &flat);
    }

    pub fn squeeze(&mut self, label: &[u8]) -> Digest {
        let mut h = Sha256::new();
        h.update(&[0x12]);
        h.update(&self.state);
        frame(&mut h, label);
        let out = h.finalize();
        let mut r = Sha256::new();
        r.update(&[0x13]);
        r.update(&self.state);
        r.update(&out);
        self.state = r.finalize();
        out
    }

    /// Uniform in F_p, by rejection: take the first 8-byte chunk below p. Each chunk is
    /// rejected with probability 2^-32, so running out of chunks is negligible.
    pub fn challenge_fp(&mut self, label: &[u8]) -> Fp {
        loop {
            let out = self.squeeze(label);
            for chunk in out.as_chunks::<8>().0 {
                let v = u64::from_le_bytes(*chunk);
                if v < P {
                    return Fp::new(v);
                }
            }
        }
    }

    pub fn challenge_fp3(&mut self, label: &[u8]) -> Fp3 {
        Fp3([self.challenge_fp(label), self.challenge_fp(label), self.challenge_fp(label)])
    }

    /// `count` indices uniform in `0..n`, by rejection sampling against a multiple of n.
    pub fn challenge_indices(&mut self, label: &[u8], n: usize, count: usize) -> Vec<usize> {
        assert!(n > 0);
        let n = n as u64;
        let limit = u64::MAX - u64::MAX % n; // values >= limit would bias toward small indices
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            for chunk in self.squeeze(label).as_chunks::<8>().0 {
                let v = u64::from_le_bytes(*chunk);
                if v < limit && out.len() < count {
                    out.push((v % n) as usize);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_messages_same_challenges() {
        let run = |msgs: &[(&[u8], &[u8])]| {
            let mut t = Transcript::new(b"test");
            msgs.iter().for_each(|(l, d)| t.absorb(l, d));
            t.challenge_fp(b"c")
        };
        let base = run(&[(b"a", b"1"), (b"b", b"2")]);
        assert_eq!(base, run(&[(b"a", b"1"), (b"b", b"2")]));
        assert_ne!(base, run(&[(b"a", b"1"), (b"b", b"3")]), "data matters");
        assert_ne!(base, run(&[(b"b", b"2"), (b"a", b"1")]), "order matters");
        // Framing: moving bytes between label and data changes the transcript.
        assert_ne!(run(&[(b"ab", b"c")]), run(&[(b"a", b"bc")]));
    }

    #[test]
    fn domain_separates() {
        let (mut a, mut b) = (Transcript::new(b"x"), Transcript::new(b"y"));
        assert_ne!(a.squeeze(b"c"), b.squeeze(b"c"));
    }

    #[test]
    fn successive_challenges_differ() {
        let mut t = Transcript::new(b"t");
        let (c1, c2) = (t.challenge_fp3(b"c"), t.challenge_fp3(b"c"));
        assert_ne!(c1, c2);
    }

    /// With n = 3*2^62, plain `v % n` would land in [0, 2^62) half the time instead of a third.
    #[test]
    fn indices_are_unbiased_for_huge_n() {
        let n = 3usize << 62;
        let idx = Transcript::new(b"big").challenge_indices(b"q", n, 3000);
        let low = idx.iter().filter(|&&i| i < 1 << 62).count() as f64 / 3000.0;
        assert!((low - 1.0 / 3.0).abs() < 0.05, "fraction in the lowest third: {low}");
    }

    #[test]
    fn indices_are_in_range_and_spread() {
        let mut t = Transcript::new(b"idx");
        let idx = t.challenge_indices(b"q", 10, 10_000);
        assert!(idx.iter().all(|&i| i < 10));
        let mut counts = [0usize; 10];
        idx.iter().for_each(|&i| counts[i] += 1);
        assert!(counts.iter().all(|&c| (800..1200).contains(&c)), "counts {counts:?}");
    }
}
