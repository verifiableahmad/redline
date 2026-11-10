//! A deterministic generator: SHA-256 in counter mode, block_i = H(0x20 || seed || i).
//!
//! Seeded from the OS for secret randomness (masks, salts), or from a transcript
//! squeeze to expand one challenge into many. As a PRF this rests on SHA-256 only.

use crate::field::{Fp, P};
use crate::sha256::{Digest, Sha256};

pub struct HashRng {
    seed: Digest,
    counter: u64,
    buf: Digest,
    pos: usize,
}

impl HashRng {
    pub fn from_seed(seed: Digest) -> HashRng {
        HashRng { seed, counter: 0, buf: [0; 32], pos: 32 }
    }

    pub fn from_os() -> HashRng {
        HashRng::from_seed(crate::os_random())
    }

    fn refill(&mut self) {
        let mut h = Sha256::new();
        h.update(&[0x20]);
        h.update(&self.seed);
        h.update(&self.counter.to_le_bytes());
        self.buf = h.finalize();
        self.counter += 1;
        self.pos = 0;
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        for b in out {
            if self.pos == 32 {
                self.refill();
            }
            *b = self.buf[self.pos];
            self.pos += 1;
        }
    }

    pub fn bytes32(&mut self) -> [u8; 32] {
        let mut out = [0; 32];
        self.fill(&mut out);
        out
    }

    /// Uniform in F_p by rejection (probability 2^-32 per draw).
    pub fn fp(&mut self) -> Fp {
        loop {
            let mut b = [0u8; 8];
            self.fill(&mut b);
            let v = u64::from_le_bytes(b);
            if v < P {
                return Fp::new(v);
            }
        }
    }

    pub fn fps(&mut self, n: usize) -> Vec<Fp> {
        (0..n).map(|_| self.fp()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deterministic_per_seed() {
        let (mut a, mut b, mut c) = (HashRng::from_seed([1; 32]), HashRng::from_seed([1; 32]), HashRng::from_seed([2; 32]));
        let (x, y, z) = (a.fps(10), b.fps(10), c.fps(10));
        assert_eq!(x, y);
        assert_ne!(x, z);
    }

    #[test]
    fn fill_crosses_blocks() {
        let mut a = HashRng::from_seed([3; 32]);
        let mut one = [0u8; 100];
        a.fill(&mut one);
        let mut b = HashRng::from_seed([3; 32]);
        let mut parts = [0u8; 100];
        b.fill(&mut parts[..7]);
        b.fill(&mut parts[7..70]);
        b.fill(&mut parts[70..]);
        assert_eq!(one, parts);
    }
}
