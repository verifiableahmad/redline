//! Cryptographic primitives for the proof system (docs/PLAN.md §6, R3), written from scratch.
//!
//! None of this is audited or constant-time. It is for research and learning: correct
//! by test, not hardened against side channels.

pub mod ext;
pub mod field;
pub mod merkle;
pub mod ntt;
pub mod rng;
pub mod sha256;
pub mod transcript;
pub mod xmss;

pub use ext::Fp3;
pub use field::Fp;
pub use sha256::{Digest, sha256};

/// `N` bytes from the operating system's CSPRNG, for salts and blinding.
pub fn os_random<const N: usize>() -> [u8; N] {
    use std::io::Read;
    let mut buf = [0u8; N];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut buf))
        .expect("reading /dev/urandom");
    buf
}

/// Hash commitment `H(0x03 || salt || data)`. Binding by collision resistance; hiding
/// (in the random-oracle model) as long as the 32-byte salt is secret and random.
pub fn commit(salt: &[u8; 32], data: &[u8]) -> Digest {
    let mut h = sha256::Sha256::new();
    h.update(&[0x03]);
    h.update(salt);
    h.update(data);
    h.finalize()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn os_random_is_not_constant() {
        assert_ne!(os_random::<32>(), os_random::<32>());
    }

    #[test]
    fn commitments_depend_on_salt_and_data() {
        let (s1, s2) = ([1u8; 32], [2u8; 32]);
        assert_ne!(commit(&s1, b"x"), commit(&s2, b"x"));
        assert_ne!(commit(&s1, b"x"), commit(&s1, b"y"));
        assert_eq!(commit(&s1, b"x"), commit(&s1, b"x"));
    }
}
