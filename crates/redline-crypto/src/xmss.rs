//! Stateful hash-based signatures: WOTS+ one-time keys under an XMSS-style Merkle tree.
//!
//! Used for verdict receipts (docs/PLAN.md §6.6, mode 2). Security rests on SHA-256 alone,
//! the same assumption as the rest of the stack, so signatures add none.
//!
//! - WOTS+ (w = 16). A 32-byte digest is 64 base-16 digits plus a 3-digit checksum,
//!   67 chains in all. Signing digit b reveals step b of its chain; the verifier
//!   finishes the chain to step 15. Without the checksum anyone could advance a chain
//!   and sign a larger digit, and the checksum shrinks whenever a digit grows.
//! - Tree. Leaf i compresses one-time key i's 67 chain ends; the public key is the
//!   root. A signature carries the leaf index, the one-time signature and the
//!   authentication path.
//! - Tweakable hash. Every hash is SHA-256(pub_seed || address || data), with an
//!   address naming its exact place (key, chain, step, tree node), as in SPHINCS+
//!   "simple". This separates every call, so attacks can't target many hashes at once.
//!
//! Stateful: a leaf must never sign twice, because two WOTS+ signatures from one
//! key reveal enough chain steps to forge. [`SecretKey::sign`] advances `next`, and the
//! caller must persist it *before* releasing the signature.
//!
//! This is RFC 8391 in structure but not byte-compatible with it: no bitmasks, and
//! SPHINCS+-style addresses instead.

use crate::sha256::{Digest, Sha256, sha256};

const W: u32 = 16;
const LEN1: usize = 64;
const LEN2: usize = 3;
/// Chains per one-time signature.
pub const LEN: usize = LEN1 + LEN2;
pub const MAX_HEIGHT: u32 = 20;

const CHAIN: u32 = 0;
const LEAF: u32 = 1;
const NODE: u32 = 2;
const SECRET: u32 = 3;

/// Where a hash sits in the scheme. Each field is a big-endian u32.
#[derive(Clone, Copy, Default)]
struct Adrs {
    kind: u32,
    leaf: u32,
    chain: u32,
    step: u32,
    height: u32,
    index: u32,
}

impl Adrs {
    fn bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, v) in [self.kind, self.leaf, self.chain, self.step, self.height, self.index].iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&v.to_be_bytes());
        }
        out
    }
}

fn thash(seed: &Digest, a: Adrs, parts: &[&[u8]]) -> Digest {
    let mut h = Sha256::new();
    h.update(seed);
    h.update(&a.bytes());
    for p in parts {
        h.update(p);
    }
    h.finalize()
}

/// The 64 digits of `d`, most significant nibble first, then the checksum's 3 digits.
fn digits(d: &Digest) -> [u32; LEN] {
    let mut out = [0u32; LEN];
    for (i, b) in d.iter().enumerate() {
        out[2 * i] = (b >> 4) as u32;
        out[2 * i + 1] = (b & 15) as u32;
    }
    // At most 64 * 15 = 960 < 16^3.
    let checksum: u32 = out[..LEN1].iter().map(|&m| W - 1 - m).sum();
    for i in 0..LEN2 {
        out[LEN1 + i] = (checksum >> (4 * (LEN2 - 1 - i))) & 15;
    }
    out
}

fn chain(seed: &Digest, leaf: u32, c: u32, mut x: Digest, start: u32, steps: u32) -> Digest {
    for step in start..start + steps {
        x = thash(seed, Adrs { kind: CHAIN, leaf, chain: c, step, ..Adrs::default() }, &[&x]);
    }
    x
}

fn compress(seed: &Digest, leaf: u32, ends: &[Digest]) -> Digest {
    let parts: Vec<&[u8]> = ends.iter().map(|e| e.as_slice()).collect();
    thash(seed, Adrs { kind: LEAF, leaf, ..Adrs::default() }, &parts)
}

fn node(seed: &Digest, height: u32, index: u32, left: &Digest, right: &Digest) -> Digest {
    thash(seed, Adrs { kind: NODE, height, index, ..Adrs::default() }, &[left, right])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    pub height: u32,
    pub seed: Digest,
    pub root: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecretKey {
    pub height: u32,
    pub sk_seed: Digest,
    pub seed: Digest,
    /// The next unused leaf. Persist it before releasing a signature.
    pub next: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub leaf: u32,
    /// Randomizer for the message digest.
    pub r: Digest,
    pub wots: Vec<Digest>,
    pub auth: Vec<Digest>,
}

impl SecretKey {
    fn chain_secret(&self, leaf: u32, c: u32) -> Digest {
        thash(&self.sk_seed, Adrs { kind: SECRET, leaf, chain: c, ..Adrs::default() }, &[])
    }

    fn leaf(&self, leaf: u32) -> Digest {
        let ends: Vec<Digest> = (0..LEN as u32).map(|c| chain(&self.seed, leaf, c, self.chain_secret(leaf, c), 0, W - 1)).collect();
        compress(&self.seed, leaf, &ends)
    }

    /// Every level of the tree, leaves first.
    fn tree(&self) -> Vec<Vec<Digest>> {
        let mut levels = vec![(0..1u32 << self.height).map(|i| self.leaf(i)).collect::<Vec<_>>()];
        for h in 1..=self.height {
            let below = &levels[h as usize - 1];
            let level = (0..below.len() / 2).map(|i| node(&self.seed, h, i as u32, &below[2 * i], &below[2 * i + 1])).collect();
            levels.push(level);
        }
        levels
    }

    pub fn public(&self) -> PublicKey {
        PublicKey { height: self.height, seed: self.seed, root: self.tree()[self.height as usize][0] }
    }

    pub fn capacity(&self) -> u32 {
        1 << self.height
    }

    /// Sign with the next unused leaf, and advance `next`.
    pub fn sign(&mut self, msg: &[u8]) -> Result<Signature, String> {
        if self.next >= self.capacity() {
            return Err(format!("all {} one-time keys are used; make a new signing key", self.capacity()));
        }
        let leaf = self.next;
        self.next += 1;
        let tree = self.tree();
        let pk = PublicKey { height: self.height, seed: self.seed, root: tree[self.height as usize][0] };
        let mut h = Sha256::new();
        for part in [b"redline-xmss-r".as_slice(), &self.sk_seed, &leaf.to_be_bytes(), msg] {
            h.update(part);
        }
        let r = h.finalize();
        let d = message_digest(&pk, leaf, &r, msg);
        let wots = digits(&d).iter().enumerate().map(|(c, &b)| chain(&self.seed, leaf, c as u32, self.chain_secret(leaf, c as u32), 0, b)).collect();
        let auth = (0..self.height as usize).map(|h| tree[h][(leaf as usize >> h) ^ 1]).collect();
        Ok(Signature { leaf, r, wots, auth })
    }
}

/// Make a key from two random seeds. Takes 2^height * 67 * 15 hashes.
pub fn keygen(height: u32, sk_seed: Digest, seed: Digest) -> Result<(PublicKey, SecretKey), String> {
    if height > MAX_HEIGHT {
        return Err(format!("height {height} > {MAX_HEIGHT}"));
    }
    let sk = SecretKey { height, sk_seed, seed, next: 0 };
    Ok((sk.public(), sk))
}

fn message_digest(pk: &PublicKey, leaf: u32, r: &Digest, msg: &[u8]) -> Digest {
    let mut h = Sha256::new();
    for part in [b"redline-xmss-msg".as_slice(), &pk.seed, &pk.root, &leaf.to_be_bytes(), r, msg] {
        h.update(part);
    }
    h.finalize()
}

/// The one-time public key (its leaf) that `sig` implies for digest `d`.
fn leaf_from_signature(seed: &Digest, leaf: u32, d: &Digest, wots: &[Digest]) -> Digest {
    let ends: Vec<Digest> = digits(d).iter().zip(wots).enumerate().map(|(c, (&b, &s))| chain(seed, leaf, c as u32, s, b, W - 1 - b)).collect();
    compress(seed, leaf, &ends)
}

pub fn verify(pk: &PublicKey, msg: &[u8], sig: &Signature) -> bool {
    if pk.height > MAX_HEIGHT || sig.leaf >= 1 << pk.height || sig.wots.len() != LEN || sig.auth.len() != pk.height as usize {
        return false;
    }
    let d = message_digest(pk, sig.leaf, &sig.r, msg);
    let mut x = leaf_from_signature(&pk.seed, sig.leaf, &d, &sig.wots);
    for (h, sibling) in sig.auth.iter().enumerate() {
        let i = sig.leaf >> h;
        x = if i & 1 == 0 { node(&pk.seed, h as u32 + 1, i >> 1, &x, sibling) } else { node(&pk.seed, h as u32 + 1, i >> 1, sibling, &x) };
    }
    x == pk.root
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.leaf.to_be_bytes().to_vec();
        out.extend(self.r);
        for d in self.wots.iter().chain(&self.auth) {
            out.extend(d);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8], height: u32) -> Result<Signature, String> {
        if height > MAX_HEIGHT || bytes.len() != 4 + 32 * (1 + LEN + height as usize) {
            return Err("signature has the wrong length for this key".into());
        }
        let digest = |i: usize| -> Digest { bytes[4 + 32 * i..4 + 32 * (i + 1)].try_into().unwrap() };
        Ok(Signature {
            leaf: u32::from_be_bytes(bytes[..4].try_into().unwrap()),
            r: digest(0),
            wots: (1..=LEN).map(digest).collect(),
            auth: (LEN + 1..LEN + 1 + height as usize).map(digest).collect(),
        })
    }
}

/// A fingerprint of a public key, for naming it in receipts.
pub fn key_id(pk: &PublicKey) -> Digest {
    let mut data = b"redline-xmss-key".to_vec();
    data.extend(pk.height.to_be_bytes());
    data.extend(pk.seed);
    data.extend(pk.root);
    sha256(&data)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(height: u32) -> (PublicKey, SecretKey) {
        keygen(height, [1; 32], [2; 32]).unwrap()
    }

    #[test]
    fn every_leaf_signs_once_and_verifies() {
        let (pk, mut sk) = key(3);
        for i in 0..8u32 {
            let msg = format!("receipt {i}");
            let sig = sk.sign(msg.as_bytes()).unwrap();
            assert_eq!(sig.leaf, i);
            assert!(verify(&pk, msg.as_bytes(), &sig));
            assert_eq!(Signature::from_bytes(&sig.to_bytes(), 3).unwrap(), sig);
        }
        assert!(sk.sign(b"one too many").is_err(), "exhausted keys refuse");
    }

    #[test]
    fn rejects_tampering_anywhere() {
        let (pk, mut sk) = key(3);
        sk.next = 5; // an odd leaf, so auth paths go both ways
        let sig = sk.sign(b"benign").unwrap();
        let bytes = sig.to_bytes();
        assert!(!verify(&pk, b"flagged", &sig), "other message");
        // One byte in each region: leaf index, r, first and last chains, both ends of the path.
        for at in [3, 4, 36, 36 + 32 * 66, bytes.len() - 32 * 3, bytes.len() - 1] {
            let mut b = bytes.clone();
            b[at] ^= 1;
            let bad = Signature::from_bytes(&b, 3).unwrap();
            assert!(!verify(&pk, b"benign", &bad), "flipped byte {at}");
        }
        let (other, _) = keygen(3, [3; 32], [2; 32]).unwrap();
        assert!(!verify(&other, b"benign", &sig), "other key");
        assert!(!verify(&PublicKey { height: 4, ..pk.clone() }, b"benign", &sig), "other height");
    }

    /// Raising any message digit lowers some checksum digit. That is what stops a
    /// forger from advancing chains: it would have to run one backwards.
    #[test]
    fn checksum_blocks_raising_digits() {
        let mut rng = crate::rng::HashRng::from_seed(sha256(b"checksum"));
        for _ in 0..500 {
            let d: Digest = rng.bytes32();
            let mut raised = d;
            let r = rng.bytes32();
            let i = (r[0] % 32) as usize;
            if raised[i] == 255 {
                continue;
            }
            raised[i] += 1 + r[1] % (255 - raised[i]);
            let (a, b) = (digits(&d), digits(&raised));
            if (0..LEN1).all(|j| b[j] >= a[j]) {
                assert!((LEN1..LEN).any(|j| b[j] < a[j]), "a raised digest has a dominating checksum");
            }
        }
    }

    /// The forgery the checksum exists for: advance one chain of a real signature to
    /// sign a digest with a larger digit. The message chains then match the real key,
    /// so only the checksum chains catch it.
    #[test]
    fn rejects_an_advanced_chain() {
        let (_, sk) = key(2);
        let leaf = 1;
        let d: Digest = [0x37; 32];
        let wots: Vec<Digest> =
            digits(&d).iter().enumerate().map(|(c, &b)| chain(&sk.seed, leaf, c as u32, sk.chain_secret(leaf, c as u32), 0, b)).collect();
        assert_eq!(leaf_from_signature(&sk.seed, leaf, &d, &wots), sk.leaf(leaf));

        let mut forged_d = d;
        forged_d[0] = 0x47; // digit 0 goes from 3 to 4
        let mut forged = wots.clone();
        forged[0] = chain(&sk.seed, leaf, 0, wots[0], 3, 1);
        let (real, fake) = (digits(&d), digits(&forged_d));
        let end = |w: &[Digest], ds: &[u32; LEN], c: usize| chain(&sk.seed, leaf, c as u32, w[c], ds[c], W - 1 - ds[c]);
        assert!((0..LEN1).all(|c| end(&forged, &fake, c) == end(&wots, &real, c)), "message chains agree with the real key");
        assert_ne!(leaf_from_signature(&sk.seed, leaf, &forged_d, &forged), sk.leaf(leaf), "the checksum catches it");
    }

    #[test]
    fn keys_are_deterministic_in_their_seeds() {
        assert_eq!(key(2).0, key(2).0);
        assert_ne!(key(2).0.root, keygen(2, [9; 32], [2; 32]).unwrap().0.root);
        assert_ne!(key_id(&key(2).0), key_id(&key(3).0));
    }
}
