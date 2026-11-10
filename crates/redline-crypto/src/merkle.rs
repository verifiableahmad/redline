//! Binary Merkle trees over SHA-256, with domain separation (as in RFC 6962):
//! leaves hash as H(0x00 || data), internal nodes as H(0x01 || left || right). So a leaf
//! can never be confused with a node. Trees are padded to a power of two with a
//! distinct H(0x02) leaf, which no real leaf can equal.

use crate::sha256::{Digest, Sha256, sha256};

pub fn leaf_hash(data: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(&[0x00]);
    h.update(data);
    h.finalize()
}

fn node_hash(left: &Digest, right: &Digest) -> Digest {
    let mut h = Sha256::new();
    h.update(&[0x01]);
    h.update(left);
    h.update(right);
    h.finalize()
}

fn pad_leaf() -> Digest {
    sha256(&[0x02])
}

pub struct MerkleTree {
    /// `levels[0]` are the (padded) leaf digests; the last level is `[root]`.
    levels: Vec<Vec<Digest>>,
    len: usize,
}

impl MerkleTree {
    /// Build over leaf digests (from [`leaf_hash`]). Panics on zero leaves.
    pub fn new(leaves: Vec<Digest>) -> MerkleTree {
        assert!(!leaves.is_empty(), "a Merkle tree needs at least one leaf");
        let len = leaves.len();
        let mut level = leaves;
        level.resize(len.next_power_of_two(), pad_leaf());
        let mut levels = vec![level];
        while levels.last().unwrap().len() > 1 {
            let next = levels.last().unwrap().as_chunks::<2>().0.iter().map(|[l, r]| node_hash(l, r)).collect();
            levels.push(next);
        }
        MerkleTree { levels, len }
    }

    pub fn from_data<D: AsRef<[u8]>>(items: &[D]) -> MerkleTree {
        MerkleTree::new(items.iter().map(|d| leaf_hash(d.as_ref())).collect())
    }

    pub fn root(&self) -> Digest {
        self.levels.last().unwrap()[0]
    }

    /// Number of real (unpadded) leaves.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    /// Sibling digests from the leaf up to (not including) the root.
    pub fn open(&self, index: usize) -> Vec<Digest> {
        assert!(index < self.len, "leaf {index} out of range");
        let mut i = index;
        self.levels[..self.levels.len() - 1]
            .iter()
            .map(|level| {
                let sibling = level[i ^ 1];
                i >>= 1;
                sibling
            })
            .collect()
    }
}

/// Check that `leaf` (a leaf digest) sits at `index` in a tree of `len` leaves with `root`.
pub fn verify(root: &Digest, len: usize, index: usize, leaf: &Digest, path: &[Digest]) -> bool {
    if index >= len || path.len() != len.next_power_of_two().trailing_zeros() as usize {
        return false;
    }
    let mut acc = *leaf;
    let mut i = index;
    for sibling in path {
        acc = if i & 1 == 0 { node_hash(&acc, sibling) } else { node_hash(sibling, &acc) };
        i >>= 1;
    }
    acc == *root
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_leaf_opens() {
        for n in 1..=17 {
            let data: Vec<Vec<u8>> = (0..n).map(|i| vec![i as u8; i % 5 + 1]).collect();
            let tree = MerkleTree::from_data(&data);
            for (i, d) in data.iter().enumerate() {
                assert!(verify(&tree.root(), n, i, &leaf_hash(d), &tree.open(i)), "n={n} i={i}");
            }
        }
    }

    #[test]
    fn rejects_tampering() {
        let data: Vec<[u8; 1]> = (0..6u8).map(|i| [i]).collect();
        let tree = MerkleTree::from_data(&data);
        let (root, path) = (tree.root(), tree.open(2));
        let leaf = leaf_hash(&data[2]);
        assert!(verify(&root, 6, 2, &leaf, &path));
        assert!(!verify(&root, 6, 2, &leaf_hash(&[9]), &path), "wrong leaf");
        assert!(!verify(&root, 6, 3, &leaf, &path), "wrong index");
        assert!(!verify(&root, 6, 6, &leaf, &path), "index past the end");
        assert!(!verify(&root, 6, 2, &leaf, &path[1..]), "short path");
        let mut bad = path.clone();
        bad[1][0] ^= 1;
        assert!(!verify(&root, 6, 2, &leaf, &bad), "corrupt sibling");
        // A padding slot's genuine path still hashes to the root, so it's the length check
        // that stops it being opened; and H(0x02) can't equal any H(0x00 || data) leaf.
        let mut i = 6;
        let pad_path: Vec<Digest> = tree.levels[..tree.levels.len() - 1]
            .iter()
            .map(|level| {
                let s = level[i ^ 1];
                i >>= 1;
                s
            })
            .collect();
        assert!(!verify(&root, 6, 6, &pad_leaf(), &pad_path), "padding slot");
    }

    #[test]
    fn leaves_and_nodes_are_domain_separated() {
        // A two-leaf root must differ from the leaf hash of the concatenated children.
        let tree = MerkleTree::from_data(&[b"a", b"b"]);
        let (l, r) = (leaf_hash(b"a"), leaf_hash(b"b"));
        assert_ne!(tree.root(), leaf_hash(&[l, r].concat()));
    }
}
