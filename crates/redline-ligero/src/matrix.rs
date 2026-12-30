//! Committed matrices: rows encoded, columns hashed with a salt under a Merkle tree.

use redline_crypto::merkle::{self, MerkleTree, leaf_hash};
use redline_crypto::rng::HashRng;
use redline_crypto::{Digest, Fp};

use crate::proof::ColumnOpening;
use crate::{Code, Params};

pub(crate) struct Matrix {
    /// `[row]`: polynomial coefficients (k).
    pub coeffs: Vec<Vec<Fp>>,
    /// `[row]`: codeword (n).
    pub code: Vec<Vec<Fp>>,
    salts: Vec<[u8; 32]>,
    tree: MerkleTree,
}

/// Leaf for column j: H(0x00 || salt || values), so unopened siblings reveal nothing.
pub(crate) fn column_leaf(salt: &[u8; 32], values: &[Fp]) -> Digest {
    let mut bytes = salt.to_vec();
    bytes.extend(values.iter().flat_map(|v| v.value().to_le_bytes()));
    leaf_hash(&bytes)
}

/// A row: `msg` (<= ell values, zero-padded) on the message points, randomness elsewhere.
pub(crate) fn data_row(code: &Code, msg: &[Fp], rng: &mut HashRng) -> Vec<Fp> {
    assert!(msg.len() <= code.ell);
    let mut row = msg.to_vec();
    row.resize(code.ell, Fp::ZERO);
    row.extend(rng.fps(code.k - code.ell));
    row
}

impl Matrix {
    /// Commit rows given by their values on H.
    pub fn commit(code: &Code, rows: Vec<Vec<Fp>>, rng: &mut HashRng) -> Matrix {
        let (coeffs, words): (Vec<_>, Vec<_>) = rows.iter().map(|r| code.encode(r)).unzip();
        let salts: Vec<[u8; 32]> = (0..code.n).map(|_| rng.bytes32()).collect();
        Matrix::from_parts(coeffs, words, salts)
    }

    /// Commit codewords as they are. Honest callers go through [`Matrix::commit`]; tests
    /// use this to build matrices that are not what their coefficients encode.
    pub(crate) fn from_parts(coeffs: Vec<Vec<Fp>>, code: Vec<Vec<Fp>>, salts: Vec<[u8; 32]>) -> Matrix {
        let leaves = (0..salts.len()).map(|j| column_leaf(&salts[j], &code.iter().map(|w| w[j]).collect::<Vec<_>>())).collect();
        Matrix { coeffs, code, salts, tree: MerkleTree::new(leaves) }
    }

    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    pub fn open(&self, j: usize) -> ColumnOpening {
        ColumnOpening { values: self.code.iter().map(|w| w[j]).collect(), salt: self.salts[j], path: self.tree.open(j) }
    }
}

pub(crate) fn verify_opening(root: &Digest, n: usize, j: usize, rows: usize, op: &ColumnOpening) -> bool {
    op.values.len() == rows && merkle::verify(root, n, j, &column_leaf(&op.salt, &op.values), &op.path)
}

/// A public commitment to a vector of field elements: the guard's weights (`C_G` in
/// docs/PLAN.md) or a private input such as a counterexample suffix (its `h`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VectorCommitment {
    pub params: Params,
    pub root: Digest,
    /// Number of committed values.
    pub count: usize,
}

impl VectorCommitment {
    pub fn rows(&self) -> usize {
        self.count.div_ceil(self.params.ell)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.params.to_bytes();
        out.extend(self.root);
        out.extend((self.count as u64).to_le_bytes());
        out
    }
}

/// The prover's side of a commitment. Everything derives from the values and a seed, so
/// storing those two is enough to prove again later, or to open the commitment.
pub struct VectorSecret {
    pub values: Vec<Fp>,
    pub seed: [u8; 32],
    pub(crate) matrix: Matrix,
}

/// Commit to `values` with randomness from `seed` (use OS randomness in practice).
/// Opening is revealing `values` and `seed`: anyone can recompute the root.
pub fn commit_vector(params: Params, values: &[Fp], seed: [u8; 32]) -> Result<(VectorCommitment, VectorSecret), String> {
    params.validate()?;
    let code = Code::new(&params);
    let mut rng = HashRng::from_seed(seed);
    if values.is_empty() {
        return Err("nothing to commit".into());
    }
    let rows = values.chunks(params.ell).map(|chunk| data_row(&code, chunk, &mut rng)).collect();
    let matrix = Matrix::commit(&code, rows, &mut rng);
    let commitment = VectorCommitment { params, root: matrix.root(), count: values.len() };
    Ok((commitment, VectorSecret { values: values.to_vec(), seed, matrix }))
}
