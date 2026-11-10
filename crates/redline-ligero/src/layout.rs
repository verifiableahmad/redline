//! Where each circuit variable lives in the two matrices, and the linear system the
//! linear test checks.
//!
//! External matrices, in [`EXTERNAL`] order: the weights, then (if the circuit has any)
//! the committed input, ell values per row. Proof matrix U, top to bottom:
//!
//! ```text
//! [ Wit rows ][ Bit rows ][ X rows ][ Y rows ][ Z rows = Prod ][ masks: 5 per repetition ]
//! ```
//!
//! Gate g's inputs are copied into X[g] and Y[g] (two linear constraints each), and its
//! output *is* Z[g]. So the quadratic test checks X * Y = Z entrywise, row by row, and B * B = B on
//! the bit rows.

use redline_circuit::{ConstraintSystem, SPACES, Space, Var};
use redline_crypto::Fp;

use crate::{Params, VectorCommitment};

/// The spaces committed outside the proof, in order. Their matrices come first in every
/// global row index: external 0 (weights), external 1 (input), then U.
pub(crate) const EXTERNAL: [Space; 2] = [Space::Weight, Space::Input];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mat {
    Ext(usize),
    U,
}

/// Check the external commitments against the circuit: weights always, the input
/// commitment exactly when the circuit has input variables.
pub(crate) fn check_externals(params: &Params, cs: &ConstraintSystem, ext: &[&VectorCommitment]) -> Result<(), String> {
    if ext.is_empty() || ext.len() > EXTERNAL.len() {
        return Err("expected the weight commitment, and an input commitment if the circuit has inputs".into());
    }
    for (i, space) in EXTERNAL.iter().enumerate() {
        let needed = cs.num[*space as usize];
        match ext.get(i) {
            Some(c) if c.params != *params => return Err(format!("{space:?} commitment uses other parameters")),
            Some(c) if c.count != needed => {
                return Err(format!("{space:?} commitment holds {} values, the circuit needs {needed}", c.count));
            }
            None if needed > 0 => return Err(format!("the circuit needs a {space:?} commitment")),
            _ => {}
        }
    }
    Ok(())
}

pub(crate) struct Layout {
    pub ell: usize,
    /// Rows of each external matrix.
    pub ext_rows: Vec<usize>,
    wit_rows: usize,
    bit_rows: usize,
    mul_rows: usize,
    /// Rows before the masks.
    pub data_rows: usize,
    pub sigma: usize,
}

/// The five mask rows of one repetition.
pub(crate) struct MaskRows {
    pub code: usize,
    pub lin_a: usize,
    pub lin_b: usize,
    pub quad_a: usize,
    pub quad_b: usize,
}

impl Layout {
    pub fn new(cs: &ConstraintSystem, ell: usize, ext_rows: Vec<usize>, sigma: usize) -> Layout {
        let rows = |n: usize| n.div_ceil(ell);
        let (wit_rows, bit_rows, mul_rows) = (rows(cs.num[1]), rows(cs.num[2]), rows(cs.num[3]));
        Layout { ell, ext_rows, wit_rows, bit_rows, mul_rows, data_rows: wit_rows + bit_rows + 3 * mul_rows, sigma }
    }

    /// Rows across all external matrices: the global index of U's first row.
    pub fn ext_total(&self) -> usize {
        self.ext_rows.iter().sum()
    }

    pub fn u_rows(&self) -> usize {
        self.data_rows + 5 * self.sigma
    }

    fn bit_base(&self) -> usize {
        self.wit_rows
    }

    fn x_base(&self) -> usize {
        self.wit_rows + self.bit_rows
    }

    fn y_base(&self) -> usize {
        self.x_base() + self.mul_rows
    }

    fn z_base(&self) -> usize {
        self.y_base() + self.mul_rows
    }

    /// (matrix, row, slot) of a variable.
    pub fn pos(&self, v: Var) -> (Mat, usize, usize) {
        let (i, ell) = (v.idx as usize, self.ell);
        match v.space {
            Space::Weight => (Mat::Ext(0), i / ell, i % ell),
            Space::Input => (Mat::Ext(1), i / ell, i % ell),
            Space::Wit => (Mat::U, i / ell, i % ell),
            Space::Bit => (Mat::U, self.bit_base() + i / ell, i % ell),
            Space::Prod => (Mat::U, self.z_base() + i / ell, i % ell),
        }
    }

    pub fn x_pos(&self, g: usize) -> (Mat, usize, usize) {
        (Mat::U, self.x_base() + g / self.ell, g % self.ell)
    }

    pub fn y_pos(&self, g: usize) -> (Mat, usize, usize) {
        (Mat::U, self.y_base() + g / self.ell, g % self.ell)
    }

    pub fn masks(&self, rep: usize) -> MaskRows {
        let base = self.data_rows + 5 * rep;
        MaskRows { code: base, lin_a: base + 1, lin_b: base + 2, quad_a: base + 3, quad_b: base + 4 }
    }

    /// (x, y, z) row triples for the quadratic test: gate rows, then each bit row with itself.
    pub fn quad_triples(&self) -> Vec<(usize, usize, usize)> {
        let gates = (0..self.mul_rows).map(|i| (self.x_base() + i, self.y_base() + i, self.z_base() + i));
        let bits = (0..self.bit_rows).map(|i| (self.bit_base() + i, self.bit_base() + i, self.bit_base() + i));
        gates.chain(bits).collect()
    }

    /// The data rows of U (no masks), as values on the message slots.
    pub fn u_messages(&self, cs: &ConstraintSystem, vals: &[Vec<Fp>; SPACES]) -> Vec<Vec<Fp>> {
        let chunks = |v: &[Fp], rows: usize| -> Vec<Vec<Fp>> {
            (0..rows).map(|r| v[(r * self.ell).min(v.len())..((r + 1) * self.ell).min(v.len())].to_vec()).collect()
        };
        let get = |v: Var| vals[v.space as usize][v.idx as usize];
        let xs: Vec<Fp> = cs.mults.iter().map(|m| get(m.a)).collect();
        let ys: Vec<Fp> = cs.mults.iter().map(|m| get(m.b)).collect();
        let mut rows = chunks(&vals[Space::Wit as usize], self.wit_rows);
        rows.extend(chunks(&vals[Space::Bit as usize], self.bit_rows));
        rows.extend(chunks(&xs, self.mul_rows));
        rows.extend(chunks(&ys, self.mul_rows));
        rows.extend(chunks(&vals[Space::Prod as usize], self.mul_rows));
        rows
    }
}

/// r^TA for the full linear system (circuit constraints + gate-input copies), as per-row
/// coefficient vectors over the message slots of each external matrix and of U's data
/// rows, and r^Tb.
pub(crate) struct Combined {
    pub ext: Vec<Vec<Vec<Fp>>>,
    pub u: Vec<Vec<Fp>>,
    pub beta: Fp,
}

/// Number of linear constraints the linear test covers.
pub(crate) fn num_linear(cs: &ConstraintSystem) -> usize {
    cs.linear.len() + 2 * cs.mults.len()
}

pub(crate) fn combine(cs: &ConstraintSystem, layout: &Layout, r: &[Fp]) -> Combined {
    assert_eq!(r.len(), num_linear(cs));
    let mut out = Combined {
        ext: layout.ext_rows.iter().map(|&r| vec![vec![Fp::ZERO; layout.ell]; r]).collect(),
        u: vec![vec![Fp::ZERO; layout.ell]; layout.data_rows],
        beta: Fp::ZERO,
    };
    let mut add = |(m, row, slot): (Mat, usize, usize), c: Fp| match m {
        Mat::Ext(e) => out.ext[e][row][slot] += c,
        Mat::U => out.u[row][slot] += c,
    };
    let mut beta = Fp::ZERO;
    for (l, &ri) in cs.linear.iter().zip(r) {
        for &(v, c) in &l.terms {
            add(layout.pos(v), ri * c);
        }
        beta += ri * l.rhs;
    }
    // Copies: X[g] - a = 0 and Y[g] - b = 0.
    let copies = &r[cs.linear.len()..];
    for (g, m) in cs.mults.iter().enumerate() {
        let (rx, ry) = (copies[2 * g], copies[2 * g + 1]);
        add(layout.x_pos(g), rx);
        add(layout.pos(m.a), -rx);
        add(layout.y_pos(g), ry);
        add(layout.pos(m.b), -ry);
    }
    out.beta = beta;
    out
}
