//! The guard's weights as circuit variables, in the canonical commitment order:
//! table, conv_bias, w1, b1, w2, b2 (the same order as the model's fields).

use redline_model::{Model, VOCAB};

use crate::shape::Shape;
use crate::{Builder, Lc, Var};

pub struct Weights {
    width: usize,
    channels: usize,
    pub table: Vec<Var>,
    pub conv_bias: Vec<Var>,
    pub w1: Vec<Var>,
    pub b1: Vec<Var>,
    pub w2: Vec<Var>,
    pub b2: Var,
    /// `[w1 >= 0]` and `[w2 >= 0]`, which pick the side in interval arithmetic.
    pub w1_nonneg: Vec<Var>,
    pub w2_nonneg: Vec<Var>,
}

impl Weights {
    pub fn table(&self, c: usize, j: usize, t: u8) -> Var {
        self.table[(c * self.width + j) * VOCAB + t as usize]
    }

    pub fn w1(&self, h: usize, c: usize) -> Var {
        self.w1[h * self.channels + c]
    }

    pub fn w1_nonneg(&self, h: usize, c: usize) -> Var {
        self.w1_nonneg[h * self.channels + c]
    }
}

/// The weights in canonical order, as committed.
pub fn values(m: &Model) -> Vec<i64> {
    m.table.iter().chain(&m.conv_bias).chain(&m.w1).chain(&m.b1).chain(&m.w2).chain([&m.b2]).map(|&v| v as i64).collect()
}

/// Allocate every weight, and range-check all but the table, which is large: circuits
/// range-check the table entries they actually use.
pub fn alloc(b: &mut Builder, shape: &Shape, model: Option<&Model>) -> Weights {
    let vals = model.map(values);
    let mut next = 0;
    let mut take = |b: &mut Builder, n: usize| -> Vec<Var> {
        let out = (0..n).map(|i| b.weight(vals.as_ref().map(|v| v[next + i]))).collect();
        next += n;
        out
    };
    let (w, c, h) = (shape.width, shape.channels, shape.hidden);
    let table = take(b, c * w * VOCAB);
    let conv_bias = take(b, c);
    let w1 = take(b, h * c);
    let b1 = take(b, h);
    let w2 = take(b, h);
    let b2 = take(b, 1)[0];

    let bits = shape.weight_range_bits();
    for &v in conv_bias.iter().chain(&b1).chain([&b2]) {
        b.signed_range(&Lc::var(v), bits);
    }
    let w1_nonneg = w1.iter().map(|&v| b.signed_range(&Lc::var(v), bits)).collect();
    let w2_nonneg = w2.iter().map(|&v| b.signed_range(&Lc::var(v), bits)).collect();
    Weights { width: w, channels: c, table, conv_bias, w1, b1, w2, b2, w1_nonneg, w2_nonneg }
}
