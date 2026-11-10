//! The exact forward pass in constraints, shared by the verdict, counterexample and
//! accuracy circuits.
//!
//! Inputs are sequences of [`Byte`]s. A public byte indexes the table directly. A
//! private byte is one-hot over the alphabet Sigma (bits o_t, exactly one set, with
//! sum_t t*o_t equal to the committed byte), so a lookup at a secret index becomes the
//! inner product sum_t o_t*table[c][j][t]: |Sigma| gates, cached per (channel, offset, byte).

use std::collections::{BTreeSet, HashMap};

use redline_model::Alphabet;

use crate::shape::Shape;
use crate::weights::Weights;
use crate::{Builder, Lc, Var};

#[derive(Clone, Debug)]
pub enum Byte {
    Public(u8),
    /// Index into the circuit's private bytes.
    Private(usize),
}

/// A committed private byte string over Sigma, one-hot encoded.
pub struct PrivateBytes {
    symbols: Vec<u8>,
    /// `[i][s]`: [byte i = symbols[s]].
    onehot: Vec<Vec<Var>>,
}

impl PrivateBytes {
    /// Allocate `len` committed input bytes and their one-hot encodings over Sigma. The
    /// constraints force each byte into Sigma.
    pub fn alloc(b: &mut Builder, alphabet: &Alphabet, len: usize, values: Option<&[u8]>) -> PrivateBytes {
        let symbols = alphabet.bytes();
        let onehot = (0..len)
            .map(|i| {
                let value = values.map(|v| v[i]);
                let byte = b.input(value.map(i64::from));
                #[cfg(test)]
                let extra_first = b.lie == crate::Lie::ExtraOneHot;
                #[cfg(not(test))]
                let extra_first = false;
                let bits: Vec<Var> =
                    symbols.iter().enumerate().map(|(s, &t)| b.bit(value.map(|v| v == t || (extra_first && s == 0)))).collect();
                let mut one = Lc::constant(-1);
                let mut weighted = Lc::var(byte).times(-1);
                for (&o, &t) in bits.iter().zip(&symbols) {
                    one.add_term(o, redline_crypto::Fp::ONE);
                    weighted.add_term(o, redline_crypto::Fp::new(t as u64));
                }
                b.assert_zero(one); // exactly one bit set (they're boolean)
                b.assert_zero(weighted); // and it names the committed byte
                bits
            })
            .collect();
        PrivateBytes { symbols, onehot }
    }

    pub fn symbols(&self) -> &[u8] {
        &self.symbols
    }
}

/// Table lookups with a cache for the private ones.
pub struct Forward<'a> {
    pub shape: &'a Shape,
    pub w: &'a Weights,
    pub private: Option<&'a PrivateBytes>,
    cache: HashMap<(usize, usize, usize), Lc>,
}

impl<'a> Forward<'a> {
    pub fn new(shape: &'a Shape, w: &'a Weights, private: Option<&'a PrivateBytes>) -> Forward<'a> {
        Forward { shape, w, private, cache: HashMap::new() }
    }

    fn entry(&mut self, b: &mut Builder, c: usize, j: usize, byte: &Byte) -> Lc {
        match *byte {
            Byte::Public(t) => Lc::var(self.w.table(c, j, t)),
            Byte::Private(i) => {
                if let Some(lc) = self.cache.get(&(c, j, i)) {
                    return lc.clone();
                }
                let p = self.private.expect("private byte without private bytes");
                let mut acc = Lc::zero();
                for (&o, &t) in p.onehot[i].iter().zip(&p.symbols) {
                    acc = acc.plus(&Lc::var(b.mul(o, self.w.table(c, j, t))));
                }
                self.cache.insert((c, j, i), acc.clone());
                acc
            }
        }
    }

    /// Per channel: the summed activations of the windows of `s` starting at `starts`.
    pub fn window_sums(&mut self, b: &mut Builder, s: &[Byte], starts: std::ops::Range<usize>) -> Vec<Lc> {
        let (sh, width) = (self.shape, self.shape.width);
        (0..sh.channels)
            .map(|c| {
                let mut sum = Lc::zero();
                for i in starts.clone() {
                    let mut pre = Lc::var(self.w.conv_bias[c]);
                    for j in 0..width {
                        pre = pre.plus(&self.entry(b, c, j, &s[i + j]));
                    }
                    sum = sum.plus(&b.act(&pre, sh.conv_shift, sh.conv_q_bits()));
                }
                sum
            })
            .collect()
    }

    /// The exact head on pooled features: the logit.
    pub fn head(&self, b: &mut Builder, pooled: &[Var]) -> Lc {
        let sh = self.shape;
        let mut z = Lc::var(self.w.b2);
        for h in 0..sh.hidden {
            let mut a = Lc::var(self.w.b1[h]);
            for (c, &p) in pooled.iter().enumerate() {
                a = a.plus(&Lc::var(b.mul(self.w.w1(h, c), p)));
            }
            let u = b.act(&a, sh.shift1, sh.hidden_q_bits());
            let u = b.materialize(&u);
            z = z.plus(&Lc::var(b.mul(self.w.w2[h], u)));
        }
        z
    }

    /// Pool window sums over `nwin` windows, then the head.
    pub fn logit(&self, b: &mut Builder, sums: &[Lc], nwin: usize) -> Lc {
        let pooled: Vec<Var> = sums.iter().map(|s| b.floor_div(s, nwin as u64, self.shape.pool_bits())).collect();
        self.head(b, &pooled)
    }
}

/// Range-check every table entry (c, j, t) for the bytes t given, once each.
pub fn range_check_table(b: &mut Builder, sh: &Shape, w: &Weights, bytes: &BTreeSet<u8>) {
    for &t in bytes {
        for c in 0..sh.channels {
            for j in 0..sh.width {
                b.signed_range(&Lc::var(w.table(c, j, t)), sh.weight_range_bits());
            }
        }
    }
}
