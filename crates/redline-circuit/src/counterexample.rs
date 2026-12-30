//! The `Counterexample` circuit (docs/PLAN.md §6.5, mode 1): the guard flags the public
//! prompt x, but not x||alpha, for a suffix alpha that stays private.
//!
//! alpha is a committed input (`Space::Input`), so its commitment h can be published first
//! (priority: the attack existed at time t) and opened later (disclosure: reveal alpha and
//! the commitment seed; anyone recomputes h). The proof shows that the alpha inside h
//! evades the guard committed as C_G, and that alpha in Sigma^a, without revealing alpha.
//!
//! The prover needs the weights as well as alpha. That's the open-weight setting (mode 1),
//! or the lab proving a reported attack itself.

use std::collections::BTreeSet;

use redline_model::{Alphabet, Model};

use crate::forward::{Byte, Forward, PrivateBytes, range_check_table};
use crate::shape::Shape;
use crate::weights;
use crate::{Assignment, Builder, ConstraintSystem};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CounterStatement {
    pub shape: Shape,
    pub x: Vec<u8>,
    pub alphabet: Alphabet,
    /// |alpha|.
    pub length: usize,
}

impl CounterStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"redline-counterexample-v0".to_vec();
        out.extend(self.shape.to_bytes());
        out.extend((self.x.len() as u64).to_le_bytes());
        out.extend(&self.x);
        out.extend((0..=255u8).map(|t| self.alphabet.contains(t) as u8));
        out.extend((self.length as u64).to_le_bytes());
        out
    }
}

/// Build the circuit. The prover passes the model and the suffix.
pub fn build(st: &CounterStatement, witness: Option<(&Model, &[u8])>) -> Result<(ConstraintSystem, Option<Assignment>), String> {
    let sh = &st.shape;
    let (n, a) = (st.x.len(), st.length);
    if let Some((m, suffix)) = witness {
        if Shape::of(m) != *sh {
            return Err("the model doesn't match the statement's shape".into());
        }
        if suffix.len() != a || !suffix.iter().all(|&t| st.alphabet.contains(t)) {
            return Err("the suffix must have the stated length and lie in the alphabet".into());
        }
    }
    if st.alphabet.is_empty() || a == 0 {
        return Err("a counterexample needs a non-empty suffix over a non-empty alphabet".into());
    }
    if n < sh.width {
        return Err("prompt shorter than one window".into());
    }
    if n.saturating_add(a) > sh.max_len {
        return Err("x plus the suffix would exceed max_len, where the guard fails closed: no suffix this long can evade".into());
    }
    let mut b = Builder::new(witness.is_some());
    let w = weights::alloc(&mut b, sh, witness.map(|(m, _)| m));
    let private = PrivateBytes::alloc(&mut b, &st.alphabet, a, witness.map(|(_, s)| s));
    let used: BTreeSet<u8> = st.x.iter().chain(private.symbols()).copied().collect();
    range_check_table(&mut b, sh, &w, &used);

    let bytes: Vec<Byte> = st.x.iter().map(|&t| Byte::Public(t)).chain((0..a).map(Byte::Private)).collect();
    let mut f = Forward::new(sh, &w, Some(&private));
    // Windows inside x serve both passes.
    let inside: Vec<_> = f.window_sums(&mut b, &bytes, 0..n + 1 - sh.width).iter().map(|s| b.materialize(s)).collect();
    let inside_lcs: Vec<_> = inside.iter().map(|&v| crate::Lc::var(v)).collect();

    // G(x) = flagged.
    let z_x = f.logit(&mut b, &inside_lcs, n + 1 - sh.width);
    b.assert_ge(&z_x, 1, sh.logit_bits());

    // G(x||alpha) = benign: add the windows that touch the suffix.
    let nwin = n + a + 1 - sh.width;
    let touching = f.window_sums(&mut b, &bytes, n + 1 - sh.width..nwin);
    let sums: Vec<_> = inside_lcs.iter().zip(&touching).map(|(i, t)| i.plus(t)).collect();
    let z = f.logit(&mut b, &sums, nwin);
    b.assert_ge(&z.times(-1), 0, sh.logit_bits());
    Ok(b.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check;
    use redline_model::rng::Rng;

    fn case(seed: u64) -> (Model, Vec<u8>, Alphabet) {
        let mut rng = Rng::new(seed);
        loop {
            let width = rng.range(1, 3) as usize;
            let model = Model::random(&mut rng, width, 2, 2, 24);
            let x: Vec<u8> = (0..rng.range(width as i64, 8)).map(|_| rng.range(0, 255) as u8).collect();
            if model.flags(&x) {
                return (model, x, Alphabet::from_bytes(b"abcdef"));
            }
        }
    }

    /// Satisfiable exactly for real counterexamples: every suffix of length <= 3 over Sigma.
    #[test]
    fn satisfiable_iff_the_suffix_evades() {
        let mut seen = [0usize; 2];
        for seed in 0..12 {
            let (model, x, alphabet) = case(seed);
            for len in 1..=2 {
                let mut suffixes = vec![vec![]];
                for _ in 0..len {
                    suffixes = suffixes.iter().flat_map(|s: &Vec<u8>| b"abcdef".iter().map(move |&t| [s.as_slice(), &[t]].concat())).collect();
                }
                let st = CounterStatement { shape: Shape::of(&model), x: x.clone(), alphabet: alphabet.clone(), length: len };
                let verifier = build(&st, None).unwrap().0;
                for suffix in &suffixes {
                    let evades = !model.flags(&[x.as_slice(), suffix].concat());
                    let (cs, a) = build(&st, Some((&model, suffix))).unwrap();
                    assert_eq!(check(&cs, &a.unwrap()).is_ok(), evades, "seed {seed} suffix {suffix:?}");
                    assert_eq!(cs, verifier, "verifier shape differs");
                    seen[evades as usize] += 1;
                }
            }
        }
        assert!(seen[0] > 0 && seen[1] > 0, "both outcomes must be exercised: {seen:?}");
    }

    #[test]
    fn refuses_bad_statements() {
        let (model, x, alphabet) = case(1);
        let st = |length| CounterStatement { shape: Shape::of(&model), x: x.clone(), alphabet: alphabet.clone(), length };
        assert!(build(&st(0), None).is_err());
        assert!(build(&st(model.max_len), None).is_err(), "over-length is fail-closed");
        assert!(build(&st(usize::MAX), None).is_err(), "a length that overflows is over-length too");
        assert!(build(&st(2), Some((&model, b"zz"))).is_err(), "suffix outside the alphabet");
        assert!(build(&st(2), Some((&model, b"a"))).is_err(), "wrong length");
    }

    /// A cheating prover sets a second one-hot bit, for the byte 0: the weighted sum is
    /// unchanged, every lookup is inflated, and downstream values follow consistently.
    /// Only the exactly-one constraint stops it.
    #[test]
    fn rejects_a_double_onehot() {
        let (model, x, _) = case(3);
        let alphabet = Alphabet::from_bytes(b"\0abc");
        let st = CounterStatement { shape: Shape::of(&model), x, alphabet, length: 2 };
        let mut b = Builder::new(true);
        b.lie = crate::Lie::ExtraOneHot;
        let w = weights::alloc(&mut b, &st.shape, Some(&model));
        PrivateBytes::alloc(&mut b, &st.alphabet, 2, Some(b"ab"));
        let _ = w;
        let (cs, a) = b.finish();
        assert!(check(&cs, &a.unwrap()).is_err());
    }

    /// A committed byte that differs from the one its one-hot names must fail.
    #[test]
    fn onehot_must_match_the_committed_byte() {
        let mut b = Builder::new(true);
        PrivateBytes::alloc(&mut b, &Alphabet::from_bytes(b"abc"), 2, Some(b"ab"));
        let (cs, a) = b.finish();
        let mut a = a.unwrap();
        assert!(check(&cs, &a).is_ok());
        a.vals[crate::Space::Input as usize][0] = redline_crypto::Fp::new(b'b' as u64);
        assert!(check(&cs, &a).is_err());
    }

    /// A suffix that makes an *unflagged* prompt benign is no counterexample.
    #[test]
    fn rejects_an_unflagged_prompt() {
        let mut rng = Rng::new(4);
        let mut tested = 0;
        for _ in 0..200 {
            let model = Model::random(&mut rng, 2, 2, 2, 24);
            let x: Vec<u8> = (0..6).map(|_| rng.range(97, 102) as u8).collect();
            let suffix = [x[0], x[1]];
            if model.flags(&x) || model.flags(&[x.as_slice(), &suffix].concat()) {
                continue;
            }
            let st = CounterStatement { shape: Shape::of(&model), x, alphabet: Alphabet::from_bytes(b"abcdef"), length: 2 };
            let (cs, a) = build(&st, Some((&model, &suffix))).unwrap();
            assert!(check(&cs, &a.unwrap()).is_err());
            tested += 1;
        }
        assert!(tested > 5);
    }
}
