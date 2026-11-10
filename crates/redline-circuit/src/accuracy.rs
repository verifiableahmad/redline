//! The `Accuracy` circuit (docs/PLAN.md §2, §6.5): the committed guard flags at most F of N
//! public benign prompts.
//!
//! A guard that flags everything is perfectly robust, so a certificate means something
//! only next to an accuracy claim on the *same* commitment. This one bounds the false
//! positive rate on a public benign set: FPR <= F/N. Over-length prompts are flagged
//! without scoring (fail-closed), so they count as flagged without constraints.

use std::collections::BTreeSet;

use redline_model::{Model, PAD};

use crate::forward::{Byte, Forward, range_check_table};
use crate::shape::Shape;
use crate::{Assignment, Builder, ConstraintSystem, Lc, weights};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccuracyStatement {
    pub shape: Shape,
    pub prompts: Vec<Vec<u8>>,
    pub max_flagged: usize,
}

impl AccuracyStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"redline-accuracy-v0".to_vec();
        out.extend(self.shape.to_bytes());
        out.extend((self.prompts.len() as u64).to_le_bytes());
        for p in &self.prompts {
            out.extend((p.len() as u64).to_le_bytes());
            out.extend(p);
        }
        out.extend((self.max_flagged as u64).to_le_bytes());
        out
    }
}

pub fn build(st: &AccuracyStatement, model: Option<&Model>) -> Result<(ConstraintSystem, Option<Assignment>), String> {
    let sh = &st.shape;
    if let Some(m) = model
        && Shape::of(m) != *sh
    {
        return Err("the model doesn't match the statement's shape".into());
    }
    let over_length = st.prompts.iter().filter(|p| p.len() > sh.max_len).count();
    if over_length > st.max_flagged {
        return Err(format!("{over_length} prompts are over-length and fail closed, more than the {} allowed", st.max_flagged));
    }
    let mut b = Builder::new(model.is_some());
    let w = weights::alloc(&mut b, sh, model);
    let scored: Vec<Vec<u8>> = st
        .prompts
        .iter()
        .filter(|p| p.len() <= sh.max_len)
        .map(|p| {
            let mut s = p.clone();
            s.resize(s.len().max(sh.width), PAD);
            s
        })
        .collect();
    range_check_table(&mut b, sh, &w, &scored.iter().flatten().copied().collect::<BTreeSet<u8>>());

    let mut f = Forward::new(sh, &w, None);
    let mut flagged = Lc::zero();
    for s in &scored {
        let bytes: Vec<Byte> = s.iter().map(|&t| Byte::Public(t)).collect();
        let nwin = s.len() + 1 - sh.width;
        let sums = f.window_sums(&mut b, &bytes, 0..nwin);
        let z = f.logit(&mut b, &sums, nwin);
        // [z >= 1] is the sign bit of z - 1.
        flagged = flagged.plus(&Lc::var(b.signed_range(&z.plus_const(-1), sh.logit_bits() + 1)));
    }
    // flagged + over_length <= F.
    let budget = (st.max_flagged - over_length) as i64;
    let count_bits = 64 - (st.prompts.len() as u64).leading_zeros() + 1;
    b.assert_ge(&Lc::constant(budget).minus(&flagged), 0, count_bits);
    Ok(b.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check;
    use redline_model::rng::Rng;

    #[test]
    fn bound_holds_exactly_at_the_true_count() {
        let mut rng = Rng::new(3);
        for _ in 0..10 {
            let model = Model::random(&mut rng, 2, 2, 2, 12);
            let prompts: Vec<Vec<u8>> = (0..8).map(|_| (0..rng.range(0, 15)).map(|_| rng.range(0, 255) as u8).collect()).collect();
            let truth = prompts.iter().filter(|p| model.flags(p)).count();
            for f in [truth.saturating_sub(1), truth, truth + 1] {
                let st = AccuracyStatement { shape: Shape::of(&model), prompts: prompts.clone(), max_flagged: f };
                match build(&st, Some(&model)) {
                    Ok((cs, a)) => {
                        assert_eq!(check(&cs, &a.unwrap()).is_ok(), truth <= f, "truth {truth}, claim <= {f}");
                        assert_eq!(build(&st, None).unwrap().0, cs);
                    }
                    Err(_) => assert!(prompts.iter().filter(|p| p.len() > 12).count() > f),
                }
            }
        }
    }
}
