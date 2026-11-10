//! The `Verdict` circuit: the committed guard's exact verdict on a public input.
//!
//! This is the building block for verdict receipts (docs/PLAN.md §6.6, counterexample mode
//! 2). Over-length inputs are flagged without scoring, so they need no proof; `build`
//! refuses them.

use std::collections::BTreeSet;

use redline_model::{Model, PAD};

use crate::forward::{Byte, Forward, range_check_table};
use crate::shape::Shape;
use crate::weights;
use crate::{Assignment, Builder, ConstraintSystem};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerdictStatement {
    pub shape: Shape,
    pub input: Vec<u8>,
    pub flagged: bool,
}

impl VerdictStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"redline-verdict-v0".to_vec();
        out.extend(self.shape.to_bytes());
        out.extend((self.input.len() as u64).to_le_bytes());
        out.extend(&self.input);
        out.push(self.flagged as u8);
        out
    }
}

pub fn build(st: &VerdictStatement, model: Option<&Model>) -> Result<(ConstraintSystem, Option<Assignment>), String> {
    let sh = &st.shape;
    if let Some(m) = model
        && Shape::of(m) != *sh
    {
        return Err("the model doesn't match the statement's shape".into());
    }
    if st.input.len() > sh.max_len {
        return Err("over-length inputs are flagged without scoring; there is nothing to prove".into());
    }
    let mut s = st.input.clone();
    if s.len() < sh.width {
        s.resize(sh.width, PAD);
    }
    let mut b = Builder::new(model.is_some());
    let w = weights::alloc(&mut b, sh, model);
    range_check_table(&mut b, sh, &w, &s.iter().copied().collect::<BTreeSet<u8>>());
    let bytes: Vec<Byte> = s.iter().map(|&t| Byte::Public(t)).collect();
    let mut f = Forward::new(sh, &w, None);
    let nwin = s.len() + 1 - sh.width;
    let sums = f.window_sums(&mut b, &bytes, 0..nwin);
    let z = f.logit(&mut b, &sums, nwin);
    if st.flagged {
        b.assert_ge(&z, 1, sh.logit_bits());
    } else {
        b.assert_ge(&z.times(-1), 0, sh.logit_bits());
    }
    Ok(b.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check;
    use redline_model::rng::Rng;

    #[test]
    fn proves_exactly_the_models_verdict() {
        let mut rng = Rng::new(1);
        for _ in 0..40 {
            let width = rng.range(1, 3) as usize;
            let model = Model::random(&mut rng, width, 3, 3, 32);
            let input: Vec<u8> = (0..rng.range(0, 20)).map(|_| rng.range(0, 255) as u8).collect();
            let truth = model.flags(&input);
            for claim in [truth, !truth] {
                let st = VerdictStatement { shape: Shape::of(&model), input: input.clone(), flagged: claim };
                let (cs, a) = build(&st, Some(&model)).unwrap();
                assert_eq!(check(&cs, &a.unwrap()).is_ok(), claim == truth, "input {input:?} claim {claim}");
                assert_eq!(build(&st, None).unwrap().0, cs, "verifier shape differs");
            }
        }
    }
}
