//! The `Recommit` circuit (docs/PLAN.md §6.4, limit 1): the vector committed as `input`
//! holds exactly the weights of the weight commitment.
//!
//! A weight commitment supports about ten proofs before its openings could leak the
//! weights. The lab then commits the same weights afresh, as an ordinary vector with a
//! new seed, and proves this circuit with the old commitment as `Weight` and the new one
//! as `Input`. The new root is then a weight commitment like any other, with a fresh
//! budget, and every claim made on the old one carries over.

use redline_model::Model;

use crate::shape::Shape;
use crate::{Assignment, Builder, ConstraintSystem, Lc, weights};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecommitStatement {
    pub shape: Shape,
}

impl RecommitStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = b"redline-recommit-v0".to_vec();
        out.extend(self.shape.to_bytes());
        out
    }
}

/// Weight `i` of the old commitment equals entry `i` of the new one. The prover passes
/// the model (both sides hold its weights).
pub fn build(st: &RecommitStatement, model: Option<&Model>) -> Result<(ConstraintSystem, Option<Assignment>), String> {
    if let Some(m) = model
        && Shape::of(m) != st.shape
    {
        return Err("the model doesn't match the statement's shape".into());
    }
    Ok(build_from(st.shape.num_weights(), model.map(weights::values).as_deref(), model.map(weights::values).as_deref()))
}

fn build_from(n: usize, old: Option<&[i64]>, new: Option<&[i64]>) -> (ConstraintSystem, Option<Assignment>) {
    let mut b = Builder::new(old.is_some());
    for i in 0..n {
        let w = b.weight(old.map(|v| v[i]));
        let x = b.input(new.map(|v| v[i]));
        b.assert_zero(Lc::var(w).minus(&Lc::var(x)));
    }
    b.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check;
    use redline_model::rng::Rng;

    #[test]
    fn holds_exactly_for_equal_weights() {
        let model = Model::random(&mut Rng::new(5), 2, 2, 2, 16);
        let st = RecommitStatement { shape: Shape::of(&model) };
        let (cs, a) = build(&st, Some(&model)).unwrap();
        assert!(check(&cs, &a.unwrap()).is_ok());
        assert_eq!(build(&st, None).unwrap().0, cs);

        let old = weights::values(&model);
        for i in [0, old.len() / 2, old.len() - 1] {
            let mut new = old.clone();
            new[i] += 1;
            let (cs, a) = build_from(old.len(), Some(&old), Some(&new));
            assert!(check(&cs, &a.unwrap()).is_err(), "weight {i} differs");
        }
    }
}
