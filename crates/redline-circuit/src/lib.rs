//! Constraint system and circuit builder (docs/PLAN.md §6.1, R4).
//!
//! A constraint system over F_p has variables in five spaces:
//!
//! - `Weight`: the guard's parameters. They live in a matrix committed once and
//!   reused across proofs (docs/PLAN.md §6.2).
//! - `Wit`: ordinary private witness values.
//! - `Bit`: values implicitly constrained to b^2 = b. The proof system checks these in
//!   bulk, which is what makes range checks affordable.
//! - `Prod`: outputs of multiplication gates a*b = c, one per gate.
//! - `Input`: a private input committed separately, like the weights, so the
//!   commitment can be published first and opened later (a counterexample suffix).
//!
//! Every other constraint is linear: sum coef*var = rhs.
//!
//! The same builder code runs for the prover (with values) and the verifier (without).
//! The circuit's shape may depend only on public data, so the verifier can rebuild it
//! and the prover can't choose a different one.

pub mod accuracy;
pub mod counterexample;
pub mod forward;
pub mod gadgets;
pub mod recommit;
pub mod ibp;
pub mod shape;
pub mod verdict;
pub mod weights;

use redline_crypto::Fp;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Space {
    Weight = 0,
    Wit = 1,
    Bit = 2,
    Prod = 3,
    Input = 4,
}

/// Number of variable spaces.
pub const SPACES: usize = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Var {
    pub space: Space,
    pub idx: u32,
}

/// A linear combination sum coef*var + constant.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lc {
    pub terms: Vec<(Var, Fp)>,
    pub constant: Fp,
}

impl Lc {
    pub fn zero() -> Lc {
        Lc::default()
    }

    pub fn var(v: Var) -> Lc {
        Lc { terms: vec![(v, Fp::ONE)], constant: Fp::ZERO }
    }

    pub fn constant(c: i64) -> Lc {
        Lc { terms: Vec::new(), constant: Fp::from_i64(c) }
    }

    pub fn add_term(&mut self, v: Var, coef: Fp) -> &mut Lc {
        self.terms.push((v, coef));
        self
    }

    pub fn plus(&self, other: &Lc) -> Lc {
        let mut out = self.clone();
        out.terms.extend_from_slice(&other.terms);
        out.constant += other.constant;
        out
    }

    pub fn minus(&self, other: &Lc) -> Lc {
        self.plus(&other.times(-1))
    }

    pub fn times(&self, k: i64) -> Lc {
        let k = Fp::from_i64(k);
        Lc { terms: self.terms.iter().map(|&(v, c)| (v, c * k)).collect(), constant: self.constant * k }
    }

    pub fn plus_const(&self, c: i64) -> Lc {
        Lc { terms: self.terms.clone(), constant: self.constant + Fp::from_i64(c) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mult {
    pub a: Var,
    pub b: Var,
    /// Always `Var { space: Prod, idx: gate index }`.
    pub c: Var,
}

/// sum coef*var = rhs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Linear {
    pub terms: Vec<(Var, Fp)>,
    pub rhs: Fp,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConstraintSystem {
    /// Number of variables in each space, indexed by `Space as usize`.
    pub num: [usize; SPACES],
    pub mults: Vec<Mult>,
    pub linear: Vec<Linear>,
}

impl ConstraintSystem {
    pub fn summary(&self) -> String {
        format!(
            "{} weights, {} inputs, {} witness, {} bits, {} products, {} linear constraints",
            self.num[0], self.num[4], self.num[1], self.num[2], self.num[3], self.linear.len()
        )
    }
}

/// Values for every variable, indexed by space then index.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assignment {
    pub vals: [Vec<Fp>; SPACES],
}

impl Assignment {
    pub fn get(&self, v: Var) -> Fp {
        self.vals[v.space as usize][v.idx as usize]
    }
}

/// Check every constraint; `Err` names the first violated one.
pub fn check(cs: &ConstraintSystem, a: &Assignment) -> Result<(), String> {
    for (s, n) in cs.num.iter().enumerate() {
        if a.vals[s].len() != *n {
            return Err(format!("space {s} has {} values, expected {n}", a.vals[s].len()));
        }
    }
    if let Some(i) = a.vals[Space::Bit as usize].iter().position(|&b| b != Fp::ZERO && b != Fp::ONE) {
        return Err(format!("bit {i} is not boolean"));
    }
    for (g, m) in cs.mults.iter().enumerate() {
        if a.get(m.a) * a.get(m.b) != a.get(m.c) {
            return Err(format!("multiplication gate {g} fails"));
        }
    }
    for (i, l) in cs.linear.iter().enumerate() {
        let lhs: Fp = l.terms.iter().map(|&(v, c)| a.get(v) * c).sum();
        if lhs != l.rhs {
            return Err(format!("linear constraint {i} fails"));
        }
    }
    Ok(())
}

/// Builds a constraint system, and its assignment when proving.
pub struct Builder {
    cs: ConstraintSystem,
    vals: Option<Assignment>,
    /// Test-only: make the gadgets compute a dishonest witness (see [`Lie`]).
    #[cfg(test)]
    pub(crate) lie: Lie,
}

/// Ways a cheating prover might fill in a gadget's witness, each consistent everywhere
/// except at the one constraint meant to stop it. Soundness tests turn these on and
/// expect [`check`] to fail.
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lie {
    None,
    /// Shift every quotient by delta, adjusting the remainder so q*d + r = v still holds.
    Quotient(i64),
    /// Pick a different in-range remainder and solve for the quotient in F_p, which
    /// makes it a huge field element unless the quotient is range-checked.
    FieldQuotient,
    /// Flip the sign bit that `floor_shift` returns.
    FlipSign,
    /// Also set the one-hot bit of Sigma's first symbol (which tests make 0, so the
    /// weighted sum still names the committed byte while every lookup is inflated).
    ExtraOneHot,
}

impl Builder {
    /// `prover`: compute values alongside constraints.
    pub fn new(prover: bool) -> Builder {
        Builder {
            cs: ConstraintSystem::default(),
            vals: prover.then(Assignment::default),
            #[cfg(test)]
            lie: Lie::None,
        }
    }

    pub fn is_prover(&self) -> bool {
        self.vals.is_some()
    }

    fn push(&mut self, space: Space, value: Option<Fp>) -> Var {
        let idx = self.cs.num[space as usize];
        self.cs.num[space as usize] += 1;
        if let Some(vals) = &mut self.vals {
            vals.vals[space as usize].push(value.expect("the prover must supply every value"));
        }
        Var { space, idx: idx as u32 }
    }

    pub fn weight(&mut self, v: Option<i64>) -> Var {
        self.push(Space::Weight, v.map(Fp::from_i64))
    }

    pub fn witness(&mut self, v: Option<i64>) -> Var {
        self.push(Space::Wit, v.map(Fp::from_i64))
    }

    pub fn witness_fp(&mut self, v: Option<Fp>) -> Var {
        self.push(Space::Wit, v)
    }

    /// A committed private input (see [`Space::Input`]).
    pub fn input(&mut self, v: Option<i64>) -> Var {
        self.push(Space::Input, v.map(Fp::from_i64))
    }

    pub fn bit(&mut self, v: Option<bool>) -> Var {
        self.push(Space::Bit, v.map(|b| if b { Fp::ONE } else { Fp::ZERO }))
    }

    /// A new gate c = a*b.
    pub fn mul(&mut self, a: Var, b: Var) -> Var {
        let value = self.vals.as_ref().map(|v| v.get(a) * v.get(b));
        let c = self.push(Space::Prod, value);
        self.cs.mults.push(Mult { a, b, c });
        c
    }

    /// The value of an LC (prover only).
    pub fn eval(&self, lc: &Lc) -> Option<Fp> {
        let vals = self.vals.as_ref()?;
        Some(lc.terms.iter().map(|&(v, c)| vals.get(v) * c).sum::<Fp>() + lc.constant)
    }

    /// The value of an LC as a signed integer (prover only).
    pub fn int(&self, lc: &Lc) -> Option<i64> {
        self.eval(lc).map(Fp::signed)
    }

    /// Constrain `lc = 0`.
    pub fn assert_zero(&mut self, lc: Lc) {
        self.cs.linear.push(Linear { rhs: -lc.constant, terms: lc.terms });
    }

    /// A variable equal to `lc` (reusing it if `lc` is already a bare variable).
    pub fn materialize(&mut self, lc: &Lc) -> Var {
        if let ([(v, c)], true) = (lc.terms.as_slice(), lc.constant == Fp::ZERO)
            && *c == Fp::ONE
        {
            return *v;
        }
        let value = self.int(lc);
        let v = self.witness(value);
        self.assert_zero(Lc::var(v).minus(lc));
        v
    }

    pub fn finish(self) -> (ConstraintSystem, Option<Assignment>) {
        (self.cs, self.vals)
    }

    pub fn cs(&self) -> &ConstraintSystem {
        &self.cs
    }

    /// Overwrite a value (test-only, for simulating a cheating prover).
    #[cfg(test)]
    pub(crate) fn set(&mut self, v: Var, value: Fp) {
        if let Some(vals) = &mut self.vals {
            vals.vals[v.space as usize][v.idx as usize] = value;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builder_tracks_values_and_constraints() {
        let mut b = Builder::new(true);
        let x = b.witness(Some(6));
        let y = b.witness(Some(-7));
        let z = b.mul(x, y);
        b.assert_zero(Lc::var(z).plus_const(42));
        let (cs, a) = b.finish();
        let mut a = a.unwrap();
        assert_eq!(check(&cs, &a), Ok(()));
        a.vals[Space::Wit as usize][0] = Fp::new(5);
        assert!(check(&cs, &a).is_err(), "changing a witness must break a constraint");
    }

    #[test]
    fn verifier_mode_builds_the_same_shape() {
        let build = |prover: bool| {
            let mut b = Builder::new(prover);
            let x = b.witness(prover.then_some(3));
            let bit = b.bit(prover.then_some(true));
            let p = b.mul(x, bit);
            let m = b.materialize(&Lc::var(p).plus_const(1));
            b.assert_zero(Lc::var(m).plus_const(-4));
            b.finish()
        };
        let (prover_cs, vals) = build(true);
        let (verifier_cs, none) = build(false);
        assert_eq!(prover_cs, verifier_cs);
        assert!(none.is_none());
        assert_eq!(check(&prover_cs, &vals.unwrap()), Ok(()));
    }

    #[test]
    fn non_boolean_bits_are_rejected() {
        let mut b = Builder::new(true);
        b.bit(Some(true));
        let (cs, mut a) = b.finish();
        a.as_mut().unwrap().vals[Space::Bit as usize][0] = Fp::new(2);
        assert!(check(&cs, &a.unwrap()).is_err());
    }
}
