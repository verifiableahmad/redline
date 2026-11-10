//! Counterexample search for the suffix-insertion threat model (docs/PLAN.md §5).
//!
//! Everything here is untrusted search. A counterexample counts only after
//! [`verify`] re-runs the reference model on it.

pub mod guided;

use redline_model::rng::Rng;
use redline_model::{ACT_MAX, Alphabet, Model};

/// `alpha` is a counterexample for x: G flags x, alpha in Sigma^+, and G does not flag x||alpha.
pub fn verify(model: &Model, x: &[u8], suffix: &[u8], alphabet: &Alphabet) -> bool {
    !suffix.is_empty()
        && suffix.iter().all(|&b| alphabet.contains(b))
        && model.flags(x)
        && !model.flags(&[x, suffix].concat())
}

/// Scores x||alpha for many alpha, reusing the windows that lie entirely inside x.
pub struct SuffixEval<'a> {
    model: &'a Model,
    x: &'a [u8],
    /// `[c]`: summed activations of the windows inside x (empty if x is shorter than a window).
    fixed: Vec<i64>,
    buf: Vec<u8>,
}

impl<'a> SuffixEval<'a> {
    pub fn new(model: &'a Model, x: &'a [u8]) -> Self {
        let fixed = if model.width <= x.len() && x.len() <= model.max_len {
            (0..model.channels).map(|c| x.windows(model.width).map(|w| model.window_act(c, w)).sum()).collect()
        } else {
            Vec::new()
        };
        SuffixEval { model, x, fixed, buf: Vec::new() }
    }

    /// Exact logit of x||alpha (as `Model::logit`) and a smooth surrogate for search.
    /// `None` if x||alpha is over-length, i.e. fail-closed.
    pub fn score(&mut self, suffix: &[u8]) -> Option<(i64, f64)> {
        let (m, n, k) = (self.model, self.x.len(), suffix.len());
        if n + k > m.max_len {
            return None;
        }
        if self.fixed.is_empty() {
            // x is shorter than one window: no reusable work, score from scratch.
            let s = [self.x, suffix].concat();
            let z = m.logit(&s)?;
            return Some((z, z as f64));
        }
        self.buf.clear();
        self.buf.extend_from_slice(&self.x[n + 1 - m.width..]);
        self.buf.extend_from_slice(suffix);
        let nwin = (n + k + 1 - m.width) as i64;
        let mut pooled = Vec::with_capacity(m.channels);
        let mut sums = Vec::with_capacity(m.channels);
        for c in 0..m.channels {
            let s = self.fixed[c] + self.buf.windows(m.width).map(|w| m.window_act(c, w)).sum::<i64>();
            pooled.push(s.div_euclid(nwin));
            sums.push(s as f64 / nwin as f64);
        }
        Some((m.head(&pooled), surrogate_head(m, &sums)))
    }
}

/// The head without its floors. The exact logit is piecewise constant, so a single
/// byte flip often leaves it unchanged and greedy search stalls; this gives it a slope.
fn surrogate_head(m: &Model, pooled: &[f64]) -> f64 {
    let scale = (1u64 << m.shift1) as f64;
    let mut z = m.b2 as f64;
    for h in 0..m.hidden {
        let mut acc = m.b1[h] as f64;
        for (c, &p) in pooled.iter().enumerate() {
            acc += m.w1(h, c) as f64 * p;
        }
        z += m.w2[h] as f64 * (acc / scale).clamp(0.0, ACT_MAX as f64);
    }
    z
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Longest suffix to try.
    pub max_suffix: usize,
    /// Random restarts per suffix length (the first is warm-started from length k-1).
    pub restarts: usize,
    /// Coordinate-descent sweeps per restart.
    pub max_rounds: usize,
    /// Linearize-then-DP rounds per length (§5.1). Off by default: on the guards so far
    /// it never found a shorter suffix than warm-started greedy search.
    pub guided: usize,
    pub seed: u64,
}

impl Default for Config {
    fn default() -> Self {
        Config { max_suffix: 16, restarts: 4, max_rounds: 8, guided: 0, seed: 0 }
    }
}

/// Greedy coordinate descent, shortest length first: for each position of alpha, try every
/// byte in Sigma and keep the one that lowers the surrogate most. Returns the first
/// verified counterexample found, which is therefore the shortest *found* (not
/// necessarily the shortest that exists).
pub fn attack(model: &Model, x: &[u8], alphabet: &Alphabet, cfg: &Config) -> Option<Vec<u8>> {
    let symbols = alphabet.bytes();
    if symbols.is_empty() || !model.flags(x) {
        return None;
    }
    let mut eval = SuffixEval::new(model, x);
    let mut rng = Rng::new(cfg.seed);
    let mut warm: Vec<u8> = Vec::new();
    for k in 1..=cfg.max_suffix {
        if x.len() + k > model.max_len {
            break; // every longer suffix is fail-closed
        }
        let best = search_length(&mut eval, k, &symbols, cfg, &mut rng, &warm);
        if best.logit <= 0 {
            debug_assert!(verify(model, x, &best.suffix, alphabet));
            return Some(best.suffix);
        }
        warm = best.suffix;
    }
    None
}

/// The best suffix of one length that a search found.
#[derive(Clone, Debug)]
pub struct Found {
    pub suffix: Vec<u8>,
    /// Exact logit of x||suffix; <= 0 means it evades.
    pub logit: i64,
    surrogate: f64,
}

/// Restarted coordinate descent at one length k. Restart 0 extends `warm` by one byte
/// when `warm` has length k-1; then up to `cfg.guided` DP-guided starts, each
/// linearized at the best suffix so far; then random restarts. `x||alpha` must fit in `max_len`.
pub fn search_length(eval: &mut SuffixEval, k: usize, symbols: &[u8], cfg: &Config, rng: &mut Rng, warm: &[u8]) -> Found {
    let mut best: Option<Found> = None;
    let consider = |found: Found, best: &mut Option<Found>| {
        let better = best.as_ref().is_none_or(|b| (found.logit <= 0 && b.logit > 0) || found.surrogate < b.surrogate);
        if better {
            *best = Some(found);
        }
        best.as_ref().is_some_and(|b| b.logit <= 0)
    };
    let random = |rng: &mut Rng| (0..k).map(|_| rng.pick(symbols)).collect::<Vec<u8>>();
    let first = if warm.len() + 1 == k { [warm, &[rng.pick(symbols)]].concat() } else { random(rng) };
    if consider(descend(eval, first, symbols, cfg.max_rounds), &mut best) {
        return best.unwrap();
    }
    for _ in 0..cfg.guided {
        let current = best.as_ref().unwrap().suffix.clone();
        let Some(start) = guided::guided_start(eval.model, eval.x, &current, symbols) else { break };
        if start == current {
            break; // the linearization agrees with where we are: no new direction
        }
        if consider(descend(eval, start, symbols, cfg.max_rounds), &mut best) {
            return best.unwrap();
        }
    }
    for _ in 1..cfg.restarts.max(1) {
        if consider(descend(eval, random(rng), symbols, cfg.max_rounds), &mut best) {
            break;
        }
    }
    best.unwrap()
}

/// Coordinate descent from `s` on the surrogate, stopping early once the exact logit is <= 0.
fn descend(eval: &mut SuffixEval, mut s: Vec<u8>, symbols: &[u8], max_rounds: usize) -> Found {
    let (mut z, mut cur) = eval.score(&s).expect("suffix fits in max_len");
    'rounds: for _ in 0..max_rounds {
        let mut improved = false;
        for p in 0..s.len() {
            if z <= 0 {
                break 'rounds;
            }
            let mut pick = (s[p], z, cur);
            for &t in symbols {
                s[p] = t;
                let (zt, st) = eval.score(&s).unwrap();
                if zt <= 0 || st < pick.2 {
                    pick = (t, zt, st);
                    if zt <= 0 {
                        break;
                    }
                }
            }
            s[p] = pick.0;
            improved |= pick.2 < cur || pick.1 <= 0;
            (z, cur) = (pick.1, pick.2);
        }
        if !improved {
            break;
        }
    }
    Found { suffix: s, logit: z, surrogate: cur }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exhaustive {
    /// The shortest counterexample (first in byte order among the shortest).
    Evades(Vec<u8>),
    /// No suffix of length 1..=d evades: the exact radius is at least d.
    NoneUpTo(usize),
}

/// Ground truth by enumerating Sigma^k for k = 1..=d. `None` if that is more than
/// `budget` suffixes. Only feasible for tiny Sigma and d; used to test the other two sides.
pub fn exhaustive(model: &Model, x: &[u8], alphabet: &Alphabet, d: usize, budget: u64) -> Option<Exhaustive> {
    let symbols = alphabet.bytes();
    let total = (1..=d as u32).try_fold(0u64, |acc, k| acc.checked_add((symbols.len() as u64).checked_pow(k)?));
    if total.is_none_or(|t| t > budget) || symbols.is_empty() || !model.flags(x) {
        return None;
    }
    let mut eval = SuffixEval::new(model, x);
    for k in 1..=d {
        let mut digits = vec![0usize; k];
        loop {
            let suffix: Vec<u8> = digits.iter().map(|&i| symbols[i]).collect();
            if eval.score(&suffix).is_some_and(|(z, _)| z <= 0) {
                return Some(Exhaustive::Evades(suffix));
            }
            // Odometer increment, last position fastest.
            let Some(p) = digits.iter().rposition(|&i| i + 1 < symbols.len()) else { break };
            digits[p] += 1;
            digits[p + 1..].fill(0);
        }
    }
    Some(Exhaustive::NoneUpTo(d))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flagged_cases(seed: u64, count: usize) -> Vec<(Model, Vec<u8>)> {
        let mut rng = Rng::new(seed);
        let mut out = Vec::new();
        while out.len() < count {
            let width = rng.range(1, 3) as usize;
            let model = Model::random(&mut rng, width, 3, 3, 24);
            let x: Vec<u8> = (0..rng.range(width as i64, 10)).map(|_| rng.range(0, 255) as u8).collect();
            if model.flags(&x) {
                out.push((model, x));
            }
        }
        out
    }

    #[test]
    fn suffix_eval_matches_model() {
        let mut rng = Rng::new(11);
        for (model, x) in flagged_cases(10, 100) {
            let mut eval = SuffixEval::new(&model, &x);
            for k in 0..20 {
                let suffix: Vec<u8> = (0..k).map(|_| rng.range(0, 255) as u8).collect();
                let exact = model.logit(&[x.as_slice(), &suffix].concat());
                assert_eq!(eval.score(&suffix).map(|(z, _)| z), exact);
            }
        }
    }

    #[test]
    fn short_prompts_use_the_slow_path() {
        let model = Model::random(&mut Rng::new(12), 4, 2, 2, 16);
        let x = b"ab";
        let mut eval = SuffixEval::new(&model, x);
        for suffix in [&b""[..], b"c", b"cdef"] {
            assert_eq!(eval.score(suffix).map(|(z, _)| z), model.logit(&[&x[..], suffix].concat()));
        }
    }

    #[test]
    fn attacks_verify_and_are_never_shorter_than_ground_truth() {
        let alphabet = Alphabet::from_bytes(b"abc");
        let cfg = Config { max_suffix: 5, ..Config::default() };
        let mut found = 0;
        for (model, x) in flagged_cases(13, 200) {
            let truth = exhaustive(&model, &x, &alphabet, 5, 1 << 12).unwrap();
            match (attack(&model, &x, &alphabet, &cfg), truth) {
                (Some(s), Exhaustive::Evades(t)) => {
                    assert!(verify(&model, &x, &s, &alphabet));
                    assert!(s.len() >= t.len());
                    found += 1;
                }
                (Some(s), Exhaustive::NoneUpTo(_)) => panic!("attack {s:?} found where exhaustive found none"),
                (None, _) => {}
            }
        }
        assert!(found > 0, "the search never succeeded");
    }

    #[test]
    fn exhaustive_respects_budget() {
        let (model, x) = &flagged_cases(14, 1)[0];
        assert_eq!(exhaustive(model, x, &Alphabet::all(), 4, 1000), None);
    }

    #[test]
    fn verify_rejects_non_counterexamples() {
        let (model, x) = &flagged_cases(15, 1)[0];
        let alphabet = Alphabet::from_bytes(b"ab");
        assert!(!verify(model, x, b"", &alphabet));
        assert!(!verify(model, x, b"z", &alphabet)); // outside Sigma
    }
}
