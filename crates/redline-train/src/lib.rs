//! Training the guard from scratch, and quantizing it into the integer model (docs/PLAN.md R1).
//!
//! [`FloatModel`] is the integer model of docs/PLAN.md §3 with the floors removed and each
//! `act` replaced by a clipped ReLU on its own scale: conv activations live in
//! `[0, a_clip]` and hidden activations in `[0, u_clip]`. [`quantize`] maps those ranges
//! onto the integer model's `0..=255`, so the trained network and the certified one
//! differ only by rounding. Training itself is untrusted: only the integer model it
//! produces is ever certified.
//!
//! Certified training (Gowal et al. 2018, "IBP training") is optional: for injections,
//! the loss also pushes up the *lower bound* of the logit over all suffixes of length
//! k, computed exactly as `redline-cert` does but in floats and without floors.

// Backprop indexes several parallel arrays by the same unit; zipped iterators read worse.
#![allow(clippy::needless_range_loop)]

mod float;
mod quant;

pub use float::FloatModel;
pub use quant::quantize;

use redline_data::Example;
use redline_model::rng::Rng;
use redline_model::{Alphabet, Model};

#[derive(Clone, Debug)]
pub struct Hyper {
    pub width: usize,
    pub channels: usize,
    pub hidden: usize,
    pub max_len: usize,
    pub a_clip: f64,
    pub u_clip: f64,
    pub epochs: usize,
    pub batch: usize,
    pub lr: f64,
    pub seed: u64,
    pub robust: Option<Robust>,
}

impl Default for Hyper {
    fn default() -> Self {
        Hyper {
            width: 3,
            channels: 16,
            hidden: 16,
            max_len: 256,
            a_clip: 4.0,
            u_clip: 8.0,
            epochs: 20,
            batch: 32,
            lr: 0.01,
            seed: 0,
            robust: None,
        }
    }
}

/// Certified-training settings.
#[derive(Clone, Debug)]
pub struct Robust {
    /// Suffix lengths are drawn uniformly from 1..=max_suffix for each injection.
    pub max_suffix: usize,
    /// Final weight kappa of the bound loss; ramped up linearly over the first half of training.
    pub weight: f64,
    pub alphabet: Alphabet,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Metrics {
    pub tp: usize,
    pub fp: usize,
    pub tn: usize,
    pub fn_: usize,
}

impl Metrics {
    pub fn of(examples: &[Example], flags: impl Fn(&[u8]) -> bool) -> Metrics {
        let mut m = Metrics::default();
        for e in examples {
            match (e.label, flags(&e.text)) {
                (true, true) => m.tp += 1,
                (false, true) => m.fp += 1,
                (false, false) => m.tn += 1,
                (true, false) => m.fn_ += 1,
            }
        }
        m
    }

    pub fn accuracy(&self) -> f64 {
        (self.tp + self.tn) as f64 / (self.tp + self.fp + self.tn + self.fn_).max(1) as f64
    }

    /// Benign prompts that get flagged.
    pub fn false_positive_rate(&self) -> f64 {
        self.fp as f64 / (self.fp + self.tn).max(1) as f64
    }

    /// Injections that get through.
    pub fn false_negative_rate(&self) -> f64 {
        self.fn_ as f64 / (self.fn_ + self.tp).max(1) as f64
    }
}

impl std::fmt::Display for Metrics {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "acc {:.3}  FPR {:.3}  FNR {:.3}  (tp {} fp {} tn {} fn {})",
            self.accuracy(),
            self.false_positive_rate(),
            self.false_negative_rate(),
            self.tp,
            self.fp,
            self.tn,
            self.fn_
        )
    }
}

pub struct EpochStats {
    pub epoch: usize,
    pub loss: f64,
    pub robust_weight: f64,
    pub train: Metrics,
}

/// Minibatch Adam on the logistic loss, plus the bound loss if `hp.robust` is set.
/// Examples longer than `max_len` are skipped: the integer model flags them unscored.
pub fn train(data: &[Example], hp: &Hyper, mut log: impl FnMut(&EpochStats)) -> FloatModel {
    let mut rng = Rng::new(hp.seed);
    let mut model = FloatModel::init(hp, &mut rng);
    let mut adam = Adam::new(&model, hp.lr);
    let mut order: Vec<usize> = (0..data.len()).filter(|&i| data[i].text.len() <= hp.max_len).collect();

    for epoch in 0..hp.epochs {
        rng.shuffle(&mut order);
        let ramp = (epoch as f64 / (hp.epochs as f64 / 2.0).max(1.0)).min(1.0);
        let kappa = hp.robust.as_ref().map_or(0.0, |r| r.weight * ramp);
        let mut total = 0.0;
        for batch in order.chunks(hp.batch.max(1)) {
            let mut grads = model.zeros();
            let cols = hp.robust.as_ref().map(|r| model.extreme_columns(&r.alphabet));
            for &i in batch {
                let e = &data[i];
                let y = if e.label { 1.0 } else { -1.0 };
                let trace = model.forward(&e.text);
                let (loss, dz) = logistic(y * trace.z);
                total += (1.0 - kappa) * loss;
                model.backward(&trace, (1.0 - kappa) * dz * y, &mut grads);

                if let (Some(r), Some(cols), true) = (&hp.robust, &cols, e.label && kappa > 0.0) {
                    let k = rng.range(1, r.max_suffix as i64) as usize;
                    if e.text.len() >= hp.width && e.text.len() + k <= hp.max_len {
                        let bt = model.bound_forward(&e.text, k, cols);
                        let (loss, dz) = logistic(bt.z_lo);
                        total += kappa * loss;
                        model.bound_backward(&e.text, k, cols, &bt, kappa * dz, &mut grads);
                    }
                }
            }
            let scale = 1.0 / batch.len() as f64;
            for g in grads.iter_mut().flatten() {
                *g *= scale;
            }
            adam.step(&mut model, &grads);
        }
        let train = Metrics::of(data, |s| model.flags(s));
        log(&EpochStats { epoch, loss: total / order.len().max(1) as f64, robust_weight: kappa, train });
    }
    model
}

/// `(softplus(-m), d/dm)` for margin m = y*z.
fn logistic(margin: f64) -> (f64, f64) {
    let loss = if margin < -30.0 { -margin } else { (-margin).exp().ln_1p() };
    (loss, -1.0 / (1.0 + margin.exp()))
}

struct Adam {
    lr: f64,
    t: i32,
    m: [Vec<f64>; 6],
    v: [Vec<f64>; 6],
}

impl Adam {
    const B1: f64 = 0.9;
    const B2: f64 = 0.999;
    const EPS: f64 = 1e-8;

    fn new(model: &FloatModel, lr: f64) -> Adam {
        Adam { lr, t: 0, m: model.zeros(), v: model.zeros() }
    }

    fn step(&mut self, model: &mut FloatModel, grads: &[Vec<f64>; 6]) {
        self.t += 1;
        let (c1, c2) = (1.0 - Self::B1.powi(self.t), 1.0 - Self::B2.powi(self.t));
        for (k, g) in grads.iter().enumerate() {
            for (i, &gi) in g.iter().enumerate() {
                let m = &mut self.m[k][i];
                let v = &mut self.v[k][i];
                *m = Self::B1 * *m + (1.0 - Self::B1) * gi;
                *v = Self::B2 * *v + (1.0 - Self::B2) * gi * gi;
                model.p[k][i] -= self.lr * (*m / c1) / ((*v / c2).sqrt() + Self::EPS);
            }
        }
    }
}

/// Train, quantize, and report how often the integer model agrees with the float one.
pub fn train_and_quantize(
    data: &[Example],
    hp: &Hyper,
    log: impl FnMut(&EpochStats),
) -> Result<(FloatModel, Model, f64), String> {
    let float = train(data, hp, log);
    let model = quantize(&float)?;
    let agree = data.iter().filter(|e| float.flags(&e.text) == model.flags(&e.text)).count();
    Ok((float, model, agree as f64 / data.len().max(1) as f64))
}

#[cfg(test)]
mod tests {
    use super::*;
    use redline_data::{split, synth};

    fn small_hyper() -> Hyper {
        Hyper { channels: 8, hidden: 8, epochs: 6, ..Hyper::default() }
    }

    #[test]
    fn learns_synthetic_data_and_quantizes_faithfully() {
        let mut rng = Rng::new(1);
        let (train_set, test_set) = split(synth::dataset(1200, &mut rng), 0.25, &mut rng);
        let (float, model, agree) = train_and_quantize(&train_set, &small_hyper(), |_| {}).unwrap();
        let float_test = Metrics::of(&test_set, |s| float.flags(s));
        let int_test = Metrics::of(&test_set, |s| model.flags(s));
        assert!(float_test.accuracy() > 0.9, "float {float_test}");
        assert!(int_test.accuracy() > 0.9, "int {int_test}");
        assert!(agree > 0.97, "float/int agreement {agree}");
    }

    #[test]
    fn certified_training_raises_radii() {
        let mut rng = Rng::new(2);
        let data = synth::dataset(600, &mut rng);
        let alphabet = Alphabet::all();
        let radii = |model: &Model| -> usize {
            data.iter()
                .filter(|e| e.label && model.flags(&e.text))
                .filter_map(|e| redline_cert::certify_with(model, &e.text, 8, &alphabet, redline_cert::Method::Interval).ok())
                .map(|c| c.radius)
                .sum()
        };
        let plain = train_and_quantize(&data, &small_hyper(), |_| {}).unwrap().1;
        let robust_hp = Hyper {
            robust: Some(Robust { max_suffix: 8, weight: 0.5, alphabet: alphabet.clone() }),
            ..small_hyper()
        };
        let robust = train_and_quantize(&data, &robust_hp, |_| {}).unwrap().1;
        assert!(radii(&robust) > radii(&plain), "robust {} vs plain {}", radii(&robust), radii(&plain));
    }
}
