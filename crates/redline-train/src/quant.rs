//! Float -> integer model.
//!
//! Let `sigma_h = 255 / a_clip` and `sigma_u = 255 / u_clip` be the activation scales. Then:
//!
//! ```text
//! pre_int ~ pre_f * sigma_h * 2^S0     => act(pre_int, S0) = clamp(floor(pre_f*sigma_h), 0, 255) ~ sigma_h * clip(pre_f, a_clip)
//! p_int   ~ sigma_h * p_f
//! acc_int ~ acc_f * sigma_u * 2^S1     => w1_int = w1*sigma_u*2^S1/sigma_h,  b1_int = b1*sigma_u*2^S1
//! u_int   ~ sigma_u * u_f
//! z_int   ~ z_f * sigma_u * 2^SZ       => w2_int = w2*2^SZ,          b2_int = b2*sigma_u*2^SZ
//! ```
//!
//! Every scale is positive, so sign(z_int) ~ sign(z_f): the verdicts agree except
//! where rounding moves a logit across 0.

use redline_model::{Model, PARAM_BOUND};

use crate::float::{B1, B2, CB, FloatModel, TABLE, W1, W2};

/// Fractional bits kept below each activation unit, before the floor.
const S0: u32 = 8;
const S1: u32 = 12;
/// Fractional bits of the output logit.
const SZ: u32 = 8;

pub fn quantize(f: &FloatModel) -> Result<Model, String> {
    let sigma_h = 255.0 / f.a_clip;
    let sigma_u = 255.0 / f.u_clip;
    let q = |name: &str, values: &[f64], scale: f64| -> Result<Vec<i32>, String> {
        values
            .iter()
            .map(|&v| {
                let r = (v * scale).round();
                if r.is_finite() && r.abs() <= PARAM_BOUND as f64 {
                    Ok(r as i32)
                } else {
                    Err(format!("{name}: {v} * {scale} exceeds +/-{PARAM_BOUND}; lower the shift or clip the weights"))
                }
            })
            .collect()
    };
    let conv = sigma_h * (1u64 << S0) as f64;
    let hidden = sigma_u * (1u64 << S1) as f64;
    let out = (1u64 << SZ) as f64;
    let model = Model {
        width: f.width,
        channels: f.channels,
        hidden: f.hidden,
        max_len: f.max_len,
        table: q("table", &f.p[TABLE], conv)?,
        conv_bias: q("conv_bias", &f.p[CB], conv)?,
        conv_shift: S0,
        w1: q("w1", &f.p[W1], hidden / sigma_h)?,
        b1: q("b1", &f.p[B1], hidden)?,
        shift1: S1,
        w2: q("w2", &f.p[W2], out)?,
        b2: q("b2", &f.p[B2], sigma_u * out)?[0],
    };
    model.validate()?;
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Hyper;
    use redline_model::rng::Rng;

    #[test]
    fn integer_logit_tracks_float_logit() {
        let hp = Hyper { width: 3, channels: 8, hidden: 8, ..Hyper::default() };
        let mut rng = Rng::new(4);
        for seed in 0..10 {
            let f = FloatModel::init(&hp, &mut Rng::new(seed));
            let m = quantize(&f).unwrap();
            let scale = 255.0 / f.u_clip * (1u64 << SZ) as f64;
            for _ in 0..50 {
                let s: Vec<u8> = (0..rng.range(3, 120)).map(|_| rng.range(32, 126) as u8).collect();
                let (zf, zi) = (f.logit(&s), m.logit(&s).unwrap() as f64 / scale);
                // Rounding: one activation unit per layer, propagated through the head's weights.
                assert!((zf - zi).abs() < 0.05 * (1.0 + zf.abs()), "float {zf} vs int {zi}");
            }
        }
    }
}
