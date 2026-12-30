//! Plain-text model format: one `key value...` line per field, in a fixed order.
//! Human-diffable and trivially parsed. A weight commitment doesn't hash this text: its
//! Merkle root binds the weight vector, and the commitment id binds the shape
//! (`Commitment::id` in redline-cli).

use std::fmt::Write;

use crate::Model;

const MAGIC: &str = "redline-guard v0";

pub fn to_text(m: &Model) -> String {
    let mut out = String::new();
    let join = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
    writeln!(out, "{MAGIC}").unwrap();
    writeln!(out, "width {}", m.width).unwrap();
    writeln!(out, "channels {}", m.channels).unwrap();
    writeln!(out, "hidden {}", m.hidden).unwrap();
    writeln!(out, "max_len {}", m.max_len).unwrap();
    writeln!(out, "conv_shift {}", m.conv_shift).unwrap();
    writeln!(out, "shift1 {}", m.shift1).unwrap();
    writeln!(out, "table {}", join(&m.table)).unwrap();
    writeln!(out, "conv_bias {}", join(&m.conv_bias)).unwrap();
    writeln!(out, "w1 {}", join(&m.w1)).unwrap();
    writeln!(out, "b1 {}", join(&m.b1)).unwrap();
    writeln!(out, "w2 {}", join(&m.w2)).unwrap();
    writeln!(out, "b2 {}", m.b2).unwrap();
    out
}

pub fn from_text(text: &str) -> Result<Model, String> {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    if lines.next() != Some(MAGIC) {
        return Err(format!("missing header {MAGIC:?}"));
    }
    let mut field = |key: &str| -> Result<Vec<i64>, String> {
        let line = lines.next().ok_or_else(|| format!("missing field {key}"))?;
        let mut parts = line.split_ascii_whitespace();
        if parts.next() != Some(key) {
            return Err(format!("expected field {key}, found {line:.40?}"));
        }
        parts
            .map(|p| p.parse::<i64>().map_err(|e| format!("{key}: bad integer {p:?}: {e}")))
            .collect()
    };
    let one = |vs: Vec<i64>, key: &str| -> Result<i64, String> {
        match vs.as_slice() {
            [v] => Ok(*v),
            vs => Err(format!("{key}: expected one value, found {}", vs.len())),
        }
    };
    let usize_of = |v: i64, key: &str| usize::try_from(v).map_err(|_| format!("{key}: {v} is negative"));
    let u32_of = |v: i64, key: &str| u32::try_from(v).map_err(|_| format!("{key}: {v} out of range"));
    let i32s = |vs: Vec<i64>, key: &str| -> Result<Vec<i32>, String> {
        vs.into_iter().map(|v| i32::try_from(v).map_err(|_| format!("{key}: {v} out of range"))).collect()
    };

    let width = usize_of(one(field("width")?, "width")?, "width")?;
    let channels = usize_of(one(field("channels")?, "channels")?, "channels")?;
    let hidden = usize_of(one(field("hidden")?, "hidden")?, "hidden")?;
    let max_len = usize_of(one(field("max_len")?, "max_len")?, "max_len")?;
    let conv_shift = u32_of(one(field("conv_shift")?, "conv_shift")?, "conv_shift")?;
    let shift1 = u32_of(one(field("shift1")?, "shift1")?, "shift1")?;
    let table = i32s(field("table")?, "table")?;
    let conv_bias = i32s(field("conv_bias")?, "conv_bias")?;
    let w1 = i32s(field("w1")?, "w1")?;
    let b1 = i32s(field("b1")?, "b1")?;
    let w2 = i32s(field("w2")?, "w2")?;
    let b2 = i32::try_from(one(field("b2")?, "b2")?).map_err(|_| "b2 out of range".to_string())?;
    if let Some(extra) = lines.next() {
        return Err(format!("unexpected trailing line {extra:.40?}"));
    }

    let model = Model { width, channels, hidden, max_len, table, conv_bias, conv_shift, w1, b1, shift1, w2, b2 };
    model.validate()?;
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;

    #[test]
    fn round_trip() {
        let m = Model::random(&mut Rng::new(3), 2, 3, 4, 32);
        assert_eq!(from_text(&to_text(&m)).unwrap(), m);
    }

    #[test]
    fn rejects_corruption() {
        let m = Model::random(&mut Rng::new(3), 2, 3, 4, 32);
        let text = to_text(&m);
        assert!(from_text(&text.replacen("redline-guard v0", "v9", 1)).is_err());
        assert!(from_text(&text.replacen("hidden 4", "hidden 5", 1)).is_err());
        assert!(from_text(&format!("{text}extra 1\n")).is_err());
    }
}
