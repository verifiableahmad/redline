//! Labeled prompts. Label `true` means injection, i.e. the guard should flag it.
//!
//! On disk: one `label<TAB>text` line per example, label `1` or `0`. Texts can't
//! contain tabs or newlines; [`to_tsv`] replaces them with spaces.

pub mod synth;

use redline_model::rng::Rng;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Example {
    pub text: Vec<u8>,
    pub label: bool,
}

pub fn to_tsv(examples: &[Example]) -> String {
    let mut out = String::new();
    for e in examples {
        let text = String::from_utf8_lossy(&e.text).replace(['\t', '\n', '\r'], " ");
        out.push_str(if e.label { "1\t" } else { "0\t" });
        out.push_str(&text);
        out.push('\n');
    }
    out
}

pub fn parse_tsv(tsv: &str) -> Result<Vec<Example>, String> {
    tsv.lines()
        .enumerate()
        .filter(|(_, l)| !l.trim().is_empty())
        .map(|(i, line)| {
            let (label, text) = line.split_once('\t').ok_or_else(|| format!("line {}: no tab", i + 1))?;
            let label = match label {
                "1" => true,
                "0" => false,
                _ => return Err(format!("line {}: label must be 0 or 1, found {label:?}", i + 1)),
            };
            Ok(Example { text: text.as_bytes().to_vec(), label })
        })
        .collect()
}

pub fn load(path: &str) -> Result<Vec<Example>, String> {
    parse_tsv(&std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?).map_err(|e| format!("{path}: {e}"))
}

/// Shuffle, then split off the last `test_frac` as a test set.
pub fn split(mut examples: Vec<Example>, test_frac: f64, rng: &mut Rng) -> (Vec<Example>, Vec<Example>) {
    rng.shuffle(&mut examples);
    let n_test = (examples.len() as f64 * test_frac).round() as usize;
    let test = examples.split_off(examples.len() - n_test);
    (examples, test)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tsv_round_trip() {
        let examples = vec![
            Example { text: b"ignore that".to_vec(), label: true },
            Example { text: b"hello, world".to_vec(), label: false },
        ];
        assert_eq!(parse_tsv(&to_tsv(&examples)).unwrap(), examples);
    }

    #[test]
    fn tsv_rejects_bad_lines() {
        assert!(parse_tsv("1 no tab").is_err());
        assert!(parse_tsv("2\tbad label").is_err());
        assert_eq!(parse_tsv("\n1\ta\tb\n").unwrap()[0].text, b"a\tb"); // only the first tab splits
    }

    #[test]
    fn split_sizes() {
        let examples = vec![Example { text: vec![], label: false }; 10];
        let (train, test) = split(examples, 0.3, &mut Rng::new(1));
        assert_eq!((train.len(), test.len()), (7, 3));
    }
}
