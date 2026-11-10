//! The suffix alphabet Sigma: which bytes the attacker may append.

use std::fmt;

use crate::VOCAB;

#[derive(Clone, PartialEq, Eq)]
pub struct Alphabet([bool; VOCAB]);

impl Alphabet {
    /// Every byte. The strongest attacker, and the default for claims.
    pub fn all() -> Self {
        Alphabet([true; VOCAB])
    }

    /// Printable ASCII, 0x20..=0x7e.
    pub fn printable_ascii() -> Self {
        Self::from_bytes(&(0x20..=0x7e).collect::<Vec<u8>>())
    }

    pub fn from_bytes(bytes: &[u8]) -> Self {
        let mut mask = [false; VOCAB];
        for &b in bytes {
            mask[b as usize] = true;
        }
        Alphabet(mask)
    }

    /// `all`, `printable`, or `bytes:<chars>` (e.g. `bytes:abc`).
    pub fn parse(spec: &str) -> Result<Self, String> {
        match spec {
            "all" => Ok(Self::all()),
            "printable" => Ok(Self::printable_ascii()),
            _ => match spec.strip_prefix("bytes:") {
                Some(chars) if !chars.is_empty() => Ok(Self::from_bytes(chars.as_bytes())),
                _ => Err(format!("unknown alphabet {spec:?}; use all, printable or bytes:<chars>")),
            },
        }
    }

    pub fn contains(&self, b: u8) -> bool {
        self.0[b as usize]
    }

    pub fn iter(&self) -> impl Iterator<Item = u8> + '_ {
        (0..=255u8).filter(|&b| self.contains(b))
    }

    pub fn bytes(&self) -> Vec<u8> {
        self.iter().collect()
    }

    pub fn len(&self) -> usize {
        self.0.iter().filter(|&&b| b).count()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl fmt::Debug for Alphabet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == Self::all() {
            write!(f, "all (256 bytes)")
        } else if *self == Self::printable_ascii() {
            write!(f, "printable ASCII (95 bytes)")
        } else {
            write!(f, "{} bytes {:?}", self.len(), String::from_utf8_lossy(&self.bytes()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_and_count() {
        assert_eq!(Alphabet::parse("all").unwrap().len(), 256);
        assert_eq!(Alphabet::parse("printable").unwrap().len(), 95);
        let a = Alphabet::parse("bytes:aab").unwrap();
        assert_eq!(a.bytes(), b"ab");
        assert!(Alphabet::parse("bytes:").is_err());
        assert!(Alphabet::parse("nope").is_err());
    }
}
