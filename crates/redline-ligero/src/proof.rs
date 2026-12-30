//! The proof object and its byte encoding.

use redline_crypto::{Digest, Fp};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnOpening {
    pub values: Vec<Fp>,
    pub salt: [u8; 32],
    pub path: Vec<Digest>,
}

/// The three masked polynomials of one repetition, in coefficient form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepPolys {
    /// k coefficients.
    pub code: Vec<Fp>,
    /// 2k coefficients.
    pub linear: Vec<Fp>,
    /// 2k coefficients.
    pub quadratic: Vec<Fp>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub root_u: Digest,
    pub reps: Vec<RepPolys>,
    /// The proof-of-work nonce drawn before the columns.
    pub nonce: u64,
    /// Openings of each external matrix, then of the proof matrix, at the same columns.
    pub open_ext: Vec<Vec<ColumnOpening>>,
    pub open_u: Vec<ColumnOpening>,
}

const MAGIC: &[u8; 4] = b"RLP2";

struct Writer(Vec<u8>);

impl Writer {
    fn u32(&mut self, v: usize) {
        self.0.extend((v as u32).to_le_bytes());
    }
    fn fps(&mut self, v: &[Fp]) {
        self.u32(v.len());
        self.0.extend(v.iter().flat_map(|x| x.value().to_le_bytes()));
    }
    fn opening(&mut self, o: &ColumnOpening) {
        self.fps(&o.values);
        self.0.extend(o.salt);
        self.u32(o.path.len());
        o.path.iter().for_each(|d| self.0.extend(d));
    }
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], String> {
        if self.0.len() < n {
            return Err("proof truncated".into());
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }
    fn u32(&mut self) -> Result<usize, String> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
    }
    fn digest(&mut self) -> Result<Digest, String> {
        Ok(self.take(32)?.try_into().unwrap())
    }
    fn fps(&mut self) -> Result<Vec<Fp>, String> {
        let n = self.u32()?;
        let bytes = self.take(n.checked_mul(8).ok_or("length overflow")?)?;
        bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| {
                let v = u64::from_le_bytes(*c);
                if v < redline_crypto::field::P { Ok(Fp::new(v)) } else { Err("non-canonical field element".to_string()) }
            })
            .collect()
    }
    fn opening(&mut self) -> Result<ColumnOpening, String> {
        let values = self.fps()?;
        let salt = self.digest()?;
        let n = self.u32()?;
        let path = (0..n).map(|_| self.digest()).collect::<Result<_, _>>()?;
        Ok(ColumnOpening { values, salt, path })
    }
}

impl Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(MAGIC.to_vec());
        w.0.extend(self.root_u);
        w.u32(self.reps.len());
        for r in &self.reps {
            w.fps(&r.code);
            w.fps(&r.linear);
            w.fps(&r.quadratic);
        }
        w.0.extend(self.nonce.to_le_bytes());
        w.u32(self.open_ext.len());
        for list in self.open_ext.iter().chain([&self.open_u]) {
            w.u32(list.len());
            list.iter().for_each(|o| w.opening(o));
        }
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Proof, String> {
        let mut r = Reader(bytes);
        if r.take(4)? != MAGIC {
            return Err("not a redline proof".into());
        }
        let root_u = r.digest()?;
        let reps = (0..r.u32()?)
            .map(|_| Ok(RepPolys { code: r.fps()?, linear: r.fps()?, quadratic: r.fps()? }))
            .collect::<Result<_, String>>()?;
        let nonce = u64::from_le_bytes(r.take(8)?.try_into().unwrap());
        let list = |r: &mut Reader| -> Result<Vec<ColumnOpening>, String> { (0..r.u32()?).map(|_| r.opening()).collect() };
        let externals = r.u32()?;
        if externals > 2 {
            return Err("too many external commitments".into());
        }
        let open_ext = (0..externals).map(|_| list(&mut r)).collect::<Result<_, _>>()?;
        let open_u = list(&mut r)?;
        if !r.0.is_empty() {
            return Err("trailing bytes after proof".into());
        }
        Ok(Proof { root_u, reps, nonce, open_ext, open_u })
    }
}
