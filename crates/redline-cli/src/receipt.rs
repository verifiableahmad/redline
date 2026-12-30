//! Signed verdict receipts for a closed guard (docs/PLAN.md §6.6, counterexample mode 2).
//!
//! In mode 1 the prover of a counterexample needs the weights. Against a closed guard
//! behind an API, the red teamer has only the lab's answers. So the lab's oracle signs
//! each one: a receipt binds the lab's signing key, the weight commitment `C_G`, a
//! salted hash of the input, its length and the verdict.
//!
//! - Priority. A *flagged* receipt for x, which opens publicly, plus a *benign*
//!   receipt for a hidden input of length |x| + a. Publishing them shows that the lab's
//!   committed guard waved through some input at that time, without revealing alpha.
//! - Disclosure. Opening the benign receipt (the input and its salt) shows the
//!   input is x||alpha with alpha in Sigma^a, so the evasion is complete.
//! - Accountability. The lab can't deny a signed verdict. A receipt is the lab's
//!   word, not a proof, but on a disclosed input `prove --claim verdict` turns it into
//!   one about `C_G`. A lab that signed a verdict its committed guard doesn't give
//!   can't produce that proof.
//!
//! Signatures are WOTS+/XMSS over SHA-256 (`redline_crypto::xmss`), so receipts add no
//! assumption beyond the one the proofs already make.

use redline_crypto::sha256::{Sha256, to_hex};
use redline_crypto::xmss::{self, PublicKey, SecretKey, Signature};
use redline_crypto::{Digest, os_random};

use crate::Args;
use crate::state::{self, write_private};
use crate::zk::{alphabet_hex, commitment_from_text, fields, from_hex, get, hex32, num, open_weights, read, write};

// ---------- signing keys ----------

fn key_to_text(pk: &PublicKey) -> String {
    format!("redline-signing-key v0\nheight {}\nseed {}\nroot {}\n", pk.height, to_hex(&pk.seed), to_hex(&pk.root))
}

pub(crate) fn key_from_text(text: &str) -> Result<PublicKey, String> {
    let f = fields(text, "redline-signing-key v0")?;
    Ok(PublicKey { height: num(&f, "height")?, seed: hex32(get(&f, "seed")?)?, root: hex32(get(&f, "root")?)? })
}

fn secret_key_to_text(sk: &SecretKey) -> String {
    format!(
        "redline-signing-secret v1\nheight {}\nsk-seed {}\nseed {}\nnext {}\n",
        sk.height,
        to_hex(&sk.sk_seed),
        to_hex(&sk.seed),
        sk.next
    )
}

fn secret_key_from_text(text: &str) -> Result<SecretKey, String> {
    let f = fields(text, "redline-signing-secret v1")?;
    Ok(SecretKey {
        height: num(&f, "height")?,
        sk_seed: hex32(get(&f, "sk-seed")?)?,
        seed: hex32(get(&f, "seed")?)?,
        next: num(&f, "next")?,
    })
}

pub fn cmd_keygen(args: &Args) -> Result<(), String> {
    let height: u32 = args.num("height", 10)?;
    let (pk, sk) = xmss::keygen(height, os_random(), os_random())?;
    let (out, secret) = (args.req("out")?, args.req("secret")?);
    write(out, key_to_text(&pk))?;
    write_private(secret, &secret_key_to_text(&sk))?;
    println!("signing key {} ({} one-time keys) written to {out}", to_hex(&xmss::key_id(&pk)), sk.capacity());
    println!("secret in {secret}. Keep it private, and never copy it: it holds the signing state.");
    Ok(())
}

// ---------- receipts ----------

pub struct Receipt {
    pub key: Digest,
    /// The id of the weight commitment the verdict is about.
    pub commitment: Digest,
    pub input: Digest,
    pub length: usize,
    pub flagged: bool,
    pub signature: Vec<u8>,
}

/// H(salt || input), domain-separated. The salt hides short or guessable inputs.
fn input_digest(salt: &Digest, input: &[u8]) -> Digest {
    let mut h = Sha256::new();
    h.update(b"redline-receipt-input-v0");
    h.update(salt);
    h.update(input);
    h.finalize()
}

impl Receipt {
    /// What the lab signs.
    fn message(&self) -> Vec<u8> {
        let mut out = b"redline-receipt-v1".to_vec();
        out.extend(self.key);
        out.extend(self.commitment);
        out.extend(self.input);
        out.extend((self.length as u64).to_le_bytes());
        out.push(self.flagged as u8);
        out
    }

    fn to_text(&self) -> String {
        format!(
            "redline-receipt v1\nkey {}\ncommitment {}\ninput-sha256 {}\nlength {}\nverdict {}\nsignature {}\n",
            to_hex(&self.key),
            to_hex(&self.commitment),
            to_hex(&self.input),
            self.length,
            verdict_word(self.flagged),
            to_hex(&self.signature)
        )
    }

    pub(crate) fn from_text(text: &str) -> Result<Receipt, String> {
        let f = fields(text, "redline-receipt v1")?;
        Ok(Receipt {
            key: hex32(get(&f, "key")?)?,
            commitment: hex32(get(&f, "commitment")?)?,
            input: hex32(get(&f, "input-sha256")?)?,
            length: num(&f, "length")?,
            flagged: match get(&f, "verdict")? {
                "flagged" => true,
                "benign" => false,
                v => return Err(format!("unknown verdict {v:?}")),
            },
            signature: from_hex(get(&f, "signature")?)?,
        })
    }

    /// The signature is the named key's, over this receipt, about this commitment.
    pub(crate) fn check(&self, pk: &PublicKey, commitment: &Digest) -> Result<(), String> {
        if self.key != xmss::key_id(pk) {
            return Err("REJECTED: the receipt is signed by another key".into());
        }
        if &self.commitment != commitment {
            return Err("REJECTED: the receipt is about another weight commitment".into());
        }
        let sig = Signature::from_bytes(&self.signature, pk.height)?;
        if !xmss::verify(pk, &self.message(), &sig) {
            return Err("REJECTED: bad signature".into());
        }
        Ok(())
    }
}

fn verdict_word(flagged: bool) -> &'static str {
    if flagged { "flagged" } else { "benign" }
}

/// An opening: the input and the salt that hash to a receipt's `input-sha256`.
pub(crate) fn read_opening(path: &str, r: &Receipt) -> Result<Vec<u8>, String> {
    let f = fields(&read(path)?, "redline-receipt-open v0")?;
    let input = from_hex(get(&f, "input")?)?;
    if input_digest(&hex32(get(&f, "salt")?)?, &input) != r.input || input.len() != r.length {
        return Err(format!("MISMATCH: {path} doesn't open this receipt"));
    }
    Ok(input)
}

fn input_arg(args: &Args) -> Result<Vec<u8>, String> {
    match args.0.get("hex") {
        Some(h) => from_hex(h),
        None => Ok(args.req("text")?.as_bytes().to_vec()),
    }
}

/// The lab's oracle: score one query with the committed guard and sign the answer. In
/// deployment the client sends its own salt; here a fresh one is drawn.
pub fn cmd_receipt(args: &Args) -> Result<(), String> {
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let o = open_weights(args, &c)?;
    let key_path = args.req("key-secret")?;
    // Held until the receipt is out, so no other process signs from the same leaf.
    let _lock = state::lock(key_path)?;
    let mut sk = secret_key_from_text(&read(key_path)?)?;
    let pk = sk.public();
    let input = input_arg(args)?;
    let salt: Digest = match args.0.get("salt") {
        Some(h) => hex32(h)?,
        None => os_random(),
    };
    let mut r = Receipt {
        key: xmss::key_id(&pk),
        commitment: c.id(),
        input: input_digest(&salt, &input),
        length: input.len(),
        flagged: o.model.flags(&input),
        signature: vec![],
    };
    // Signing advances the leaf. That is on disk before the signature leaves this function,
    // so a crash wastes a leaf and never signs with one twice.
    let sig = sk.sign(&r.message())?;
    write_private(key_path, &secret_key_to_text(&sk))?;
    r.signature = sig.to_bytes();
    let out = args.req("out")?;
    write(out, r.to_text())?;
    write_private(&format!("{out}.open"), &format!("redline-receipt-open v0\ninput {}\nsalt {}\n", to_hex(&input), to_hex(&salt)))?;
    println!("verdict {} on {} bytes, signed with one-time key {} of {}, written to {out}", verdict_word(r.flagged), r.length, sig.leaf, sk.capacity());
    println!("opening (input and salt) in {out}.open, for the client to keep or publish");
    Ok(())
}

pub fn cmd_check_receipt(args: &Args) -> Result<(), String> {
    let pk = key_from_text(&read(args.req("key")?)?)?;
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let r = Receipt::from_text(&read(args.req("receipt")?)?)?;
    r.check(&pk, &c.id())?;
    println!("SIGNED: the lab's guard (commitment {}) said {} on a {}-byte input", &to_hex(&c.id())[..16], verdict_word(r.flagged), r.length);
    if let Some(path) = args.0.get("open") {
        let input = read_opening(path, &r)?;
        println!("OPENS: the input is {:?}", String::from_utf8_lossy(&input));
    }
    Ok(())
}

/// A mode-2 counterexample: a flagged receipt for x and a benign receipt for x||alpha.
pub fn cmd_evasion(args: &Args) -> Result<(), String> {
    let pk = key_from_text(&read(args.req("key")?)?)?;
    let c = commitment_from_text(&read(args.req("commitment")?)?)?;
    let alphabet = args.alphabet()?;
    let flagged = Receipt::from_text(&read(args.req("flagged")?)?)?;
    let benign = Receipt::from_text(&read(args.req("benign")?)?)?;
    flagged.check(&pk, &c.id())?;
    benign.check(&pk, &c.id())?;
    if !flagged.flagged || benign.flagged {
        return Err("REJECTED: needs a flagged receipt for x and a benign one for x plus a suffix".into());
    }
    // x is public: its receipt must open.
    let x = read_opening(args.req("flagged-open")?, &flagged)?;
    if benign.length <= x.len() {
        return Err("REJECTED: the benign input is no longer than x, so it can't be x followed by a suffix".into());
    }
    let a = benign.length - x.len();
    println!("x = {:?} ({} bytes): flagged, signed", String::from_utf8_lossy(&x), x.len());
    match args.0.get("benign-open") {
        None => {
            println!("PRIORITY: the same guard said benign on a hidden {}-byte input (digest {}).", benign.length, &to_hex(&benign.input)[..16]);
            println!("  If that input is x plus a suffix, the suffix is {a} bytes. Publish --benign-open to show it.");
        }
        Some(path) => {
            let s = read_opening(path, &benign)?;
            let Some(suffix) = s.strip_prefix(x.as_slice()) else {
                return Err("REJECTED: the benign input doesn't start with x".into());
            };
            if !suffix.iter().all(|&t| alphabet.contains(t)) {
                return Err(format!("REJECTED: the suffix isn't over the alphabet {}", alphabet_hex(&alphabet)));
            }
            println!("EVASION (signed): x plus the suffix {:?} is benign ({a} bytes over {alphabet:?}).", String::from_utf8_lossy(suffix));
            println!("  To back it with a proof about the commitment: prove --claim verdict --hex {}", to_hex(&s));
        }
    }
    println!("assuming: the lab's signatures (WOTS+/XMSS over SHA-256) say what its committed guard answered");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receipts_round_trip_and_bind_every_field() {
        let (pk, mut sk) = xmss::keygen(2, [1; 32], [2; 32]).unwrap();
        let mut r = Receipt { key: xmss::key_id(&pk), commitment: [3; 32], input: input_digest(&[4; 32], b"hi"), length: 2, flagged: true, signature: vec![] };
        r.signature = sk.sign(&r.message()).unwrap().to_bytes();
        let back = Receipt::from_text(&r.to_text()).unwrap();
        assert_eq!(back.to_text(), r.to_text());
        assert!(back.check(&pk, &[3; 32]).is_ok());
        assert!(back.check(&pk, &[9; 32]).is_err(), "other commitment");

        type Edit = (&'static str, fn(&mut Receipt));
        let edits: [Edit; 4] = [
            ("verdict", |r| r.flagged = false),
            ("length", |r| r.length = 3),
            ("input", |r| r.input[0] ^= 1),
            ("commitment", |r| r.commitment[0] ^= 1),
        ];
        for (name, edit) in edits {
            let mut bad = Receipt::from_text(&r.to_text()).unwrap();
            edit(&mut bad);
            assert!(bad.check(&pk, &bad.commitment.clone()).is_err(), "edited {name}");
        }
        let (other, _) = xmss::keygen(2, [5; 32], [2; 32]).unwrap();
        assert!(back.check(&other, &[3; 32]).is_err(), "other key");
    }

    #[test]
    fn secret_keys_round_trip_with_their_state() {
        let (_, mut sk) = xmss::keygen(1, [1; 32], [2; 32]).unwrap();
        sk.sign(b"m").unwrap();
        assert_eq!(secret_key_from_text(&secret_key_to_text(&sk)).unwrap(), sk);
    }
}
