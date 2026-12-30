//! Runs the built `redline` binary in a directory of its own, on a tiny random guard.
#![allow(dead_code)] // each test binary uses its own part of this

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use redline_cert::{Method, certify_with};
use redline_model::rng::Rng;
use redline_model::{Alphabet, Model, io};

pub struct Lab {
    pub dir: PathBuf,
    pub model: Model,
    /// A prompt the guard flags, with a certified (interval) radius of at least 1.
    pub text: String,
    pub radius: usize,
}

/// Exit status, stdout and stderr of one command.
pub struct Run {
    pub ok: bool,
    pub out: String,
    pub err: String,
}

impl Run {
    #[track_caller]
    pub fn succeeds(self) -> Run {
        assert!(self.ok, "failed: {}{}", self.out, self.err);
        self
    }

    /// Refused with an error that says `why`, and not by crashing.
    #[track_caller]
    pub fn refuses(self, why: &str) {
        assert!(!self.ok, "accepted: {}", self.out);
        assert!(!self.err.contains("panicked"), "crashed: {}", self.err);
        assert!(self.err.contains(why), "refused for another reason: {}", self.err);
    }
}

pub const MAX_LEN: usize = 40;

impl Lab {
    /// A fresh directory holding `guard.txt`.
    pub fn new(name: &str) -> Lab {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!("redline-{name}-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        std::fs::create_dir_all(&dir).unwrap();
        let mut rng = Rng::new(1);
        let (model, text, radius) = loop {
            let model = Model::random(&mut rng, 2, 2, 2, MAX_LEN);
            let text: String = (0..12).map(|_| rng.range(97, 122) as u8 as char).collect();
            if !model.flags(text.as_bytes()) {
                continue;
            }
            let radius = certify_with(&model, text.as_bytes(), 4, &Alphabet::from_bytes(b"abc"), Method::Interval).unwrap().radius;
            if (1..4).contains(&radius) {
                break (model, text, radius);
            }
        };
        std::fs::write(dir.join("guard.txt"), io::to_text(&model)).unwrap();
        Lab { dir, model, text, radius }
    }

    /// Run `redline`, with the words of `args` split on spaces. Paths are relative to the lab.
    pub fn run(&self, args: &str) -> Run {
        let out = Command::new(env!("CARGO_BIN_EXE_redline")).args(args.split_ascii_whitespace()).current_dir(&self.dir).output().unwrap();
        Run { ok: out.status.success(), out: String::from_utf8_lossy(&out.stdout).into(), err: String::from_utf8_lossy(&out.stderr).into() }
    }

    pub fn commit(&self) {
        self.run("commit --model guard.txt --out c --secret s").succeeds();
    }

    pub fn read(&self, file: &str) -> String {
        std::fs::read_to_string(self.dir.join(file)).unwrap()
    }

    pub fn write(&self, file: &str, contents: &str) {
        std::fs::write(self.dir.join(file), contents).unwrap();
    }

    /// Copy `from` to `to` with the line that starts with `key` replaced.
    pub fn edit(&self, from: &str, to: &str, key: &str, line: &str) {
        let text = self.read(from);
        let prefix = format!("{key} ");
        assert_eq!(text.lines().filter(|l| l.starts_with(&prefix)).count(), 1, "{key} in {from}");
        let new: String = text.lines().map(|l| if l.starts_with(&prefix) { format!("{line}\n") } else { format!("{l}\n") }).collect();
        self.write(to, &new);
    }
}

impl Drop for Lab {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
