//! Secret files that hold state: a commitment's proof count and a signing key's next
//! leaf. Both must only ever move forward, on disk, before what they count is released.
//!
//! So a command that uses one takes its lock, reads it, writes the advanced state, and
//! only then proves or signs. The lock keeps two processes from reading the same state,
//! and the atomic write keeps a crash from leaving half a file.

use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};

/// Exclusive use of a secret file, held until dropped.
#[derive(Debug)]
pub struct Lock {
    path: PathBuf,
}

/// Take `path`'s lock: the file `path.lock`, whose creation succeeds for one process only.
/// A lock left by a crash isn't broken automatically, because telling a dead holder
/// from a slow one is guesswork, and guessing wrong reuses a one-time key.
pub fn lock(path: &str) -> Result<Lock, String> {
    let lock = PathBuf::from(format!("{path}.lock"));
    match OpenOptions::new().write(true).create_new(true).open(&lock) {
        Ok(_) => Ok(Lock { path: lock }),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {
            Err(format!("another process holds the lock on {path}; delete {} if none does", lock.display()))
        }
        Err(e) => Err(format!("{}: {e}", lock.display())),
    }
}

impl Drop for Lock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Replace a secret file: write a temporary file beside it, readable by its owner only,
/// flush it to disk, and rename it over the target. A crash leaves the old contents or
/// the new ones.
pub fn write_private(path: &str, contents: &str) -> Result<(), String> {
    let target = Path::new(path);
    let tmp = PathBuf::from(format!("{path}.tmp"));
    let result = write_new(&tmp, contents).and_then(|()| std::fs::rename(&tmp, target)).and_then(|()| {
        // The rename itself is only durable once the directory is.
        let dir = target.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        File::open(dir)?.sync_all()
    });
    result.map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        format!("{path}: {e}")
    })
}

fn write_new(tmp: &Path, contents: &str) -> std::io::Result<()> {
    // One left by a crash was never the real file. Removing it also means the mode below
    // applies: it is only used when a file is created.
    match std::fs::remove_file(tmp) {
        Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
        _ => {}
    }
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut f = options.open(tmp)?;
    f.write_all(contents.as_bytes())?;
    f.sync_all()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp(name: &str) -> String {
        let dir = std::env::temp_dir().join(format!("redline-state-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir.join("secret").to_string_lossy().into_owned()
    }

    #[test]
    fn a_lock_excludes_until_dropped() {
        let path = temp("lock");
        let held = lock(&path).unwrap();
        assert!(lock(&path).unwrap_err().contains("another process holds the lock"));
        drop(held);
        lock(&path).unwrap();
    }

    #[test]
    fn writes_replace_whole_files_past_a_crashed_one() {
        let path = temp("write");
        write_private(&path, "old and longer").unwrap();
        // A crash between the write and the rename: the target still reads as before.
        std::fs::write(format!("{path}.tmp"), "ne").unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "old and longer");
        write_private(&path, "new").unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "new");
        assert!(!Path::new(&format!("{path}.tmp")).exists());
    }

    #[cfg(unix)]
    #[test]
    fn secrets_are_readable_by_their_owner_only() {
        use std::os::unix::fs::PermissionsExt;
        let path = temp("mode");
        // Even over a file, or a leftover temporary, that anyone could read.
        std::fs::write(&path, "x").unwrap();
        std::fs::write(format!("{path}.tmp"), "x").unwrap();
        write_private(&path, "y").unwrap();
        assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
    }
}
