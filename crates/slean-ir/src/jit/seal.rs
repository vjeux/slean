//! spec 003 FR14: the shared libraries slean-ir caches on disk (ahead-of-time libraries, plugin
//! shims and their SONAME stubs) are loaded only when this user's slean built them. Each one is
//! sealed when it is written: a keyed BLAKE3 hash of its bytes under a per-user secret kept
//! outside every cache (`$SLEAN_SEAL_KEY`, else `$XDG_CONFIG_HOME/slean/seal.key`, else
//! `~/.config/slean/seal.key`, readable by its owner only), stored next to it as `<lib>.seal`.
//! A library whose seal is missing, or does not match its bytes under this key (another user's or
//! machine's cache, a downloaded or edited file), is refused and never `dlopen`ed. (The path is
//! loaded right after its bytes check: only someone who can already write the user's files could
//! swap it in between.)

use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// A per-user secret: the key of every seal.
pub type Key = [u8; 32];

/// Where the key lives: `$SLEAN_SEAL_KEY`, else `$XDG_CONFIG_HOME/slean/seal.key`, else
/// `$HOME/.config/slean/seal.key`.
pub fn key_path() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("SLEAN_SEAL_KEY") {
        return Some(PathBuf::from(p));
    }
    let base = std::env::var_os("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config")))?;
    Some(base.join("slean").join("seal.key"))
}

/// The key at `path`, made (32 bytes of the system's randomness, owner-only) when there is none.
/// A key others may read is refused: whoever reads it could seal a library.
pub fn key_at(path: &Path) -> Result<Key, String> {
    if !path.exists() {
        make_key(path)?;
    }
    let meta = std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o077 != 0 {
            return Err(format!(
                "{}: the seal key is readable or writable by others (mode {:o}); refusing it",
                path.display(),
                meta.permissions().mode() & 0o777
            ));
        }
    }
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    bytes
        .try_into()
        .map_err(|_| format!("{}: a seal key is 32 bytes", path.display()))
}

/// Writes a new key at `path`, unless another process just did: a complete file is linked into
/// place, so that a reader never sees a partial key.
fn make_key(path: &Path) -> Result<(), String> {
    let dir = path.parent().ok_or("a seal key path has a directory")?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut key = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut key))
        .map_err(|e| format!("/dev/urandom: {e}"))?;
    let tmp = dir.join(format!(".seal.key.{}", std::process::id()));
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    opts.open(&tmp)
        .and_then(|mut f| f.write_all(&key))
        .map_err(|e| format!("{}: {e}", tmp.display()))?;
    let linked = std::fs::hard_link(&tmp, path);
    let _ = std::fs::remove_file(&tmp);
    match linked {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// This user's key ([`key_path`]).
pub fn key() -> Result<Key, String> {
    key_at(&key_path().ok_or("no place for the seal key (neither HOME nor SLEAN_SEAL_KEY)")?)
}

/// Where the seal of `lib` is.
pub fn seal_path(lib: &Path) -> PathBuf {
    let mut s = lib.as_os_str().to_owned();
    s.push(".seal");
    PathBuf::from(s)
}

/// The seal of `bytes` under `key`.
fn mac(key: &Key, bytes: &[u8]) -> blake3::Hash {
    blake3::keyed_hash(key, bytes)
}

/// Seals the library `built` under `key` as the library `lib` (the name it is about to be
/// renamed to, or its own): writes `<lib>.seal` (complete, then renamed into place).
pub fn seal_as_with(key: &Key, built: &Path, lib: &Path) -> Result<(), String> {
    let bytes = std::fs::read(built).map_err(|e| format!("{}: {e}", built.display()))?;
    let seal = seal_path(lib);
    let tmp = seal_path(&lib.with_extension(format!("{}.tmp", std::process::id())));
    std::fs::write(&tmp, mac(key, &bytes).to_hex().as_bytes())
        .map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, &seal).map_err(|e| format!("{}: {e}", seal.display()))
}

/// [`seal_as_with`] under this user's key.
pub fn seal_as(built: &Path, lib: &Path) -> Result<(), String> {
    seal_as_with(&key()?, built, lib)
}

/// Checks `lib` against its seal under `key`.
pub fn verify_with(key: &Key, lib: &Path) -> Result<(), String> {
    let seal = seal_path(lib);
    let want = std::fs::read_to_string(&seal).map_err(|_| {
        format!(
            "{}: not sealed (no {}): not built by this user's slean",
            lib.display(),
            seal.display()
        )
    })?;
    let want = blake3::Hash::from_hex(want.trim())
        .map_err(|_| format!("{}: a malformed seal", seal.display()))?;
    let mut f = std::fs::File::open(lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes)
        .map_err(|e| format!("{}: {e}", lib.display()))?;
    // `blake3::Hash`'s equality is constant-time.
    if mac(key, &bytes) != want {
        return Err(format!(
            "{}: its seal does not match (changed, or sealed by another user's slean); refusing it",
            lib.display()
        ));
    }
    Ok(())
}

/// Loads (`dlopen`, globally, recorded for symbol lookups) the cached library `lib` if its seal
/// holds under `key`; refuses it otherwise.
pub fn load_with(key: &Key, lib: &Path) -> Result<(), String> {
    verify_with(key, lib)?;
    crate::abi::load_library(lib)
}

/// [`load_with`], without recording the library for symbol lookups (`abi::open_library`).
pub fn open_with(key: &Key, lib: &Path) -> Result<(), String> {
    verify_with(key, lib)?;
    crate::abi::open_library(lib)
}

/// [`load_with`] under this user's key.
pub fn load(lib: &Path) -> Result<(), String> {
    load_with(&key()?, lib)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-seal-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 003 FR14: a cached library loads only with its seal under this user's key. One that
    /// was changed after sealing, one sealed under another key, and one with no seal are refused,
    /// each with its reason.
    #[test]
    fn only_a_library_sealed_under_this_key_verifies() {
        let d = dir("verify");
        let lib = d.join("libx.so");
        std::fs::write(&lib, b"\x7fELF pretend library bytes").unwrap();
        let (key, other) = ([7u8; 32], [8u8; 32]);
        assert!(verify_with(&key, &lib).unwrap_err().contains("not sealed"));
        seal_as_with(&key, &lib, &lib).unwrap();
        verify_with(&key, &lib).expect("sealed under this key");
        assert!(
            verify_with(&other, &lib)
                .unwrap_err()
                .contains("does not match")
        );
        std::fs::write(&lib, b"\x7fELF pretend library bytes, edited").unwrap();
        assert!(
            verify_with(&key, &lib)
                .unwrap_err()
                .contains("does not match")
        );
        std::fs::write(seal_path(&lib), b"not a hash").unwrap();
        assert!(verify_with(&key, &lib).unwrap_err().contains("malformed"));
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 003 FR14: a library sealed under the name it is renamed to verifies there (the
    /// writers seal before they rename into place).
    #[test]
    fn a_library_sealed_before_its_rename_verifies_after_it() {
        let d = dir("rename");
        let (tmp, lib) = (d.join("liby.so.123.tmp"), d.join("liby.so"));
        std::fs::write(&tmp, b"bytes").unwrap();
        let key = [9u8; 32];
        seal_as_with(&key, &tmp, &lib).unwrap();
        std::fs::rename(&tmp, &lib).unwrap();
        verify_with(&key, &lib).expect("sealed under its final name");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 003 FR14: the key is made once, 32 bytes readable by its owner only, and kept; a key
    /// others can read is refused.
    #[test]
    fn the_key_is_made_owner_only_and_a_shared_one_is_refused() {
        let d = dir("key");
        let path = d.join("conf").join("seal.key");
        let k = key_at(&path).expect("made");
        assert_eq!(key_at(&path).unwrap(), k, "kept");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&path).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
            assert!(
                key_at(&path)
                    .unwrap_err()
                    .contains("readable or writable by others")
            );
        }
        let _ = std::fs::remove_dir_all(&d);
    }
}
