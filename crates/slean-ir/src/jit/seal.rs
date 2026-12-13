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

/// The identity of the file at `path` that a change of its contents always alters: device,
/// inode, size, and modification and status-change times (ns). Its owner can set the
/// modification time back, but not the status-change time, so a file written since never shows
/// an identity recorded before. `None` where there is no such metadata (not Unix).
fn identity(path: &Path) -> Option<String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let m = std::fs::metadata(path).ok()?;
        Some(format!(
            "{} {} {} {}.{:09} {}.{:09}",
            m.dev(),
            m.ino(),
            m.size(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec()
        ))
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        None
    }
}

/// The seal of the identity `id` of a file whose contents' seal is `content`.
fn identity_mac(key: &Key, content: &blake3::Hash, id: &str) -> blake3::Hash {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(b"slean seal identity\0");
    h.update(content.as_bytes());
    h.update(id.as_bytes());
    h.finalize()
}

/// Writes `<lib>.seal` (complete, then renamed into place): the contents' seal, then, when
/// known, the file's identity sealed with it (see [`verify_with`]).
fn write_seal(
    key: &Key,
    lib: &Path,
    content: &blake3::Hash,
    id: Option<&str>,
) -> Result<(), String> {
    let seal = seal_path(lib);
    let tmp = seal_path(&lib.with_extension(format!("{}.tmp", crate::jit::aot::unique_tag())));
    let mut text = format!("{}\n", content.to_hex());
    if let Some(id) = id {
        text.push_str(&format!(
            "{id} {}\n",
            identity_mac(key, content, id).to_hex()
        ));
    }
    std::fs::write(&tmp, text).map_err(|e| format!("{}: {e}", tmp.display()))?;
    std::fs::rename(&tmp, &seal).map_err(|e| format!("{}: {e}", seal.display()))
}

/// Seals the library `built` under `key` as the library `lib` (the name it is about to be
/// renamed to, or its own): writes `<lib>.seal` with the contents' seal; the first check after
/// the rename adds the file's identity.
pub fn seal_as_with(key: &Key, built: &Path, lib: &Path) -> Result<(), String> {
    let bytes = std::fs::read(built).map_err(|e| format!("{}: {e}", built.display()))?;
    write_seal(key, lib, &mac(key, &bytes), None)
}

/// [`seal_as_with`] under this user's key.
pub fn seal_as(built: &Path, lib: &Path) -> Result<(), String> {
    seal_as_with(&key()?, built, lib)
}

/// Checks `lib` against its seal under `key`. When the seal's identity line names the file's
/// current identity under a valid seal, the file is unchanged since a full check and is not
/// read again (a 340 MB ahead-of-time library of Mathlib took ~0.3 s to hash at every start);
/// otherwise its bytes are hashed, and on a match the identity they had while read is recorded.
pub fn verify_with(key: &Key, lib: &Path) -> Result<(), String> {
    let seal = seal_path(lib);
    let text = std::fs::read_to_string(&seal).map_err(|_| {
        format!(
            "{}: not sealed (no {}): not built by this user's slean",
            lib.display(),
            seal.display()
        )
    })?;
    let mut lines = text.lines();
    let want = lines
        .next()
        .and_then(|l| blake3::Hash::from_hex(l.trim()).ok())
        .ok_or_else(|| format!("{}: a malformed seal", seal.display()))?;
    let before = identity(lib);
    if let (Some(line), Some(now)) = (lines.next(), before.as_deref())
        && let Some((id, m)) = line.rsplit_once(' ')
        && id == now
        && blake3::Hash::from_hex(m).is_ok_and(|m| m == identity_mac(key, &want, id))
    {
        return Ok(());
    }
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
    // The identity, only if the file did not change while it was read.
    if let Some(id) = before
        && identity(lib).as_deref() == Some(id.as_str())
    {
        let _ = write_seal(key, lib, &want, Some(&id));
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

    /// spec 003 FR14: a full check records the file's identity in its seal, and a file unchanged
    /// since is accepted from it; a file rewritten with the same size and its modification time
    /// set back still changed identity (its status-change time) and is checked in full, so
    /// refused; an identity line that does not verify is ignored, not trusted.
    #[test]
    fn a_checked_file_s_identity_is_kept_and_only_an_unchanged_file_skips_the_check() {
        let d = dir("identity");
        let lib = d.join("libz.so");
        std::fs::write(&lib, b"\x7fELF original bytes").unwrap();
        let key = [5u8; 32];
        seal_as_with(&key, &lib, &lib).unwrap();
        assert_eq!(
            std::fs::read_to_string(seal_path(&lib))
                .unwrap()
                .lines()
                .count(),
            1
        );
        verify_with(&key, &lib).expect("a full check");
        let seal = std::fs::read_to_string(seal_path(&lib)).unwrap();
        assert_eq!(seal.lines().count(), 2, "the identity recorded: {seal}");
        verify_with(&key, &lib).expect("unchanged: accepted from its identity");
        // the same size, the modification time set back: the status-change time moved on
        let modified = std::fs::metadata(&lib).unwrap().modified().unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(&lib, b"\x7fELF edited!! bytes").unwrap();
        std::fs::File::options()
            .write(true)
            .open(&lib)
            .unwrap()
            .set_modified(modified)
            .unwrap();
        assert!(
            verify_with(&key, &lib)
                .unwrap_err()
                .contains("does not match")
        );
        // the seal's identity line rewritten to the file's current identity, without the key
        let first = seal.lines().next().unwrap();
        let forged = format!(
            "{first}\n{} {}\n",
            identity(&lib).unwrap(),
            blake3::hash(b"no key").to_hex()
        );
        std::fs::write(seal_path(&lib), forged).unwrap();
        assert!(
            verify_with(&key, &lib)
                .unwrap_err()
                .contains("does not match")
        );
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
