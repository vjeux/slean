//! spec 003 FR14: what this user's slean says of a file of its own, in `<file>.seal` beside it, under a per-user key kept
//! outside every cache (spec 007 FR2): what the file holds, which version of it that was found of, and what the files
//! that belong to it hold. A shared library that slean-ir caches (a plugin's shim, its SONAME stub) is loaded, and a
//! snapshot's region read with its closures (spec 043 FR25), only when it holds what its seal says. A file whose seal is
//! missing, or isn't this key's (another user's or machine's cache, a downloaded or edited file), is refused. (A library's
//! path is loaded right after its bytes check: only someone who can already write the user's files could swap it in
//! between.)

use crate::file::{Opened, Told, open};
use std::path::{Path, PathBuf};

/// A per-user secret: the key of every seal.
pub type Key = [u8; 32];

/// This user's key of seals (spec 007 FR2), made on first use.
pub fn key() -> Result<Key, String> {
    slean_base::secret_key(slean_base::SEAL_KEY)
}

/// Where the seal of `file` is.
pub fn seal_path(file: &Path) -> PathBuf {
    let mut s = file.as_os_str().to_owned();
    s.push(".seal");
    PathBuf::from(s)
}

/// What a seal says first: that its file's bytes have the digest `of`.
pub fn holds(of: &[u8; 32]) -> String {
    slean_base::hash::hex(of)
}

/// What a seal says of the version of a file that what it holds was found of begins so.
const VERSION: &str = "version ";

fn version(file: &Opened) -> String {
    format!("{VERSION}{}", file.id())
}

/// The version of `file`, where that will stand for the bytes that it has: the kernel tells every change ([`Told::All`]),
/// and they're on the disk. (What a linker writes through a mapping has its size and its times there first: once the
/// power failed in between, it holds zeros under the same identity.)
fn lasting(file: &Opened) -> Option<String> {
    let told = file.told() == Told::All && file.file().sync_data().is_ok();
    told.then(|| version(file))
}

/// Seals `file` under `key`: `said` is what's said of it, one thing a line, [`holds`] first. Whoever seals files that belong
/// together does it once all of them are there.
pub fn seal(key: &Key, file: &Path, said: &[String]) -> Result<(), String> {
    let seal = seal_path(file);
    if let Some(line) = said.iter().find(|l| l.contains(['\n', '\r'])) {
        return Err(format!("{}: no line of a seal: {line:?}", seal.display()));
    }
    let said = said.join("\n");
    let text = format!("{}\n{said}", blake3::keyed_hash(key, said.as_bytes()));
    slean_base::replace::replace_file(&seal, text.as_bytes())
        .map_err(|e| format!("{}: {e}", seal.display()))
}

/// What the seal of `file` says ([`seal`]): an error when it has none, or one that isn't this `key`'s.
pub fn said(key: &Key, file: &Path) -> Result<Vec<String>, String> {
    let seal = seal_path(file);
    let text = std::fs::read_to_string(&seal).map_err(|_| {
        format!(
            "{}: not sealed (no {}): not built by this user's slean",
            file.display(),
            seal.display()
        )
    })?;
    let (mac, said) = text.split_once('\n').unwrap_or((&text, ""));
    // (`blake3::Hash`'s equality is constant-time)
    let mac = blake3::Hash::from_hex(mac).ok();
    match mac.is_some_and(|mac| mac == blake3::keyed_hash(key, said.as_bytes())) {
        true => Ok(said.split('\n').map(str::to_owned).collect()),
        false => Err(refused(file)),
    }
}

fn refused(file: &Path) -> String {
    format!(
        "{}: its seal does not match (changed, or sealed by another user's slean); refusing it",
        file.display()
    )
}

/// `file`, open at `path`, was read whole: its bytes have the digest `of` ([`slean_base::hash::digest`]), and `also`
/// was found of it, one thing a line. All of that holds of its version from now on ([`known`]) where that tells of every
/// change (spec 011 FR32), and elsewhere of a file with these bytes.
pub fn note(key: &Key, path: &Path, file: &Opened, of: &[u8; 32], also: &[String]) {
    let said = [holds(of)].into_iter().chain(also.iter().cloned());
    let _ = seal(key, path, &said.chain(lasting(file)).collect::<Vec<_>>());
}

/// What the seal of `path` says, `also` with the rest; an error when it doesn't.
fn said_of(key: &Key, path: &Path, also: &[String]) -> Result<Vec<String>, String> {
    let said = said(key, path)?;
    match also.iter().all(|a| said.contains(a)) {
        true => Ok(said),
        false => Err(refused(path)),
    }
}

/// An error unless `file`, open at `path`, holds what its seal says, `said`: it's read whole.
fn compare(path: &Path, file: &Opened, said: &[String]) -> Result<(), String> {
    let of = file.digest();
    let of = of.map_err(|e| format!("{}: {e}", path.display()))?;
    match said.first() == Some(&holds(&of)) {
        true => Ok(()),
        false => Err(refused(path)),
    }
}

/// [`known`] of a file that is another version right after (it's about to be linked), so that no version is noted: it's
/// read whole.
pub fn read(key: &Key, path: &Path, file: &Opened, also: &[String]) -> Result<(), String> {
    compare(path, file, &said_of(key, path, also)?)
}

/// An error unless `file`, open at `path`, holds what this user's slean sealed it with, and `also` was found of that
/// ([`note`]). A version of which that's known isn't read again (340 MB take 0.3 s to hash); any other is read, and known
/// after that. (A hard link made or removed makes it another version, with the same bytes.)
pub fn known(key: &Key, path: &Path, file: &Opened, also: &[String]) -> Result<(), String> {
    let mut said = said_of(key, path, also)?;
    if said.contains(&version(file)) {
        return Ok(());
    }
    compare(path, file, &said)?;
    if let Some(version) = lasting(file) {
        said.retain(|line| !line.starts_with(VERSION));
        said.push(version);
        let _ = seal(key, path, &said);
    }
    Ok(())
}

/// Seals the library `built` under `key` as the library `lib` (the name it is about to be
/// renamed to, or its own); the first check after the rename adds the file's version.
pub fn seal_as_with(key: &Key, built: &Path, lib: &Path) -> Result<(), String> {
    let bytes = std::fs::read(built).map_err(|e| format!("{}: {e}", built.display()))?;
    seal(key, lib, &[holds(&slean_base::hash::digest(&bytes))])
}

/// Checks `lib` against its seal under `key` ([`known`]).
pub fn verify_with(key: &Key, lib: &Path) -> Result<(), String> {
    let file = open(lib).map_err(|e| format!("{}: {e}", lib.display()))?;
    known(key, lib, &file, &[])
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

    /// The seal of `file`: its key's word for the rest, and the rest.
    fn seal_text(file: &Path) -> (String, String) {
        let text = std::fs::read_to_string(seal_path(file)).unwrap();
        let (mac, said) = text.split_once('\n').unwrap();
        (mac.to_owned(), said.to_owned())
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
        let why = verify_with(&key, &lib).unwrap_err();
        assert!(why.contains("does not match"), "{why}");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 003 FR14: what was found of a file is known of these bytes alone, and only what was found.
    #[test]
    fn what_was_found_of_a_file_is_known_of_its_bytes() {
        let d = dir("found");
        let file = d.join("a.slean");
        std::fs::write(&file, b"a pack").unwrap();
        let key = [6u8; 32];
        let (is, other) = (["is 1f".to_owned()], ["is 2e".to_owned()]);
        let opened = || open(&file).unwrap();
        let of = slean_base::hash::digest(b"a pack");
        note(&key, &file, &opened(), &of, &is);
        known(&key, &file, &opened(), &is).unwrap();
        known(&key, &file, &opened(), &[]).unwrap();
        assert!(known(&key, &file, &opened(), &other).is_err());
        slean_test_env::store_over(&file, b"A pack");
        assert!(known(&key, &file, &opened(), &is).is_err());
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

    /// spec 003 FR14, spec 043 FR25: what a seal says is read back under its key alone, whole: not with a line changed, left
    /// out or added, nor under another key; a line that would be two isn't sealed.
    #[test]
    fn a_seal_says_all_or_nothing() {
        let d = dir("whole");
        let file = d.join("a.incr");
        let (key, other) = ([3u8; 32], [4u8; 32]);
        let lines = ["one", "two /a b", ""].map(str::to_owned);
        assert!(said(&key, &file).unwrap_err().contains("not sealed"));
        seal(&key, &file, &lines).unwrap();
        assert_eq!(said(&key, &file).unwrap(), lines);
        assert!(said(&other, &file).is_err());
        let text = std::fs::read_to_string(seal_path(&file)).unwrap();
        for changed in [
            text.replace("two", "2wo"),
            text.replace("one\n", ""),
            format!("{text}\nmore"),
            text.split_once('\n').unwrap().1.to_owned(),
        ] {
            std::fs::write(seal_path(&file), &changed).unwrap();
            assert!(said(&key, &file).is_err(), "{changed}");
        }
        assert!(seal(&key, &file, &["a\nb".to_owned()]).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 003 FR14: a full check records the file's version in its seal, where that tells of every change
    /// (spec 011 FR32), and a file unchanged since is accepted from it; a file rewritten with the same size and
    /// its modification time set back is another version (its status-change time) and is checked in full, so
    /// refused; a version's line written without the key makes the seal none.
    #[test]
    fn a_checked_file_s_identity_is_kept_and_only_an_unchanged_file_skips_the_check() {
        let d = dir("identity");
        let lib = d.join("libz.so");
        std::fs::write(&lib, b"\x7fELF original bytes").unwrap();
        let key = [5u8; 32];
        seal_as_with(&key, &lib, &lib).unwrap();
        // (past the clock's step: the version of a file just written tells nothing yet)
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let of = holds(&slean_base::hash::digest(b"\x7fELF original bytes"));
        assert_eq!(said(&key, &lib).unwrap(), [of.clone()]);
        verify_with(&key, &lib).expect("a full check");
        let file = open(&lib).unwrap();
        let all = file.told() == Told::All;
        let after = [of.clone()].into_iter().chain(all.then(|| version(&file)));
        assert_eq!(said(&key, &lib).unwrap(), after.collect::<Vec<_>>());
        verify_with(&key, &lib).expect("unchanged: accepted from its version");
        // a hard link moves the time of its last change, and no byte: read once more
        std::fs::hard_link(&lib, d.join("link")).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(20));
        let linked = open(&lib).unwrap();
        assert_ne!(linked.id(), file.id());
        known(&key, &lib, &linked, &[]).expect("the same bytes");
        let after = [of.clone()]
            .into_iter()
            .chain(all.then(|| version(&linked)));
        assert_eq!(said(&key, &lib).unwrap(), after.collect::<Vec<_>>());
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
        // the seal's version made the file's version now, without the key
        let (mac, _) = seal_text(&lib);
        let forged = format!("{mac}\n{of}\n{}", version(&open(&lib).unwrap()));
        std::fs::write(seal_path(&lib), forged).unwrap();
        assert!(
            verify_with(&key, &lib)
                .unwrap_err()
                .contains("does not match")
        );
        let _ = std::fs::remove_dir_all(&d);
    }
}
