//! spec 003 FR14: what this user's slean says of a file of its own, in `<file>.seal` beside it, under a per-user key kept
//! outside every cache (spec 007 FR2): what the file holds, which version of it that was found of, and what the files
//! that belong to it hold. A pack that slean unpacked is used only when it holds what its seal says, and so is a region
//! with closures, such as a snapshot's (spec 043 FR25): that one has its seal at its own end ([`at_end`]), so that one
//! rename puts both in place. A file whose seal is
//! missing, or isn't this key's (another user's or machine's cache, a downloaded or edited file), is refused. No seal
//! vouches for machine code: slean keeps none (spec 015 FR18).

use crate::file::{Opened, Told};
pub use slean_base::seal_path;
use std::path::Path;

/// A per-user secret: the key of every seal.
pub type Key = [u8; 32];

/// This user's key of seals (spec 007 FR2), made on first use.
pub fn key() -> Result<Key, String> {
    slean_base::secret_key(slean_base::SEAL_KEY)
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
    let told = file.told() == Told::All && file.is_on_disk();
    told.then(|| version(file))
}

/// Seals `file` under `key`: `said` is what's said of it, one thing a line, [`holds`] first. Whoever seals files that belong
/// together does it once all of them are there.
pub fn seal(key: &Key, file: &Path, said: &[String]) -> Result<(), String> {
    let seal = seal_path(file);
    let text = text(key, said).map_err(|e| format!("{}: {e}", seal.display()))?;
    slean_base::replace::replace_file(&seal, text.as_bytes())
        .map_err(|e| format!("{}: {e}", seal.display()))
}

/// The seal under `key` that says `said`: the key's word for it, then the lines.
fn text(key: &Key, said: &[String]) -> Result<String, String> {
    if let Some(line) = said.iter().find(|l| l.contains(['\n', '\r'])) {
        return Err(format!("no line of a seal: {line:?}"));
    }
    let said = said.join("\n");
    let word = blake3::keyed_hash(key, said.as_bytes());
    Ok(format!("{word}\n{said}"))
}

/// What the seal `text` says, if it's this `key`'s.
fn said_by(key: &Key, text: &str) -> Option<Vec<String>> {
    let (mac, said) = text.split_once('\n').unwrap_or((text, ""));
    // (`blake3::Hash`'s equality is constant-time)
    let mac = blake3::Hash::from_hex(mac).ok()?;
    let is = mac == blake3::keyed_hash(key, said.as_bytes());
    is.then(|| said.split('\n').map(str::to_owned).collect())
}

/// What a file ends with that has its seal at its end, behind the seal's length in 8 bytes. (Its last character is the
/// number of what such seals say: a file that another version of slean sealed otherwise has none that this one knows.)
const AT_END: &[u8; 8] = b"slean-s1";

/// What goes behind the bytes of a file that is to have its seal at its own end: the seal, under `key`, that says `also`
/// behind what those bytes hold (`of`, their digest).
pub fn at_end(key: &Key, of: &[u8; 32], also: &[String]) -> Result<Vec<u8>, String> {
    let said: Vec<String> = [holds(of)]
        .into_iter()
        .chain(also.iter().cloned())
        .collect();
    let mut end = text(key, &said)?.into_bytes();
    let len = end.len() as u64;
    end.extend_from_slice(&len.to_le_bytes());
    end.extend_from_slice(AT_END);
    Ok(end)
}

/// Where the seal at the end of a file of `size` bytes is, which ends with `last`: `None` when it has none.
fn place_at_end(size: usize, last: &[u8; 16]) -> Option<std::ops::Range<usize>> {
    let (len, mark) = last.split_first_chunk()?;
    let len = usize::try_from(u64::from_le_bytes(*len)).ok()?;
    let end = size.checked_sub(last.len())?;
    let is = mark == AT_END;
    is.then(|| end.checked_sub(len)).flatten().map(|at| at..end)
}

/// The bytes of a file before the seal at its end, and that seal, unread.
pub fn split_end(bytes: &[u8]) -> Option<(&[u8], &str)> {
    let place = place_at_end(bytes.len(), bytes.last_chunk()?)?;
    let seal = std::str::from_utf8(&bytes[place.clone()]).ok()?;
    Some((&bytes[..place.start], seal))
}

/// The seal at the end of the open file `file` of `size` bytes, unread ([`said_at_end`]).
pub fn end_of(file: &std::fs::File, size: usize) -> std::io::Result<Option<String>> {
    let mut last = [0; 16];
    let Some(at) = size.checked_sub(last.len()) else {
        return Ok(None);
    };
    crate::file::read_whole_at(file, &mut last, at as u64)?;
    let Some(place) = place_at_end(size, &last) else {
        return Ok(None);
    };
    let mut seal = vec![0; place.len()];
    crate::file::read_whole_at(file, &mut seal, place.start as u64)?;
    Ok(String::from_utf8(seal).ok())
}

/// What the seal `seal` at a file's end ([`split_end`]) says, if it's this `key`'s: first, what the bytes before it hold.
pub fn said_at_end(key: &Key, seal: &str) -> Result<Vec<String>, &'static str> {
    said_by(key, seal).ok_or("its seal does not match (changed, or saved by another user's slean)")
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
    said_by(key, &text).ok_or_else(|| refused(file))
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file::open;
    use std::path::PathBuf;

    fn dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-seal-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// Seals `file`, which holds what it holds now.
    fn sealed(key: &Key, file: &Path) {
        let of = slean_base::hash::digest(&std::fs::read(file).unwrap());
        seal(key, file, &[holds(&of)]).unwrap();
    }

    /// [`known`] of the file at `path`, whatever was found of it.
    fn checked(key: &Key, path: &Path) -> Result<(), String> {
        known(key, path, &open(path).unwrap(), &[])
    }

    /// The seal of `file`: its key's word for the rest, and the rest.
    fn seal_text(file: &Path) -> (String, String) {
        let text = std::fs::read_to_string(seal_path(file)).unwrap();
        let (mac, said) = text.split_once('\n').unwrap();
        (mac.to_owned(), said.to_owned())
    }

    /// spec 003 FR14: a file is believed only by its seal under this user's key. One that was changed after sealing, one
    /// sealed under another key, and one with no seal are refused, each with its reason.
    #[test]
    fn only_a_file_sealed_under_this_key_is_known() {
        let d = dir("verify");
        let file = d.join("x.slean");
        std::fs::write(&file, b"a pack's bytes").unwrap();
        let (key, other) = ([7u8; 32], [8u8; 32]);
        let refused = |key: &Key, why: &str| {
            let e = checked(key, &file).unwrap_err();
            assert!(e.contains(why), "{e}");
        };
        refused(&key, "not sealed");
        sealed(&key, &file);
        checked(&key, &file).expect("sealed under this key");
        refused(&other, "does not match");
        std::fs::write(&file, b"a pack's bytes, edited").unwrap();
        refused(&key, "does not match");
        std::fs::write(seal_path(&file), b"not a hash").unwrap();
        refused(&key, "does not match");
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

    /// spec 043 FR25: a seal at a file's own end is found again, whole, behind the same bytes, from the open file too; it's
    /// none under another key, with a byte of it changed, or cut short.
    #[test]
    fn a_seal_at_the_end_is_found_again() {
        let d = dir("end");
        let file = d.join("a.incr");
        let (key, other) = ([3u8; 32], [4u8; 32]);
        let region = b"a region's bytes";
        let of = slean_base::hash::digest(region);
        let also = ["one", "two /a b"].map(str::to_owned);
        let end = at_end(&key, &of, &also).unwrap();
        let whole = [&region[..], &end].concat();
        let (before, seal) = split_end(&whole).unwrap();
        assert_eq!(before, region);
        let said = said_at_end(&key, seal).unwrap();
        assert_eq!((&said[0], &said[1..]), (&holds(&of), &also[..]));
        assert!(said_at_end(&other, seal).is_err());
        std::fs::write(&file, &whole).unwrap();
        let opened = std::fs::File::open(&file).unwrap();
        assert_eq!(end_of(&opened, whole.len()).unwrap().unwrap(), seal);
        for at in region.len()..whole.len() {
            let mut changed = whole.clone();
            changed[at] ^= 1;
            let found = split_end(&changed).filter(|(before, _)| *before == region);
            let is = found.is_some_and(|(_, seal)| said_at_end(&key, seal).is_ok());
            assert!(!is, "byte {at}");
        }
        for n in 0..whole.len() {
            assert!(split_end(&whole[..n]).is_none(), "{n} bytes");
        }
        assert!(at_end(&key, &of, &["a\nb".to_owned()]).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 003 FR14: a full check records the file's version in its seal, where that tells of every change
    /// (spec 011 FR32), and a file unchanged since is accepted from it; a file rewritten with the same size and
    /// its modification time set back is another version (its status-change time) and is checked in full, so
    /// refused; a version's line written without the key makes the seal none.
    #[test]
    fn a_checked_file_s_identity_is_kept_and_only_an_unchanged_file_skips_the_check() {
        let d = dir("identity");
        let lib = d.join("z.slean");
        std::fs::write(&lib, b"the original bytes").unwrap();
        let key = [5u8; 32];
        sealed(&key, &lib);
        // (past the clock's step: the version of a file just written tells nothing yet)
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let of = holds(&slean_base::hash::digest(b"the original bytes"));
        assert_eq!(said(&key, &lib).unwrap(), [of.clone()]);
        checked(&key, &lib).expect("a full check");
        let file = open(&lib).unwrap();
        let all = file.told() == Told::All;
        let after = [of.clone()].into_iter().chain(all.then(|| version(&file)));
        assert_eq!(said(&key, &lib).unwrap(), after.collect::<Vec<_>>());
        checked(&key, &lib).expect("unchanged: accepted from its version");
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
        std::fs::write(&lib, b"the edited!! bytes").unwrap();
        std::fs::File::options()
            .write(true)
            .open(&lib)
            .unwrap()
            .set_modified(modified)
            .unwrap();
        assert!(checked(&key, &lib).unwrap_err().contains("does not match"));
        // the seal's version made the file's version now, without the key
        let (mac, _) = seal_text(&lib);
        let forged = format!("{mac}\n{of}\n{}", version(&open(&lib).unwrap()));
        std::fs::write(seal_path(&lib), forged).unwrap();
        assert!(checked(&key, &lib).unwrap_err().contains("does not match"));
        let _ = std::fs::remove_dir_all(&d);
    }
}
