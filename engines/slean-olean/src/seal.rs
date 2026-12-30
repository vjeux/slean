//! spec 003 FR14: what this user's slean says of a file of its own, at the file's end ([`at_end`]), under a per-user key kept
//! outside every cache (spec 007 FR2): what the file holds, and what the files that belong to it hold. So a region
//! with closures, such as a snapshot's (spec 043 FR25), is used only when it holds what its seal says; and one
//! rename puts both in place. A file whose seal is
//! missing, or isn't this key's (another user's or machine's cache, a downloaded or edited file), is refused. No seal
//! vouches for machine code: slean keeps none (spec 015 FR18).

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

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-seal-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 003 FR14, spec 043 FR25: what a seal says is read back under its key alone, whole: not with a line changed, left
    /// out or added, nor under another key; a line that would be two isn't sealed.
    #[test]
    fn a_seal_says_all_or_nothing() {
        let (key, other) = ([3u8; 32], [4u8; 32]);
        let lines = ["one", "two /a b", ""].map(str::to_owned);
        let seal = text(&key, &lines).unwrap();
        assert_eq!(said_by(&key, &seal).unwrap(), lines);
        assert!(said_by(&other, &seal).is_none());
        for changed in [
            seal.replace("two", "2wo"),
            seal.replace("one\n", ""),
            format!("{seal}\nmore"),
            seal.split_once('\n').unwrap().1.to_owned(),
        ] {
            assert!(said_by(&key, &changed).is_none(), "{changed}");
        }
        assert!(text(&key, &["a\nb".to_owned()]).is_err());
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
}
