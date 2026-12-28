//! spec 035 FR54: what the files were that an object was made of.
//!
//! Mathlib's own cache (`lake exe cache get`) brings the very files that the channel's object was made of, and a pack is read in half their time. But only their bytes say that a user's files
//! are these, and a pack gives a few back shorter than they came (a big number that stands in a file several times: once). So `cdn build` writes down each file's digest as the file lies in the
//! publisher's workspace. That's an asset of its own, `<the object's digest>.files.zst`, which the index names ([`super::Entry::files`]) and nobody needs who has no such files.

use slean_base::hash::{Digest, hex, is_hex};
use slean_base::part::Part;
use std::fmt::Write;
use std::path::Path;

/// The files of a module that are written down: those that a pack holds, and where names are declared and used.
pub const KINDS: [Part; 6] = [
    Part::Olean,
    Part::Server,
    Part::Private,
    Part::IrSig,
    Part::Ir,
    Part::Ilean,
];

/// The first line: this form, and no other.
const FORM: &str = "slean files 1";

/// A file as it lay in the publisher's workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    /// Its package's key, and its place in that package's build directory: `mathlib/lib/lean/Mathlib/Order/Basic.olean`.
    pub at: String,
    /// In bytes.
    pub size: u64,
    pub digest: Digest,
}

impl File {
    /// The file `path`, whose place is `at`.
    pub fn read(at: String, path: &Path) -> Result<File, String> {
        let (size, digest) = super::digest_of(path)?;
        Ok(File { at, size, digest })
    }
}

/// The asset's bytes: zstd of a line for each of `files`, its digest, its size and its place, in the order of their places.
pub fn packed(mut files: Vec<File>) -> Result<Vec<u8>, String> {
    files.sort_by(|a, b| a.at.cmp(&b.at));
    let mut text = format!("{FORM}\n");
    for f in &files {
        // (a module's name may have one; no module that's published has)
        if f.at.contains('\n') {
            return Err(format!("{:?}: a line break in a file's name", f.at));
        }
        let _ = writeln!(text, "{} {} {}", hex(&f.digest), f.size, f.at);
    }
    zstd::bulk::compress(text.as_bytes(), 19).map_err(|e| format!("a list of files: {e}"))
}

/// The files that the asset's `bytes` name, in the order of their places, each once.
pub fn unpacked(bytes: &[u8]) -> Result<Vec<File>, String> {
    let wrong = |what: &str| format!("a list of files (spec 035 FR54): {what}");
    let text = zstd::decode_all(bytes).map_err(|e| wrong(&e.to_string()))?;
    let text = String::from_utf8(text).map_err(|e| wrong(&e.to_string()))?;
    let lines = text.strip_suffix('\n').ok_or(wrong("cut off"))?;
    let mut lines = lines.split('\n');
    if lines.next() != Some(FORM) {
        return Err(wrong("of a form that this slean doesn't know"));
    }
    let of_line = |line: &str| {
        let mut words = line.splitn(3, ' ');
        let digest = words.next().filter(|d| is_hex(d, 64))?;
        let size = words.next()?.parse().ok()?;
        let at = words.next()?.to_string();
        let digest = *blake3::Hash::from_hex(digest).ok()?.as_bytes();
        Some(File { at, size, digest })
    };
    let files = lines.map(|l| of_line(l).ok_or_else(|| wrong(&format!("{l:?}"))));
    let files = files.collect::<Result<Vec<File>, String>>()?;
    match files.is_sorted_by(|a, b| a.at < b.at) {
        true => Ok(files),
        false => Err(wrong("not in the order of their places, each once")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR54: a list is read as it was written, in the order of the places, and nothing else is one.
    #[test]
    fn a_list_of_files_is_read_as_it_was_written() {
        let file = |at: &str, size: u64| File {
            at: at.into(),
            size,
            digest: slean_base::hash::digest(at.as_bytes()),
        };
        let [a, b, c] = [
            file("mathlib/lib/lean/Mathlib/A.ilean", 7),
            file("mathlib/lib/lean/Mathlib/A.olean", u64::MAX),
            file("mathlib/lib/lean/Mathlib/a b.olean", 0),
        ];
        let bytes = packed(vec![c.clone(), a.clone(), b.clone()]).unwrap();
        assert_eq!(unpacked(&bytes), Ok(vec![a.clone(), b.clone(), c.clone()]));
        assert_eq!(unpacked(&packed(vec![]).unwrap()), Ok(vec![]));
        assert!(packed(vec![file("mathlib/lib/lean/A\nB.olean", 1)]).is_err());

        let text = String::from_utf8(zstd::decode_all(&bytes[..]).unwrap()).unwrap();
        let line = |f: &File| format!("{} {} {}\n", hex(&f.digest), f.size, f.at);
        assert_eq!(
            text,
            format!("{FORM}\n{}{}{}", line(&a), line(&b), line(&c))
        );
        let of = |text: &str| unpacked(&zstd::encode_all(text.as_bytes(), 1).unwrap());
        assert!(of(&text).is_ok());
        for wrong in [
            String::new(),
            text.replace(FORM, "slean files 2"),
            text.trim_end().to_string(),
            format!("{FORM}\n{}{}", line(&b), line(&a)),
            format!("{FORM}\n{}{}", line(&a), line(&a)),
            text.replace(&hex(&a.digest), &hex(&a.digest).to_uppercase()),
            text.replace(&hex(&a.digest), &hex(&a.digest)[1..]),
            text.replace(" 7 ", " seven "),
            format!("{FORM}\n{}\n", hex(&a.digest)),
            format!("{text}\n"),
        ] {
            assert!(of(&wrong).is_err(), "{wrong}");
        }
        assert!(unpacked(text.as_bytes()).is_err());
        assert!(unpacked(&bytes[..bytes.len() - 1]).is_err());
    }
}
