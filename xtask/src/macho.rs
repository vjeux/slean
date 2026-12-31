//! spec 035 FR42: whether a program for macOS is signed as Apple Silicon asks for it, told on any machine. An `ad hoc` signature
//! names nobody: it has the hash of each page of the file, and the system refuses to run a page that has another one.

use sha2::Digest as _;
use std::path::Path;

/// That the Mach-O file at `path` has a signature, and that each hash in it is its page's.
pub fn check_signature(path: &Path) -> Result<(), String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let pages = signed_pages(&bytes)
        .ok_or_else(|| format!("{}: not a signed Mach-O file", path.display()))?;
    match pages {
        (0, _) => Ok(()),
        (wrong, of) => Err(format!(
            "{}: {wrong} of {of} pages have another hash than its signature says: macOS wouldn't run it",
            path.display()
        )),
    }
}

/// How many pages of the file `bytes` have another hash than its signature says, and how many it has; `None` where it has no
/// signature, or one of another kind.
pub(crate) fn signed_pages(bytes: &[u8]) -> Option<(usize, usize)> {
    const MH_MAGIC_64: u32 = 0xfeed_facf;
    const LC_CODE_SIGNATURE: u32 = 0x1d;
    const EMBEDDED_SIGNATURE: u32 = 0xfade_0cc0;
    const CODE_DIRECTORY: u32 = 0xfade_0c02;
    const SHA256: u8 = 2;
    let little = |at: usize| Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?));
    let big =
        |at: usize| Some(u32::from_be_bytes(bytes.get(at..at + 4)?.try_into().ok()?) as usize);
    if little(0)? != MH_MAGIC_64 {
        return None;
    }
    // (behind the file's head its commands: a kind and a length each)
    let mut at = 32;
    let mut signature = None;
    for _ in 0..little(16)? {
        if little(at)? == LC_CODE_SIGNATURE {
            signature = Some(little(at + 8)? as usize);
        }
        at += little(at + 4)? as usize;
    }
    let signature = signature?;
    if big(signature)? != EMBEDDED_SIGNATURE as usize {
        return None;
    }
    // (a list of what's in it: a kind and a place each)
    let places = (0..big(signature + 8)?).map(|i| big(signature + 16 + 8 * i));
    let directory = places
        .flatten()
        .map(|place| signature + place)
        .find(|&at| big(at) == Some(CODE_DIRECTORY as usize))?;
    let [hashes, count, limit] = [16, 28, 32].map(|of| big(directory + of));
    let (hashes, count, limit) = (directory + hashes?, count?, limit?);
    let [size, kind, _, page] = *bytes.get(directory + 36..directory + 40)? else {
        return None;
    };
    let (size, page) = (usize::from(size), 1usize.checked_shl(page.into())?);
    // (all of the file up to the signature)
    if kind != SHA256 || limit != signature || count != limit.div_ceil(page) {
        return None;
    }
    let mut wrong = 0;
    for (i, page) in bytes.get(..limit)?.chunks(page).enumerate() {
        let said = bytes.get(hashes + i * size..hashes + (i + 1) * size)?;
        wrong += usize::from(sha2::Sha256::digest(page)[..] != *said);
    }
    Some((wrong, count))
}

#[cfg(test)]
mod tests {
    use super::signed_pages;
    use sha2::Digest as _;

    /// spec 035 FR42: a signature is right where each page has the hash that it says, and it's there and of the whole file.
    #[test]
    fn a_signature_is_checked_page_by_page() {
        const LIMIT: usize = 3 * 4096 + 100;
        let mut file = vec![7u8; LIMIT];
        file[..4].copy_from_slice(&0xfeed_facfu32.to_le_bytes());
        file[16..20].copy_from_slice(&2u32.to_le_bytes());
        // a command of another kind, then the one that says where the signature is
        for (at, word) in [
            (32, 0x1b),
            (36, 24),
            (56, 0x1d),
            (60, 16),
            (64, LIMIT as u32),
        ] {
            file[at..at + 4].copy_from_slice(&u32::to_le_bytes(word));
        }
        let hashes: Vec<u8> = file.chunks(4096).flat_map(sha2::Sha256::digest).collect();
        let mut signature = Vec::new();
        let words = [
            0xfade_0cc0,
            0,
            1,
            0,
            20,
            0xfade_0c02,
            0,
            0x20400,
            2,
            88,
            0,
            0,
            4,
            LIMIT as u32,
        ];
        signature.extend(words.iter().flat_map(|w: &u32| w.to_be_bytes()));
        signature.extend([32, 2, 0, 12]);
        signature.resize(20 + 88, 0);
        signature.extend(hashes);
        file.extend(signature);
        assert_eq!(signed_pages(&file), Some((0, 4)));
        file[4096] ^= 1;
        file[LIMIT - 1] ^= 1;
        assert_eq!(signed_pages(&file), Some((2, 4)));
        let mut unsigned = file.clone();
        unsigned[56] = 0x1b;
        assert_eq!(signed_pages(&unsigned), None);
        let mut longer = file.clone();
        longer.insert(LIMIT, 0);
        assert_eq!(signed_pages(&longer), None);
        assert_eq!(signed_pages(b"\x7fELF"), None);
    }
}
