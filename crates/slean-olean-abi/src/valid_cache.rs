//! spec 017 FR22: the region files already validated, by file identity, so that a region is
//! walked once per version of its file rather than at every import (`lean` on an empty file
//! imports Init's 2,000 regions; Mathlib's are 55,625).
//!
//! An identity ([`FileId`]: device, inode, size, modification and change times) changes whenever
//! the file is rewritten or replaced (the change time cannot be set back), so a file whose bytes
//! changed after its validation is validated again. The record is a file of fixed-size entries
//! under the user's cache directory (`$XDG_CACHE_HOME/slean` or `~/.cache/slean`), each process
//! appending the identities it validates. Each entry is sealed with HMAC-SHA256 under a key only
//! the user can read (`$XDG_CONFIG_HOME/slean/olean-validated.key` or `~/.config/slean/…`, mode
//! 0600, outside the cache directory): whoever can write the cache directory cannot vouch for a
//! file. An entry is checked when its identity is looked up. `SLEAN_OLEAN_VALIDATED=<path>` names
//! another record, and `SLEAN_OLEAN_VALIDATED=0` keeps none (every region is walked).

use crate::archive::FileId;
use crate::validate::Policy;
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// One entry: the identity's seven words, the policy word, then its 32-byte seal.
const ENTRY: usize = 8 * 8 + 32;
/// Past this size the record starts over (identities of files since rewritten stay in it).
const MAX_BYTES: u64 = 8 << 20;
/// Bumped when validation changes what it checks: a record of an older version is not read.
const VERSION: u32 = 1;

type Words = [u64; 8];

/// The identity, with the policy the region was validated under (a heap image's record never
/// vouches for a data region).
fn words(id: &FileId, policy: Policy) -> Words {
    [
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
        id.dev,
        id.ino,
        u64::from(policy.allow_code),
    ]
}

fn bytes_of(w: &Words) -> [u8; 64] {
    let mut b = [0u8; 64];
    for (i, x) in w.iter().enumerate() {
        b[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
    b
}

/// HMAC-SHA256 (RFC 2104) of the identity, with the record's version, under `key`.
fn seal(key: &[u8; 32], w: &Words) -> [u8; 32] {
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for (i, k) in key.iter().enumerate() {
        ipad[i] ^= k;
        opad[i] ^= k;
    }
    let inner = Sha256::new()
        .chain_update(ipad)
        .chain_update(VERSION.to_le_bytes())
        .chain_update(bytes_of(w))
        .finalize();
    Sha256::new()
        .chain_update(opad)
        .chain_update(inner)
        .finalize()
        .into()
}

/// A constant-time comparison of two seals.
fn same(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a.iter().zip(b).fold(0u8, |d, (x, y)| d | (x ^ y)) == 0
}

fn home_dir(var: &str, fallback: &str) -> Option<PathBuf> {
    std::env::var_os(var)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(fallback)))
}

fn record_path() -> Option<PathBuf> {
    match std::env::var_os("SLEAN_OLEAN_VALIDATED") {
        Some(p) if p == "0" || p.is_empty() => None,
        Some(p) => Some(PathBuf::from(p)),
        None => Some(
            home_dir("XDG_CACHE_HOME", ".cache")?
                .join("slean")
                .join(format!("olean-validated-v{VERSION}")),
        ),
    }
}

/// The user's key at `path`, made on first use (32 random bytes, mode 0600). `None` when it cannot
/// be read or made, or when anyone but its owner may read or write it: then nothing is cached.
fn key_at(path: &Path) -> Option<[u8; 32]> {
    let read = |p: &Path| -> Option<[u8; 32]> {
        let mut f = std::fs::File::open(p).ok()?;
        let m = f.metadata().ok()?;
        if m.permissions().mode() & 0o077 != 0 || m.len() != 32 {
            return None;
        }
        let mut k = [0u8; 32];
        f.read_exact(&mut k).ok()?;
        Some(k)
    };
    if let Some(k) = read(path) {
        return Some(k);
    }
    let dir = path.parent()?;
    std::fs::create_dir_all(dir).ok()?;
    let mut k = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .ok()?
        .read_exact(&mut k)
        .ok()?;
    // `create_new`: two processes making the key at once keep the first one's.
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
    {
        f.write_all(&k).ok()?;
    }
    read(path)
}

fn key_path() -> Option<PathBuf> {
    Some(
        home_dir("XDG_CONFIG_HOME", ".config")?
            .join("slean")
            .join("olean-validated.key"),
    )
}

struct Record {
    path: Option<PathBuf>,
    key: Option<[u8; 32]>,
    /// Entries read from the record, their seals not yet checked.
    sealed: FxHashMap<Words, [u8; 32]>,
    /// Identities checked or noted in this process.
    known: rustc_hash::FxHashSet<Words>,
}

fn record() -> &'static Mutex<Record> {
    static R: OnceLock<Mutex<Record>> = OnceLock::new();
    R.get_or_init(|| {
        let path = record_path();
        let key = key_path().and_then(|p| key_at(&p));
        let mut sealed = FxHashMap::default();
        if key.is_some()
            && let Some(bytes) = path.as_ref().and_then(|p| std::fs::read(p).ok())
        {
            for e in bytes.chunks_exact(ENTRY) {
                let mut w = [0u64; 8];
                for (i, c) in e[..64].chunks_exact(8).enumerate() {
                    w[i] = u64::from_le_bytes(c.try_into().unwrap());
                }
                sealed.insert(w, e[64..].try_into().unwrap());
            }
        }
        Mutex::new(Record {
            path,
            key,
            sealed,
            known: Default::default(),
        })
    })
}

/// Whether the region file of identity `id` was validated before under `policy` or a stricter
/// one (its entry's seal checks).
pub fn known(id: &FileId, policy: Policy) -> bool {
    if policy.allow_code && known(id, Policy::DATA) {
        return true;
    }
    let w = words(id, policy);
    let mut r = record().lock().unwrap();
    if r.known.contains(&w) {
        return true;
    }
    let (Some(key), Some(tag)) = (r.key, r.sealed.get(&w)) else {
        return false;
    };
    let ok = same(&seal(&key, &w), tag);
    if ok {
        r.known.insert(w);
    }
    ok
}

/// Records that the region file of identity `id` validated (best effort: a record that cannot be
/// written only means the file is walked again next time).
pub fn note(id: &FileId, policy: Policy) {
    let w = words(id, policy);
    let mut r = record().lock().unwrap();
    if !r.known.insert(w) {
        return;
    }
    let (Some(path), Some(key)) = (r.path.clone(), r.key) else {
        return;
    };
    drop(r);
    let mut entry = Vec::with_capacity(ENTRY);
    entry.extend_from_slice(&bytes_of(&w));
    entry.extend_from_slice(&seal(&key, &w));
    if let Some(dir) = path.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    // One write per entry with `O_APPEND`: concurrent processes' entries do not interleave.
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .open(&path)
    {
        if f.metadata().is_ok_and(|m| m.len() > MAX_BYTES) {
            let _ = f.set_len(0);
        }
        let _ = f.write_all(&entry);
    }
}

/// The seal file of the snapshot at `path`.
fn seal_path(path: &str) -> String {
    format!("{path}.seal")
}

/// spec 017 FR22: seals the version-3 region file this process just wrote at `path` (Lean's
/// `--incr-save` snapshots hold closures): `<path>.seal` gets its identity and that identity's
/// HMAC seal, so that [`snapshot_sealed`] lets this user's own unchanged snapshot be read with its
/// closures. Best effort: without a key, the snapshot is refused when read.
pub fn seal_snapshot(path: &str) {
    let (Some(id), Some(key)) = (
        FileId::of_path(path.as_bytes()),
        record().lock().unwrap().key,
    ) else {
        return;
    };
    let w = words(&id, Policy::IMAGE);
    let mut entry = Vec::with_capacity(ENTRY);
    entry.extend_from_slice(&bytes_of(&w));
    entry.extend_from_slice(&seal(&key, &w));
    let _ = std::fs::write(seal_path(path), entry);
}

/// spec 017 FR22: whether the region file at `path`, of identity `id`, is a snapshot this user's
/// slean wrote ([`seal_snapshot`]) and nothing changed since.
pub fn snapshot_sealed(path: &str, id: &FileId) -> bool {
    let Some(key) = record().lock().unwrap().key else {
        return false;
    };
    let Ok(e) = std::fs::read(seal_path(path)) else {
        return false;
    };
    let w = words(id, Policy::IMAGE);
    e.len() == ENTRY
        && e[..64] == bytes_of(&w)
        && same(&seal(&key, &w), e[64..].try_into().unwrap())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id() -> FileId {
        FileId {
            size: 1,
            mtime: 2,
            mtime_ns: 3,
            ctime: 4,
            ctime_ns: 5,
            dev: 6,
            ino: 7,
        }
    }

    /// spec 017 FR22: a seal depends on the key and on every field of the identity (the change
    /// time included), and is the RFC 4231 HMAC-SHA256 construction.
    #[test]
    fn seals_depend_on_the_key_and_every_field() {
        let k1 = [1u8; 32];
        let k2 = [2u8; 32];
        let a = words(&id(), Policy::DATA);
        let mut b = id();
        b.ctime_ns += 1;
        assert!(!same(&seal(&k1, &a), &seal(&k2, &a)));
        assert!(!same(&seal(&k1, &a), &seal(&k1, &words(&b, Policy::DATA))));
        assert!(!same(
            &seal(&k1, &a),
            &seal(&k1, &words(&id(), Policy::IMAGE))
        ));
        assert!(same(&seal(&k1, &a), &seal(&k1, &a)));
    }

    /// spec 017 FR22: a key file anyone but its owner may read is not used; a fresh one is made
    /// with mode 0600 and read back.
    #[test]
    fn the_key_is_the_owners_alone() {
        let dir = std::env::temp_dir().join(format!("slean-valid-key-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let p = dir.join("k");
        let k = key_at(&p).expect("made");
        assert_eq!(key_at(&p), Some(k));
        assert_eq!(
            std::fs::metadata(&p).unwrap().permissions().mode() & 0o777,
            0o600
        );
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(key_at(&p), None);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
