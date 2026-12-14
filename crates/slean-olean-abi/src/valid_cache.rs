//! spec 017 FR22: the region files already validated, by file identity, so that a region is
//! walked once per version of its file rather than at every import (`lean` on an empty file
//! imports Init's 2,000 regions; Mathlib's are 55,625).
//!
//! An identity ([`FileId`]: device, inode, size, modification and change times) changes whenever
//! the file is rewritten or replaced (the change time cannot be set back), so a file whose bytes
//! changed after its validation is validated again. The record is two files of fixed-size entries
//! under the user's cache directory (`$XDG_CACHE_HOME/slean` or `~/.cache/slean`): a log each
//! process appends the identities it validates to and, once the log passes [`LOG_MAX`], a sorted
//! index it is merged into (`<record>.idx`, at most [`INDEX_MAX`] identities: the oldest merges'
//! go first), which a process reads once and searches without building a table. Each entry is
//! sealed with HMAC-SHA256 under a key only the user can read
//! (`$XDG_CONFIG_HOME/slean/olean-validated.key` or `~/.config/slean/…`, mode 0600, outside the
//! cache directory): whoever can write the cache directory cannot vouch for a file. An entry is
//! checked when its identity is looked up. `SLEAN_OLEAN_VALIDATED=<path>` names another record,
//! and `SLEAN_OLEAN_VALIDATED=0` keeps none (every region is walked).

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
/// One entry of the index: an [`ENTRY`] and the merge (epoch) that added it.
const INDEX_ENTRY: usize = ENTRY + 8;
/// The index file's first bytes.
const INDEX_MAGIC: &[u8; 8] = b"SLVIDX01";
/// Past this size the log is merged into the index.
const LOG_MAX: u64 = 1 << 20;
/// The most identities the index keeps (about 54 MB): past it, those of the oldest merges go (the
/// identities of files rewritten since stay until then).
const INDEX_MAX: usize = 1 << 19;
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

/// HMAC-SHA256 (RFC 2104) under a key, its padded key blocks hashed once: a seal then costs three
/// SHA-256 blocks rather than five (start-up looks up every imported region's identity).
#[derive(Clone)]
struct Keyed {
    inner: Sha256,
    outer: Sha256,
}

impl Keyed {
    fn new(key: &[u8; 32]) -> Keyed {
        let mut ipad = [0x36u8; 64];
        let mut opad = [0x5cu8; 64];
        for (i, k) in key.iter().enumerate() {
            ipad[i] ^= k;
            opad[i] ^= k;
        }
        Keyed {
            inner: Sha256::new().chain_update(ipad),
            outer: Sha256::new().chain_update(opad),
        }
    }

    /// The seal of the identity, with the record's version.
    fn seal(&self, w: &Words) -> [u8; 32] {
        let inner = self
            .inner
            .clone()
            .chain_update(VERSION.to_le_bytes())
            .chain_update(bytes_of(w))
            .finalize();
        self.outer.clone().chain_update(inner).finalize().into()
    }
}

/// HMAC-SHA256 (RFC 2104) of the identity, with the record's version, under `key`.
fn seal(key: &[u8; 32], w: &Words) -> [u8; 32] {
    Keyed::new(key).seal(w)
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
    /// The key's HMAC states.
    keyed: Option<Keyed>,
    /// Entries read from the log, their seals not yet checked.
    sealed: FxHashMap<Words, [u8; 32]>,
    /// The index, mapped (its magic, then its sorted entries), its seals not yet checked.
    index: std::sync::Arc<Index>,
    /// Identities checked or noted in this process.
    known: rustc_hash::FxHashSet<Words>,
}

fn record() -> &'static Mutex<Record> {
    static R: OnceLock<Mutex<Record>> = OnceLock::new();
    R.get_or_init(|| {
        let path = record_path();
        let key = key_path().and_then(|p| key_at(&p));
        let mut sealed = FxHashMap::default();
        let mut index = Index::Empty;
        if key.is_some()
            && let Some(p) = path.as_ref()
        {
            index = read_index(&index_path(p));
        }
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
            keyed: key.as_ref().map(Keyed::new),
            key,
            sealed,
            index: std::sync::Arc::new(index),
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
    // Under the lock only what it guards: the process's checked identities, the log's entries,
    // the key's states and the index (mapped once, never replaced); the binary search and the seal
    // (three SHA-256 blocks) run outside it, as the import's threads read their regions at once.
    let (keyed, logged, index) = {
        let r = record().lock().unwrap();
        if r.known.contains(&w) {
            return true;
        }
        let Some(keyed) = r.keyed.clone() else {
            return false;
        };
        (keyed, r.sealed.get(&w).copied(), r.index.clone())
    };
    let Some(tag) = logged.or_else(|| index_find(&index, &w)) else {
        return false;
    };
    let ok = same(&keyed.seal(&w), &tag);
    if ok {
        record().lock().unwrap().known.insert(w);
    }
    ok
}

/// Records the file `path` the compactor just wrote as validated (its own output, spec 038 DEC-2's
/// region cache and spec 018's hydration): a region file, or a content-addressed archive, each of
/// whose regions is then recorded under the identity a reader looks it up by.
pub fn note_written(path: &Path) {
    use std::os::unix::ffi::OsStrExt;
    if path
        .file_name()
        .is_some_and(|n| n == crate::archive::FILE_NAME)
        && let Some(a) = path
            .parent()
            .and_then(|d| slean_olean::archive::shared(d.as_os_str().as_bytes()))
        && let Some(whole) = a.whole()
    {
        // Its regions together, under the archive's identity ([`slean_olean::archive::Entry::whole`]).
        note(&whole, Policy::DATA);
        return;
    }
    if let Some(id) = FileId::of_path(path.as_os_str().as_bytes()) {
        note(&id, Policy::DATA);
    }
}

/// Records that the region file of identity `id` validated (best effort: a record that cannot be
/// written only means the file is walked again next time).
pub fn note(id: &FileId, policy: Policy) {
    let w = words(id, policy);
    let mut r = record().lock().unwrap();
    if !r.known.insert(w) {
        return;
    }
    let (Some(path), Some(keyed)) = (r.path.clone(), r.keyed.clone()) else {
        return;
    };
    drop(r);
    let mut entry = Vec::with_capacity(ENTRY);
    entry.extend_from_slice(&bytes_of(&w));
    entry.extend_from_slice(&keyed.seal(&w));
    if let Some(dir) = path.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    // One write per entry with `O_APPEND`: concurrent processes' entries do not interleave. In this
    // process, appends and the start of a merge (which moves the log aside) take turns, so that no
    // entry lands in a log already moved; the rest of the merge runs after the turn, other threads
    // appending to a fresh log meanwhile.
    static APPEND: Mutex<()> = Mutex::new(());
    let pending = {
        let _turn = APPEND.lock().unwrap_or_else(|e| e.into_inner());
        let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .mode(0o600)
            .open(&path)
        else {
            return;
        };
        let _ = f.write_all(&entry);
        if !f.metadata().is_ok_and(|m| m.len() > LOG_MAX) {
            return;
        }
        drop(f);
        begin_merge(&path, &index_path(&path))
    };
    // The rest of the merge here, on the thread that noted: a merge on a thread of its own was
    // mostly cut short by the exit of the short processes that started it (a `lean` on a small
    // file lasts less than the merge), its moved log left for the next one.
    if let Ok(Some(p)) = pending {
        let _ = finish_merge(p, INDEX_MAX);
    }
}

/// The index file of the record at `log`.
fn index_path(log: &Path) -> PathBuf {
    with_suffix(log, ".idx")
}

fn with_suffix(p: &Path, suffix: &str) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(suffix);
    PathBuf::from(s)
}

/// The index at `path` as read (its magic, then its entries), or nothing for a missing or malformed
/// index.
/// The index file, mapped: every process reads it, and a lookup touches a few of its pages (it holds
/// up to INDEX_MAX entries, 54.5 MB, which reading whole cost each `lean` about 40 ms of CPU and its
/// RSS). It is replaced only by renaming a new one into place.
enum Index {
    Mapped(slean_olean::archive::ReadOnlyMap),
    Empty,
}

impl std::ops::Deref for Index {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Index::Mapped(m) => m,
            Index::Empty => &[],
        }
    }
}

fn read_index(path: &Path) -> Index {
    match slean_olean::archive::map_readonly(path) {
        Some(m)
            if m.starts_with(INDEX_MAGIC)
                && (m.len() - INDEX_MAGIC.len()).is_multiple_of(INDEX_ENTRY) =>
        {
            Index::Mapped(m)
        }
        _ => Index::Empty,
    }
}

fn words_at(e: &[u8]) -> Words {
    let mut w = [0u64; 8];
    for (i, c) in e[..64].as_chunks::<8>().0.iter().enumerate() {
        w[i] = u64::from_le_bytes(*c);
    }
    w
}

/// The seal the index `index` (as [`read_index`] gives it) holds for `w`: a binary search of its
/// entries, sorted by identity.
fn index_find(index: &[u8], w: &Words) -> Option<[u8; 32]> {
    let entries = index.get(INDEX_MAGIC.len()..)?;
    let (mut lo, mut hi) = (0, entries.len() / INDEX_ENTRY);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let e = &entries[mid * INDEX_ENTRY..(mid + 1) * INDEX_ENTRY];
        match words_at(e).cmp(w) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => return Some(e[64..96].try_into().unwrap()),
        }
    }
    None
}

/// A merge begun ([`begin_merge`]): the lock taken, the logs to fold into the index (this
/// process's, moved aside, and those interrupted merges left).
struct Pending {
    lock: PathBuf,
    index: PathBuf,
    logs: Vec<PathBuf>,
}

/// Merges the log at `log` into the index at `index` (spec 017 FR22): every identity of both, one
/// entry each (the newest), sorted; the log's entries under the next merge number; past `max`
/// identities, those of the oldest merges dropped. The log is moved aside first (so that other
/// processes append to a fresh one meanwhile), then the new index is written under a temporary name
/// and renamed into place, and the moved log removed. One process merges at a time: one that finds
/// `<index>.lock` taken (and less than a minute old) leaves the log as it is.
#[cfg(test)]
fn merge(log: &Path, index: &Path, max: usize) -> std::io::Result<()> {
    match begin_merge(log, index)? {
        Some(p) => finish_merge(p, max),
        None => Ok(()),
    }
}

/// The first part of [`merge`], quick: the lock taken (`None` when another merge holds it), the
/// log moved aside, and the logs interrupted merges left behind (their process exited during the
/// merge, `<log>.merging.<pid>`): with the lock held, no running merge uses them.
fn begin_merge(log: &Path, index: &Path) -> std::io::Result<Option<Pending>> {
    let lock = with_suffix(index, ".lock");
    let take = || {
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&lock)
            .and_then(|mut f| f.write_all(&lock_owner()))
    };
    if take().is_err() {
        let stale = std::fs::metadata(&lock)
            .and_then(|m| m.modified())
            .is_ok_and(|t| t.elapsed().is_ok_and(|d| d.as_secs() > 60));
        if !stale && !holder_exited(&lock) {
            return Ok(None);
        }
        let _ = std::fs::remove_file(&lock);
        take()?;
    }
    let moved = with_suffix(log, &format!(".merging.{}", std::process::id()));
    let found = (|| -> std::io::Result<Vec<PathBuf>> {
        // The log moved aside (none when every entry is an orphan's, below).
        let mut logs = Vec::new();
        match std::fs::rename(log, &moved) {
            Ok(()) => logs.push(moved.clone()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        if let (Some(dir), Some(name)) = (log.parent(), log.file_name()) {
            let mut prefix = name.to_os_string();
            prefix.push(".merging.");
            let prefix = prefix.as_encoded_bytes().to_vec();
            for e in std::fs::read_dir(dir)?.flatten() {
                let p = e.path();
                if p != moved && e.file_name().as_encoded_bytes().starts_with(&prefix) {
                    logs.push(p);
                }
            }
        }
        Ok(logs)
    })();
    match found {
        Ok(logs) => Ok(Some(Pending {
            lock,
            index: index.to_path_buf(),
            logs,
        })),
        Err(e) => {
            let _ = std::fs::remove_file(&lock);
            Err(e)
        }
    }
}

/// What a merge writes in its lock: this boot's id and its process id, so that a merge on the same
/// machine tells a lock left by a process that has exited (which takes a minute to go stale).
fn lock_owner() -> Vec<u8> {
    format!("{} {}\n", boot_id(), std::process::id()).into_bytes()
}

/// The machine's boot id (empty where there is none).
fn boot_id() -> String {
    std::fs::read_to_string("/proc/sys/kernel/random/boot_id")
        .map(|s| s.trim().to_string())
        .unwrap_or_default()
}

/// Whether the lock at `lock` was taken by a process of this boot of this machine that has exited
/// (a lock from elsewhere, or without an owner, goes stale with age alone).
fn holder_exited(lock: &Path) -> bool {
    let Ok(s) = std::fs::read_to_string(lock) else {
        return false;
    };
    let mut parts = s.split_whitespace();
    let (Some(boot), Some(pid)) = (parts.next(), parts.next()) else {
        return false;
    };
    boot == boot_id()
        && pid
            .parse::<u32>()
            .is_ok_and(|p| !Path::new(&format!("/proc/{p}")).exists())
}

/// The rest of [`merge`]: the logs folded into the index, written under a temporary name and
/// renamed into place, then the logs and the lock removed (the lock even on failure). A process
/// that exits first leaves its moved log for the next merge, and the lock to go stale.
fn finish_merge(p: Pending, max: usize) -> std::io::Result<()> {
    let Pending { lock, index, logs } = p;
    let index = index.as_path();
    let merged = (|| -> std::io::Result<()> {
        let old = read_index(index);
        let mut log_data = Vec::with_capacity(logs.len());
        for l in &logs {
            log_data.push(std::fs::read(l)?);
        }
        let mut all: Vec<(Words, [u8; 32], u64)> = Vec::new();
        let mut newest = 0u64;
        if let Some(entries) = old.get(INDEX_MAGIC.len()..) {
            for e in entries.chunks_exact(INDEX_ENTRY) {
                let epoch = u64::from_le_bytes(e[96..104].try_into().unwrap());
                newest = newest.max(epoch);
                all.push((words_at(e), e[64..96].try_into().unwrap(), epoch));
            }
        }
        // Each log on its own: one cut short by its process ends in part of an entry.
        for bytes in &log_data {
            for e in bytes.chunks_exact(ENTRY) {
                all.push((words_at(e), e[64..96].try_into().unwrap(), newest + 1));
            }
        }
        // One entry per identity, the newest.
        all.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)));
        all.dedup_by(|later, kept| later.0 == kept.0);
        if all.len() > max {
            all.sort_by(|a, b| b.2.cmp(&a.2));
            all.truncate(max);
            all.sort_by(|a, b| a.0.cmp(&b.0));
        }
        let mut out = Vec::with_capacity(INDEX_MAGIC.len() + all.len() * INDEX_ENTRY);
        out.extend_from_slice(INDEX_MAGIC);
        for (w, s, epoch) in &all {
            out.extend_from_slice(&bytes_of(w));
            out.extend_from_slice(s);
            out.extend_from_slice(&epoch.to_le_bytes());
        }
        let tmp = with_suffix(index, &format!(".tmp.{}", std::process::id()));
        std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .mode(0o600)
            .open(&tmp)?
            .write_all(&out)?;
        std::fs::rename(&tmp, index)?;
        for l in &logs {
            std::fs::remove_file(l)?;
        }
        Ok(())
    })();
    let _ = std::fs::remove_file(&lock);
    merged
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

    /// spec 017 FR22: a seal from the key's precomputed HMAC states is the HMAC-SHA256 of the
    /// identity (RFC 2104: SHA-256 of the outer padded key and the SHA-256 of the inner padded key
    /// and the message), so records sealed before stay valid; the states are reused across seals.
    #[test]
    fn keyed_seals_are_hmac_sha256() {
        let key: [u8; 32] = std::array::from_fn(|i| (i * 7 + 3) as u8);
        let keyed = Keyed::new(&key);
        for w in [words(&id(), Policy::DATA), words(&id(), Policy::IMAGE)] {
            let mut ipad = [0x36u8; 64];
            let mut opad = [0x5cu8; 64];
            for (i, k) in key.iter().enumerate() {
                ipad[i] ^= k;
                opad[i] ^= k;
            }
            let mut msg = ipad.to_vec();
            msg.extend_from_slice(&VERSION.to_le_bytes());
            msg.extend_from_slice(&bytes_of(&w));
            let mut outer = opad.to_vec();
            outer.extend_from_slice(&Sha256::digest(&msg));
            let expected: [u8; 32] = Sha256::digest(&outer).into();
            assert_eq!(keyed.seal(&w), expected);
            assert_eq!(keyed.seal(&w), expected, "the states are not consumed");
            assert_eq!(seal(&key, &w), expected);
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

    /// spec 017 FR22: the log merges into a sorted index (one entry per identity, the newest; the log
    /// spec 017 FR22: a merge also takes the logs other merges moved aside and never finished
    /// spec 017 FR22: a merge takes over a lock whose process, on this boot of this machine, has
    /// exited, without waiting for it to go stale; it leaves a running process's lock, and a lock
    /// from another boot, as they are until they are a minute old.
    #[test]
    fn a_lock_whose_process_exited_is_taken_over() {
        let dir = std::env::temp_dir().join(format!("slean-valid-lock-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (log, idx) = (dir.join("rec"), dir.join("rec.idx"));
        let lock = dir.join("rec.idx.lock");
        let entry = |i: u64| {
            let mut x = id();
            x.ino = 2000 + i;
            let w = words(&x, Policy::DATA);
            let mut b = bytes_of(&w).to_vec();
            b.extend_from_slice(&seal(&[3u8; 32], &w));
            (w, b)
        };
        let (w0, b0) = entry(0);
        std::fs::write(&log, &b0).unwrap();
        // A running process's lock (this one's): left, the log too.
        std::fs::write(&lock, format!("{} {}\n", boot_id(), std::process::id())).unwrap();
        merge(&log, &idx, 1000).unwrap();
        assert!(log.exists() && lock.exists() && !idx.exists());
        // Another boot's lock with an exited process's id: left.
        std::fs::write(&lock, "another-boot 4000000000\n").unwrap();
        merge(&log, &idx, 1000).unwrap();
        assert!(log.exists() && !idx.exists());
        if boot_id().is_empty() {
            return;
        }
        // This boot's lock whose process has exited (no process has that id): taken over.
        std::fs::write(&lock, format!("{} 4000000000\n", boot_id())).unwrap();
        merge(&log, &idx, 1000).unwrap();
        assert!(!log.exists() && !lock.exists());
        assert!(index_find(&read_index(&idx), &w0).is_some());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// (their process exited during the merge, leaving `<log>.merging.<pid>`), one cut short in
    /// the middle of an entry included, and removes them; with no log of its own it merges theirs.
    #[test]
    fn interrupted_merges_logs_are_merged_by_the_next() {
        let dir = std::env::temp_dir().join(format!("slean-valid-orphan-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (log, idx) = (dir.join("rec"), dir.join("rec.idx"));
        let key = [5u8; 32];
        let ident = |i: u64| {
            let mut x = id();
            x.ino = 1000 + i;
            words(&x, Policy::DATA)
        };
        let write = |path: &Path, ws: &[Words], cut: usize| {
            let mut b = Vec::new();
            for w in ws {
                b.extend_from_slice(&bytes_of(w));
                b.extend_from_slice(&seal(&key, w));
            }
            b.truncate(b.len() - cut);
            std::fs::write(path, b).unwrap();
        };
        let mine: Vec<Words> = (0..10).map(ident).collect();
        let orphan: Vec<Words> = (10..20).map(ident).collect();
        let cut_short: Vec<Words> = (20..25).map(ident).collect();
        write(&log, &mine, 0);
        write(&dir.join("rec.merging.4000001"), &orphan, 0);
        // The last entry half written.
        write(&dir.join("rec.merging.4000002"), &cut_short, ENTRY / 2);
        merge(&log, &idx, 1000).unwrap();
        let index = read_index(&idx);
        assert_eq!((index.len() - INDEX_MAGIC.len()) / INDEX_ENTRY, 24);
        for w in mine.iter().chain(&orphan).chain(&cut_short[..4]) {
            assert!(same(&index_find(&index, w).unwrap(), &seal(&key, w)));
        }
        assert!(index_find(&index, &cut_short[4]).is_none());
        let left: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(left, vec![std::ffi::OsString::from("rec.idx")]);
        // An orphan alone, with no log of this process.
        let late: Vec<Words> = (30..33).map(ident).collect();
        write(&dir.join("rec.merging.4000003"), &late, 0);
        merge(&log, &idx, 1000).unwrap();
        let index = read_index(&idx);
        assert!(late.iter().all(|w| index_find(&index, w).is_some()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// emptied) whose entries a binary search finds with their seals; past the cap, the identities
    /// of the oldest merges go; a merge that finds the lock taken leaves the log as it is.
    #[test]
    fn the_log_merges_into_a_sorted_index() {
        let dir = std::env::temp_dir().join(format!("slean-valid-merge-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (log, idx) = (dir.join("rec"), dir.join("rec.idx"));
        let key = [9u8; 32];
        let ident = |i: u64| {
            let mut x = id();
            x.ino = i;
            x.size = i * 7 % 13;
            words(&x, Policy::DATA)
        };
        let append = |ws: &[Words]| {
            let mut f = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&log)
                .unwrap();
            for w in ws {
                f.write_all(&bytes_of(w)).unwrap();
                f.write_all(&seal(&key, w)).unwrap();
            }
        };
        let count = |index: &[u8]| (index.len() - INDEX_MAGIC.len()) / INDEX_ENTRY;
        let first: Vec<Words> = (0..50).rev().map(ident).collect();
        append(&first);
        merge(&log, &idx, 1000).unwrap();
        // The log moved aside and removed: appends start a fresh one.
        assert!(!log.exists());
        let index = read_index(&idx);
        assert_eq!(count(&index), 50);
        for w in &first {
            assert!(same(&index_find(&index, w).unwrap(), &seal(&key, w)));
        }
        assert!(index_find(&index, &ident(1000)).is_none());
        // Seen again, an identity counts once, under the newer merge; past the cap of 60, 20 of the
        // first merge's other 40 go.
        let second: Vec<Words> = (40..80).map(ident).collect();
        append(&second);
        merge(&log, &idx, 60).unwrap();
        let index = read_index(&idx);
        assert_eq!(count(&index), 60);
        assert!(second.iter().all(|w| index_find(&index, w).is_some()));
        assert_eq!(
            (0..40)
                .filter(|&i| index_find(&index, &ident(i)).is_some())
                .count(),
            20
        );
        let ws: Vec<Words> = index[INDEX_MAGIC.len()..]
            .chunks_exact(INDEX_ENTRY)
            .map(words_at)
            .collect();
        assert!(ws.windows(2).all(|p| p[0] < p[1]));
        // The lock taken: the log stays.
        std::fs::write(with_suffix(&idx, ".lock"), b"").unwrap();
        append(&[ident(500)]);
        merge(&log, &idx, 60).unwrap();
        assert_eq!(std::fs::metadata(&log).unwrap().len(), ENTRY as u64);
        std::fs::remove_dir_all(&dir).unwrap();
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
