//! spec 017 FR22: the region files already validated, by file identity, so that a region is
//! walked once per version of its file rather than at every import (`lean` on an empty file
//! imports Init's 2,000 regions; Mathlib's are 55,625).
//!
//! An identity ([`FileId`]: device, inode, size, modification and change times) changes whenever
//! the file is rewritten or replaced (the change time cannot be set back), so a file whose bytes
//! changed after its validation is validated again. An entry is found by the identity without its
//! change time and records the digest (BLAKE3) of the bytes it vouches for: a hard link made or
//! removed moves a file's change time without changing a byte (Lake's artifact cache links a
//! project's artifacts in), and such a file is checked by its digest, not walked ([`known_bytes`]);
//! a file rewritten in place with its size and modification time restored has other bytes, and
//! is walked. The record is two files of fixed-size entries
//! under the user's cache directory (`$XDG_CACHE_HOME/slean` or `~/.cache/slean`), in [`SHARDS`]
//! shards by identity (`<record>.NN`): a log each
//! process appends the identities it validates to and, once the log passes [`LOG_MAX`], a sorted
//! index it is merged into (`<record>.idx`, at most [`INDEX_MAX`] identities: the oldest merges'
//! go first), which a process reads once and searches without building a table. Each entry is
//! sealed with keyed BLAKE3 (a MAC) under a key only the user can read (slean-config's secret,
//! spec 007 FR2, outside the cache directory): whoever can write the cache directory cannot vouch
//! for a file. An entry is checked when its identity is looked up. An index also carries one MAC
//! over all its entries, which the merge writes once it has checked every entry it takes (so that
//! no forged log entry is ever sealed into it): a process that has checked one in seven of a
//! shard's index entries one by one checks that MAC instead, once, and takes the shard's index
//! entries without their own seals ([`index_pays`]). Tests keep
//! their own record through `XDG_CACHE_HOME`; without a cache directory none is kept (every
//! region is walked).

use crate::archive::FileId;
use rustc_hash::FxHashMap;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

fn private_mode(opts: &mut std::fs::OpenOptions) -> &mut std::fs::OpenOptions {
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    opts
}

/// What a region may hold besides data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    /// Closures, thunks, tasks, references and promises (code pointers, mutable state): only in a
    /// region this user's slean sealed when it wrote it ([`seal_snapshot`]: Lean's `--incr-save`
    /// snapshots), unchanged since.
    pub allow_code: bool,
}

impl Policy {
    /// Data only: every `.olean`, `.ir`, REPL pickle and exact-index region.
    pub const DATA: Policy = Policy { allow_code: false };
    /// A region this user's slean sealed ([`snapshot_sealed`]), vouched for by its seal.
    pub const SEALED: Policy = Policy { allow_code: true };
}

/// One entry: the identity's seven words and the policy word, the digest of the file's bytes
/// ([`NO_DIGEST`]: none taken), then its 32-byte seal.
const ENTRY: usize = 8 * 8 + 32 + 32;
/// One entry of the index: an [`ENTRY`] and the merge (epoch) that added it.
const INDEX_ENTRY: usize = ENTRY + 8;
/// The index file's first bytes. Version 3: one MAC over all the entries follows them
/// ([`Keyed::index_mac`]).
const INDEX_MAGIC: &[u8; 8] = b"SLVIDX03";
/// An index written before the whole MAC, its entries sealed one by one only: read (never vouched
/// for whole), and rewritten in version 3 by the next merge.
const INDEX_MAGIC_2: &[u8; 8] = b"SLVIDX02";
/// The bytes before a version 3 index's entries: the magic, then the MAC.
const INDEX_HEAD: usize = 8 + 32;
/// Past this size a shard's log is merged into its index (the shards' logs together at most what
/// one record's was: every process reads them all).
const LOG_MAX: u64 = 1 << 16;
/// The record is split by identity into this many shards, each a log and an index of its own of
/// at most [`INDEX_MAX`] identities: one record of [`INDEX_MAX`] (524,288) churned on a machine
/// whose agents' trees hold more region files than that (ten Mathlib checkouts, 55,000 each), its
/// oldest merges dropped and their files walked again at every import (2.2 GB and 5.3 G
/// instructions for an `import Mathlib` image hit, against 0.62 GB and 1.5 G with a record of
/// its own; slean-ir, Dec 15).
const SHARDS: usize = 16;
/// The most identities the index keeps: past it, those of the oldest merges go (the identities of
/// files rewritten since stay until then).
const INDEX_MAX: usize = 1 << 19;
/// Bumped when validation changes what it checks: a record of an older version is not read.
/// Version 2: entries are found by the identity without its change time, and carry the digest of
/// the file's bytes (see [`known_bytes`]). Version 3: entries are sealed with keyed BLAKE3
/// instead of HMAC-SHA256.
/// Version 4: the record is in [`SHARDS`] shards.
pub const VERSION: u32 = 4;
/// The version a snapshot's seal is made under (unchanged by the record's). Version 2: keyed
/// BLAKE3 instead of HMAC-SHA256.
const SNAPSHOT_VERSION: u32 = 2;
/// A snapshot's seal file: its identity's words, then their seal.
const SNAPSHOT_ENTRY: usize = 8 * 8 + 32;
/// The digest of an entry recorded without one (a region file the compactor wrote): a moved change
/// time is then walked again.
pub const NO_DIGEST: [u8; 32] = [0; 32];

type Words = [u64; 8];

/// The identity, with the policy the region was validated under (a sealed region's record never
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

/// The identity `w` without its change time, by which an entry is found: hard links move a
/// file's change time without changing a byte (Lake's artifact cache links a project's artifacts
/// in, toolchain mirrors link a toolchain's: perf-jit, +9.7 G instructions for an import of
/// Mathlib after a run in another project), so an entry whose change time differs is checked by
/// its digest ([`known_bytes`]) rather than taken or ignored.
fn stable(w: &Words) -> Words {
    let mut s = *w;
    s[3] = 0;
    s[4] = 0;
    s
}

/// The record's maps in this process (`SLEAN_LOG=import-census`), approximate bytes: the log entries
/// read and the identities checked or noted (each shard's index is mapped from its file).
pub fn footprint() -> usize {
    (0..SHARDS)
        .map(|i| {
            let r = record(i).lock().unwrap();
            r.sealed.capacity() * (std::mem::size_of::<(Words, Entry)>() + 1)
                + r.known.capacity() * (std::mem::size_of::<(Words, [u8; 32])>() + 1)
        })
        .sum()
}

/// The digest an entry records of a region file's bytes.
pub fn digest(bytes: &[u8]) -> [u8; 32] {
    *blake3::hash(bytes).as_bytes()
}

fn bytes_of(w: &Words) -> [u8; 64] {
    let mut b = [0u8; 64];
    for (i, x) in w.iter().enumerate() {
        b[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
    b
}

/// The seals' key: BLAKE3 in its keyed mode (a MAC by design) over the record's version, the
/// identity and the digest. A seal is two BLAKE3 compressions (its 100 bytes of message), where
/// HMAC-SHA256 with precomputed pad states took three SHA-256 blocks (start-up looks up every
/// imported region's identity).
#[derive(Clone)]
struct Keyed {
    key: [u8; 32],
}

impl Keyed {
    fn new(key: &[u8; 32]) -> Keyed {
        Keyed { key: *key }
    }

    /// The seal of an entry: the identity and the digest of the file's bytes, with the record's
    /// version.
    fn seal(&self, w: &Words, digest: &[u8; 32]) -> [u8; 32] {
        let mut m = [0u8; 4 + 64 + 32];
        m[..4].copy_from_slice(&VERSION.to_le_bytes());
        m[4..68].copy_from_slice(&bytes_of(w));
        m[68..].copy_from_slice(digest);
        *blake3::keyed_hash(&self.key, &m).as_bytes()
    }

    /// Whether the entry `e`'s seal is the one its identity and digest have under this key.
    fn checks(&self, e: &Entry) -> bool {
        same(&self.seal(&e.words, &e.digest), &e.seal)
    }

    /// The MAC of an index's entries (`entries`: every one, in order, with its merge number), with
    /// the index's magic and the record's version: BLAKE3 over the whole run of bytes, about one
    /// instruction a byte where each entry's own seal costs about 900 (blake3 1.8, x86-64).
    fn index_mac(&self, entries: &[u8]) -> [u8; 32] {
        let mut h = blake3::Hasher::new_keyed(&self.key);
        h.update(INDEX_MAGIC);
        h.update(&VERSION.to_le_bytes());
        h.update(entries);
        *h.finalize().as_bytes()
    }

    /// The seal of a snapshot's identity ([`seal_snapshot`]).
    fn seal_identity(&self, w: &Words) -> [u8; 32] {
        let mut m = [0u8; 4 + 64];
        m[..4].copy_from_slice(&SNAPSHOT_VERSION.to_le_bytes());
        m[4..].copy_from_slice(&bytes_of(w));
        *blake3::keyed_hash(&self.key, &m).as_bytes()
    }
}

/// The keyed BLAKE3 seal of an entry (the identity and the digest), with the record's version,
/// under `key`.
#[cfg(test)]
fn seal(key: &[u8; 32], w: &Words, digest: &[u8; 32]) -> [u8; 32] {
    Keyed::new(key).seal(w, digest)
}

/// An entry as the log or the index holds it: the identity it was validated at (its change time
/// included), the digest of the file's bytes then, and its seal.
#[derive(Clone, Copy)]
struct Entry {
    words: Words,
    digest: [u8; 32],
    seal: [u8; 32],
}

impl Entry {
    fn at(e: &[u8]) -> Entry {
        Entry {
            words: words_at(e),
            digest: e[64..96].try_into().unwrap(),
            seal: e[96..128].try_into().unwrap(),
        }
    }

    fn bytes(&self) -> [u8; ENTRY] {
        let mut b = [0u8; ENTRY];
        b[..64].copy_from_slice(&bytes_of(&self.words));
        b[64..96].copy_from_slice(&self.digest);
        b[96..].copy_from_slice(&self.seal);
        b
    }
}

/// A constant-time comparison of two seals.
fn same(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a.iter().zip(b).fold(0u8, |d, (x, y)| d | (x ^ y)) == 0
}

fn record_path() -> Option<PathBuf> {
    Some(slean_base::cache_root()?.join(format!("olean-validated-v{VERSION}")))
}

struct Record {
    path: Option<PathBuf>,
    /// The key, for the seals.
    keyed: Option<Keyed>,
    /// Entries read from the log, by identity without change time (the last of each), their seals
    /// not yet checked.
    sealed: FxHashMap<Words, Entry>,
    /// The index, mapped (its sorted entries), its seals not yet checked.
    index: std::sync::Arc<Index>,
    /// The index entries checked one by one in this process, and whether the index's own MAC was
    /// checked ([`index_pays`]).
    index_checks: usize,
    index_whole: Whole,
    /// Identities checked or noted in this process, with the digest their entry records
    /// ([`NO_DIGEST`]: none; spec 017 FR22: a file whose change time alone moved is checked by it).
    known: FxHashMap<Words, [u8; 32]>,
}

/// Whether a shard's index was vouched for by its own MAC in this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Whole {
    /// Not checked: its entries are checked one by one.
    Unchecked,
    /// Being checked by one of the process's threads (the others go on checking entries).
    Checking,
    /// Its MAC checks: its entries need no seal check of their own.
    Vouched,
    /// No MAC (a version 2 index), or one that does not check: its entries are checked one by one.
    Refused,
}

/// Whether checking a shard's whole index pays, `checks` of its `entries` entries having been
/// checked one by one: BLAKE3 over an entry's 136 bytes costs about a seventh of checking its seal
/// ([`Keyed::index_mac`]), so that once a process has checked one in seven, the whole index costs
/// no more than the seals it did (at most twice the cheaper of the two). An image-less `import
/// Lean` looks up 12,095 region files; an index of half a million identities per shard is never
/// checked whole by it.
fn index_pays(checks: usize, entries: usize) -> bool {
    checks.saturating_mul(7) >= entries
}

/// The shard of the record holding the identity `w`: by its identity without change time, so that
/// an entry found by it ([`lookup`]) is in the shard looked in.
fn shard_of(w: &Words) -> usize {
    let h = stable(w).iter().fold(0xcbf2_9ce4_8422_2325_u64, |h, &x| {
        (h ^ x).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (h >> 60) as usize % SHARDS
}

/// The log of shard `i` of the record at `base` (its index beside it, [`index_path`]).
fn shard_path(base: &Path, i: usize) -> PathBuf {
    with_suffix(base, &format!(".{i:02}"))
}

/// This user's key for the record's seals, derived once.
fn key() -> Option<[u8; 32]> {
    static K: OnceLock<Option<[u8; 32]>> = OnceLock::new();
    *K.get_or_init(|| slean_base::secret_key(slean_base::OLEAN_VALIDATED_KEY).ok())
}

/// Shard `i` of the record, its log and index read the first time.
fn record(i: usize) -> &'static Mutex<Record> {
    static R: [OnceLock<Mutex<Record>>; SHARDS] = [const { OnceLock::new() }; SHARDS];
    R[i].get_or_init(|| {
        let path = record_path().map(|b| shard_path(&b, i));
        let key = key();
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
            for e in bytes.as_chunks::<ENTRY>().0 {
                let e = Entry::at(e);
                sealed.insert(stable(&e.words), e);
            }
        }
        Mutex::new(Record {
            path,
            keyed: key.as_ref().map(Keyed::new),
            sealed,
            index: std::sync::Arc::new(index),
            index_checks: 0,
            index_whole: Whole::Unchecked,
            known: Default::default(),
        })
    })
}

/// Whether the region file of identity `id` was validated before under `policy` or a stricter
/// one (its entry's seal checks).
pub fn known(id: &FileId, policy: Policy) -> bool {
    lookup(id, policy, None) == Seen::Known
}

/// What the record says of a region file about to be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    /// Validated before: at this identity, or at it but for a change time whose move its bytes
    /// bridged (they have the digest recorded then; the new change time is recorded). Not walked.
    Known,
    /// Validated at this identity but for its change time, and not bridged (other bytes, or no
    /// digest recorded): walked, and recorded with the digest of its bytes, so that its next move
    /// (a file a cache links and unlinks) is checked by them.
    Moved,
    /// Not validated before: walked, and recorded with the digest of its bytes (spec 017 FR22).
    New,
}

/// [`known`], for a region file whose bytes are `bytes` (see [`Seen`]).
pub fn known_bytes(id: &FileId, policy: Policy, bytes: &[u8]) -> Seen {
    lookup(id, policy, Some(&|| digest(bytes)))
}

/// [`known_bytes`], for the region file at `path` mapped as `bytes`: a digest it needs is of the
/// file read through the page cache ([`digest_file`]), not of its mapping, whose every page it
/// would make resident in this process (the toolchain's files, hard-linked by every tree built from
/// it, had their change times moved at nearly every import on a shared machine: slean-ir, Dec 15).
pub fn known_file(id: &FileId, policy: Policy, path: &str, bytes: &[u8]) -> Seen {
    lookup(
        id,
        policy,
        Some(&|| digest_file(path, id).unwrap_or_else(|| digest(bytes))),
    )
}

/// The digest of the file at `path` read through the page cache, when the file there is the one of
/// identity `id` before and after the read (the same bytes as its mapping: an identity covers its
/// change time, which a write moves).
pub fn digest_file(path: &str, id: &FileId) -> Option<[u8; 32]> {
    use std::io::Read as _;
    let mut f = std::fs::File::open(path).ok()?;
    let same_file =
        |f: &std::fs::File| f.metadata().ok().map(|m| FileId::of_metadata(&m)) == Some(*id);
    if !same_file(&f) {
        return None;
    }
    let mut h = blake3::Hasher::new();
    let mut buf = vec![0u8; 1 << 18];
    loop {
        match f.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                h.update(&buf[..n]);
            }
            Err(_) => return None,
        }
    }
    same_file(&f).then(|| *h.finalize().as_bytes())
}

fn lookup(id: &FileId, policy: Policy, digest_of: Option<&dyn Fn() -> [u8; 32]>) -> Seen {
    if policy.allow_code && lookup(id, Policy::DATA, digest_of) == Seen::Known {
        return Seen::Known;
    }
    let w = words(id, policy);
    let shard = shard_of(&w);
    // Under the lock only what it guards: the process's checked identities, the log's entries,
    // the key's states and the index (mapped once, never replaced); the binary search and the seal
    // (three SHA-256 blocks) run outside it, as the import's threads read their regions at once.
    let (keyed, logged, index, whole) = {
        let r = record(shard).lock().unwrap();
        if r.known.contains_key(&w) {
            return Seen::Known;
        }
        let Some(keyed) = r.keyed.clone() else {
            return Seen::New;
        };
        let whole = r.index_whole == Whole::Vouched;
        (
            keyed,
            r.sealed.get(&stable(&w)).copied(),
            r.index.clone(),
            whole,
        )
    };
    let (e, indexed) = match logged {
        Some(e) => (e, false),
        None => match index_find(&index, &stable(&w)) {
            Some(e) => (e, true),
            None => return Seen::New,
        },
    };
    // An index entry the index's own MAC vouched for needs no check of its seal.
    let v = if indexed && whole {
        checked_verdict(&e, &w, digest_of)
    } else {
        verdict(&keyed, &e, &w, digest_of)
    };
    if indexed && !whole {
        check_index_once_it_pays(shard, &keyed, &index);
    }
    match v {
        Verdict::Known => {
            record(shard).lock().unwrap().known.insert(w, e.digest);
            Seen::Known
        }
        Verdict::Moved => {
            note(id, policy, &e.digest);
            Seen::Known
        }
        Verdict::Churned => Seen::Moved,
        Verdict::Unknown => Seen::New,
    }
}

/// Counts a seal of shard `shard`'s index `index` checked one by one, and once checking the index
/// whole pays ([`index_pays`]) checks its MAC, on this thread alone (the others go on checking
/// entries meanwhile): the shard's index entries then need no seal check of their own.
fn check_index_once_it_pays(shard: usize, keyed: &Keyed, index: &Index) {
    {
        let mut r = record(shard).lock().unwrap();
        if r.index_whole != Whole::Unchecked {
            return;
        }
        r.index_checks += 1;
        if !index_pays(r.index_checks, index.len() / INDEX_ENTRY) {
            return;
        }
        r.index_whole = Whole::Checking;
    }
    let vouched = index
        .mac()
        .is_some_and(|m| same(&keyed.index_mac(index), m));
    record(shard).lock().unwrap().index_whole = if vouched {
        Whole::Vouched
    } else {
        Whole::Refused
    };
}

/// What an entry found for the identity `w` says of it.
#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    /// Validated at this very identity.
    Known,
    /// Validated at this identity but for its change time, and the bytes have the digest recorded
    /// then: the same file, linked or unlinked since (its new change time to be recorded).
    Moved,
    /// Validated at this identity but for its change time, and not bridged: other bytes, no
    /// recorded digest, or no bytes to check.
    Churned,
    /// Not vouched for: a seal that does not check.
    Unknown,
}

/// [`Verdict`] of the entry `e` (found by `w`'s identity without change time) for `w`, whose bytes
/// are `bytes` when given.
fn verdict(
    keyed: &Keyed,
    e: &Entry,
    w: &Words,
    digest_of: Option<&dyn Fn() -> [u8; 32]>,
) -> Verdict {
    if !keyed.checks(e) {
        return Verdict::Unknown;
    }
    checked_verdict(e, w, digest_of)
}

/// [`verdict`] of an entry whose seal checked, or which its index's own MAC vouched for.
fn checked_verdict(e: &Entry, w: &Words, digest_of: Option<&dyn Fn() -> [u8; 32]>) -> Verdict {
    if stable(&e.words) != stable(w) {
        return Verdict::Unknown;
    }
    if e.words == *w {
        return Verdict::Known;
    }
    match digest_of {
        Some(d) if e.digest != NO_DIGEST && same(&d(), &e.digest) => Verdict::Moved,
        _ => Verdict::Churned,
    }
}

/// Records the file `path` the compactor just wrote as validated (its own output, spec 017 DEC-7's
/// region cache and spec 017's hydration): a region file, or a content-addressed archive, each of
/// whose regions is then recorded under the identity a reader looks it up by. An archive is opened
/// for its identity and closed: a fill writes thousands of them, and a process keeping each open
/// ran out of file descriptors (a cold `import Mathlib` under a limit of 256, macOS's default).
pub fn note_written(path: &Path) {
    if path
        .file_name()
        .is_some_and(|n| n == crate::archive::FILE_NAME)
        && let Some(a) = path.parent().and_then(crate::archive::Archive::open)
        && let Some(whole) = a.whole()
    {
        // Its regions together, under the archive's identity ([`crate::archive::Entry::whole`]) without
        // its device and inode ([`archive_id`]), with the digest of its bytes, which bridges a copy.
        let d = digest_file(&path.to_string_lossy(), &whole).unwrap_or(NO_DIGEST);
        note(&archive_id(&whole), Policy::DATA, &d);
        return;
    }
    if let Some(id) = FileId::of_path(path.as_os_str().as_encoded_bytes()) {
        note(&id, Policy::DATA, &NO_DIGEST);
    }
}

/// A content-addressed archive's identity as its whole is recorded ([`note_written`]) and looked up
/// ([`known_archive`]): without its device and inode, so that a copy of the region cache (a backup
/// restored, a cache copied for each round of a benchmark) finds its entries, by its size and
/// modification time (which `cp -a` and `rsync -a` keep), bridged by the digest of its bytes recorded
/// when it was written. Every archive of a copied cache had a new inode, and each module was walked
/// again: an `import Lean` of a store-only toolchain cost 15.97 G instructions instead of 1.73 G.
pub fn archive_id(id: &FileId) -> FileId {
    FileId {
        dev: 0,
        ino: 0,
        ..*id
    }
}

/// Whether the content-addressed archive `archive` (its file), of identity `whole`, was recorded whole
/// ([`note_written`]): at this identity, or as the same bytes at another device, inode or change time
/// (a copy: its bytes then hashed once, and its new identity recorded).
pub fn known_archive(whole: &FileId, archive: &Path) -> bool {
    let path = archive.to_string_lossy();
    let digest = || digest_file(&path, whole).unwrap_or(NO_DIGEST);
    lookup(&archive_id(whole), Policy::DATA, Some(&digest)) == Seen::Known
}

/// Records that the region file of identity `id`, whose bytes have the digest `digest` ([`digest`];
/// [`NO_DIGEST`] when none was taken), validated (best effort: a record that cannot be written
/// only means the file is walked again next time).
pub fn note(id: &FileId, policy: Policy, digest: &[u8; 32]) {
    let w = words(id, policy);
    let mut r = record(shard_of(&w)).lock().unwrap();
    // noted again with a digest when its entry has none (spec 017 FR22: [`digest_of`])
    let before = r.known.get(&w).copied();
    let digested = *digest != NO_DIGEST && before.is_none_or(|d| d == NO_DIGEST);
    if before.is_some() && !digested {
        return;
    }
    r.known.insert(w, *digest);
    let (Some(path), Some(keyed)) = (r.path.clone(), r.keyed.clone()) else {
        return;
    };
    drop(r);
    let entry = Entry {
        words: w,
        digest: *digest,
        seal: keyed.seal(&w, digest),
    }
    .bytes();
    append(&path, &entry, &keyed);
}

/// spec 017 FR22: records each digest of `items` (an identity validated under `policy` before, the
/// digest of its bytes) with the identity's entry, a shard's entries in one append: an import key's
/// region files hashed once (Mathlib's 55,627 entries one write each cost an `open` each). An
/// identity not validated before (nothing to vouch for), or whose digest is recorded, is skipped.
pub fn note_digests(items: &[(FileId, [u8; 32])], policy: Policy) {
    let mut by_shard: Vec<(Option<(PathBuf, Keyed)>, Vec<u8>)> = vec![(None, Vec::new()); SHARDS];
    for (id, d) in items {
        if *d == NO_DIGEST {
            continue;
        }
        let w = words(id, policy);
        let s = shard_of(&w);
        let mut r = record(s).lock().unwrap();
        if r.known.get(&w) != Some(&NO_DIGEST) {
            continue;
        }
        r.known.insert(w, *d);
        let (Some(path), Some(keyed)) = (r.path.clone(), r.keyed.clone()) else {
            continue;
        };
        drop(r);
        let e = Entry {
            words: w,
            digest: *d,
            seal: keyed.seal(&w, d),
        };
        by_shard[s].0 = Some((path, keyed));
        by_shard[s].1.extend_from_slice(&e.bytes());
    }
    for (path, entries) in &by_shard {
        if let Some((p, keyed)) = path
            && !entries.is_empty()
        {
            append(p, entries, keyed);
        }
    }
}

/// spec 017 FR22: the digest the record holds for the identity `id` validated under `policy` (its
/// entry's, or noted in this process), computing none; and whether it was validated before.
pub fn recorded_digest(id: &FileId, policy: Policy) -> (bool, Option<[u8; 32]>) {
    let w = words(id, policy);
    let cached = |w: &Words| {
        let d = record(shard_of(w)).lock().unwrap().known.get(w).copied();
        d.filter(|d| *d != NO_DIGEST)
    };
    if let Some(d) = cached(&w) {
        return (true, Some(d));
    }
    // a first lookup of the identity reads its entry, and its digest with it
    let known = lookup(id, policy, None) == Seen::Known;
    (known, cached(&w))
}

/// Appends `entries` (whole entries, sealed under `keyed`) to the log at `path` (best effort), and
/// merges the log into its index once it grew past [`LOG_MAX`].
fn append(path: &Path, entries: &[u8], keyed: &Keyed) {
    if let Some(dir) = path.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    // One write per append with `O_APPEND`: concurrent processes' entries do not interleave. In this
    // process, appends and the start of a merge (which moves the log aside) take turns, so that no
    // entry lands in a log already moved; the rest of the merge runs after the turn, other threads
    // appending to a fresh log meanwhile.
    static APPEND: Mutex<()> = Mutex::new(());
    let pending = {
        let _turn = APPEND.lock().unwrap_or_else(|e| e.into_inner());
        let Ok(mut f) =
            private_mode(std::fs::OpenOptions::new().create(true).append(true)).open(&path)
        else {
            return;
        };
        let _ = f.write_all(entries);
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
        let _ = finish_merge(p, INDEX_MAX, keyed);
    }
}

/// spec 017 FR22: the digest of the bytes of the region file `path` of identity `id` ([`digest`]): the
/// one the record holds for the identity under `policy`, else the file's, read through the page
/// cache ([`digest_file`]) and, for a file validated before, recorded with its entry (an entry
/// written by a first walk holds none). `None` when the file at `path` is no longer the one of
/// identity `id`.
pub fn digest_of(id: &FileId, policy: Policy, path: &str) -> Option<[u8; 32]> {
    let (known, recorded) = recorded_digest(id, policy);
    if let Some(d) = recorded {
        return Some(d);
    }
    let d = digest_file(path, id)?;
    if known {
        note(id, policy, &d);
    }
    Some(d)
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

/// The index file, mapped: every process reads it, and a lookup touches a few of its pages (it holds
/// up to INDEX_MAX entries, 54.5 MB, which reading whole cost each `lean` about 40 ms of CPU and its
/// RSS), unless the process checks its MAC ([`index_pays`]). It is replaced only by renaming a new
/// one into place. Its entries are what it dereferences to.
enum Index {
    /// The file, its entries from `start` on, and the MAC its head holds (version 3; none in a
    /// version 2 index).
    Mapped {
        map: crate::archive::ReadOnlyMap,
        start: usize,
        mac: Option<[u8; 32]>,
    },
    Empty,
}

impl std::ops::Deref for Index {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match self {
            Index::Mapped { map, start, .. } => &map[*start..],
            Index::Empty => &[],
        }
    }
}

impl Index {
    /// The MAC of the entries the index's head holds ([`Keyed::index_mac`]).
    fn mac(&self) -> Option<&[u8; 32]> {
        match self {
            Index::Mapped { mac, .. } => mac.as_ref(),
            Index::Empty => None,
        }
    }
}

/// The index at `path` as read, or nothing for a missing or malformed index.
fn read_index(path: &Path) -> Index {
    let Some(map) = crate::archive::map_readonly(path) else {
        return Index::Empty;
    };
    let (start, mac) = if map.starts_with(INDEX_MAGIC) && map.len() >= INDEX_HEAD {
        (INDEX_HEAD, Some(map[8..INDEX_HEAD].try_into().unwrap()))
    } else if map.starts_with(INDEX_MAGIC_2) {
        (INDEX_MAGIC_2.len(), None)
    } else {
        return Index::Empty;
    };
    if !(map.len() - start).is_multiple_of(INDEX_ENTRY) {
        return Index::Empty;
    }
    Index::Mapped { map, start, mac }
}

fn words_at(e: &[u8]) -> Words {
    let mut w = [0u64; 8];
    for (i, c) in e[..64].as_chunks::<8>().0.iter().enumerate() {
        w[i] = u64::from_le_bytes(*c);
    }
    w
}

/// The entry the index's entries `entries` hold for the identity `s` without its change time
/// ([`stable`]): a binary search of them, sorted by that identity.
fn index_find(entries: &[u8], s: &Words) -> Option<Entry> {
    let (mut lo, mut hi) = (0, entries.len() / INDEX_ENTRY);
    while lo < hi {
        let mid = (lo + hi) / 2;
        let e = &entries[mid * INDEX_ENTRY..(mid + 1) * INDEX_ENTRY];
        match cmp_stable(e, s) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => return Some(Entry::at(e)),
        }
    }
    None
}

/// The identity the entry `e` holds, without its change time ([`stable`]), compared with `s` (one
/// without it) word by word, as far as they differ: the first, the size, mostly decides, where
/// reading all eight words of each entry a search passes was most of a lookup's own instructions.
fn cmp_stable(e: &[u8], s: &Words) -> std::cmp::Ordering {
    for (i, x) in s.iter().enumerate() {
        let y = if i == 3 || i == 4 {
            0
        } else {
            u64::from_le_bytes(e[8 * i..8 * i + 8].try_into().unwrap())
        };
        match y.cmp(x) {
            std::cmp::Ordering::Equal => {}
            o => return o,
        }
    }
    std::cmp::Ordering::Equal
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
fn merge(log: &Path, index: &Path, max: usize, keyed: &Keyed) -> std::io::Result<()> {
    match begin_merge(log, index)? {
        Some(p) => finish_merge(p, max, keyed),
        None => Ok(()),
    }
}

/// The first part of [`merge`], quick: the lock taken (`None` when another merge holds it), the
/// log moved aside, and the logs interrupted merges left behind (their process exited during the
/// merge, `<log>.merging.<pid>`): with the lock held, no running merge uses them.
fn begin_merge(log: &Path, index: &Path) -> std::io::Result<Option<Pending>> {
    let lock = with_suffix(index, ".lock");
    let take = || {
        private_mode(std::fs::OpenOptions::new().write(true).create_new(true))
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

/// The machine's boot id: the kernel's on Linux; on macOS, which has none, the boot time in
/// seconds since the epoch, to the ten seconds (the time now less the time since boot, which
/// `CLOCK_MONOTONIC` counts there, sleep included); empty where there is neither. Two processes
/// that compute different ids treat each other's locks as another machine's, which go stale with
/// age alone.
fn boot_id() -> String {
    #[cfg(target_os = "macos")]
    {
        let since_boot = nix::time::clock_gettime(nix::time::ClockId::CLOCK_MONOTONIC)
            .map(|t| t.tv_sec() as u64)
            .unwrap_or(0);
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        if since_boot > 0 && now > since_boot {
            return format!("darwin-{}", (now - since_boot) / 10);
        }
        String::new()
    }
    #[cfg(target_os = "windows")]
    {
        crate::archive::win_boot_id()
    }
    #[cfg(not(any(target_os = "macos", target_os = "windows")))]
    std::fs::read_to_string("/proc/sys/kernel/random/boot_id")
        .map(|s| s.trim().to_string())
        .unwrap_or_default()
}

/// Whether no process `pid` exists on this machine.
fn process_exited(pid: u32) -> bool {
    #[cfg(unix)]
    {
        match i32::try_from(pid) {
            Ok(p) if p > 0 => {
                nix::sys::signal::kill(nix::unistd::Pid::from_raw(p), None)
                    == Err(nix::errno::Errno::ESRCH)
            }
            // No process has such an id.
            _ => true,
        }
    }
    #[cfg(windows)]
    {
        crate::archive::win_process_exited(pid)
    }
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
    boot == boot_id() && pid.parse::<u32>().is_ok_and(process_exited)
}

/// The rest of [`merge`]: the logs folded into the index, written under a temporary name and
/// renamed into place, then the logs and the lock removed (the lock even on failure). A process
/// that exits first leaves its moved log for the next merge, and the lock to go stale.
fn finish_merge(p: Pending, max: usize, keyed: &Keyed) -> std::io::Result<()> {
    let Pending { lock, index, logs } = p;
    let index = index.as_path();
    let merged = (|| -> std::io::Result<()> {
        let old = read_index(index);
        let mut log_data = Vec::with_capacity(logs.len());
        for l in &logs {
            log_data.push(std::fs::read(l)?);
        }
        // Only entries that check go into the new index, whose MAC vouches for every one of them
        // (whoever can write the cache directory can write a log entry): the old index's, vouched
        // for by its own MAC or else each by its seal, and the logs', each by its seal.
        let old_vouched = old.mac().is_some_and(|m| same(&keyed.index_mac(&old), m));
        // Each entry with its merge (epoch) and its place (a later entry of a log, a change time
        // recorded after its file was linked, is the newer).
        let mut all: Vec<(Words, Entry, u64, usize)> = Vec::new();
        let mut newest = 0u64;
        for e in old.as_chunks::<INDEX_ENTRY>().0 {
            let epoch = u64::from_le_bytes(e[ENTRY..INDEX_ENTRY].try_into().unwrap());
            newest = newest.max(epoch);
            let e = Entry::at(e);
            if old_vouched || keyed.checks(&e) {
                all.push((stable(&e.words), e, epoch, all.len()));
            }
        }
        // Each log on its own: one cut short by its process ends in part of an entry.
        for bytes in &log_data {
            for e in bytes.as_chunks::<ENTRY>().0 {
                let e = Entry::at(e);
                if keyed.checks(&e) {
                    all.push((stable(&e.words), e, newest + 1, all.len()));
                }
            }
        }
        // One entry per identity (without its change time), the newest.
        all.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)).then(b.3.cmp(&a.3)));
        all.dedup_by(|later, kept| later.0 == kept.0);
        if all.len() > max {
            all.sort_by_key(|a| std::cmp::Reverse(a.2));
            all.truncate(max);
            all.sort_by_key(|a| a.0);
        }
        let mut entries = Vec::with_capacity(all.len() * INDEX_ENTRY);
        for (_, e, epoch, _) in &all {
            entries.extend_from_slice(&e.bytes());
            entries.extend_from_slice(&epoch.to_le_bytes());
        }
        let mut out = Vec::with_capacity(INDEX_HEAD + entries.len());
        out.extend_from_slice(INDEX_MAGIC);
        out.extend_from_slice(&keyed.index_mac(&entries));
        out.extend_from_slice(&entries);
        let tmp = with_suffix(index, &format!(".tmp.{}", std::process::id()));
        private_mode(
            std::fs::OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true),
        )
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
/// keyed seal, so that [`snapshot_sealed`] lets this user's own unchanged snapshot be read with its
/// closures. Best effort: without a key, the snapshot is refused when read.
pub fn seal_snapshot(path: &str) {
    let (Some(id), Some(key)) = (FileId::of_path(path.as_bytes()), key()) else {
        return;
    };
    let w = words(&id, Policy::SEALED);
    let mut entry = Vec::with_capacity(SNAPSHOT_ENTRY);
    entry.extend_from_slice(&bytes_of(&w));
    entry.extend_from_slice(&Keyed::new(&key).seal_identity(&w));
    let _ = std::fs::write(seal_path(path), entry);
}

/// spec 017 FR22: whether the region file at `path`, of identity `id`, is a snapshot this user's
/// slean wrote ([`seal_snapshot`]) and nothing changed since.
pub fn snapshot_sealed(path: &str, id: &FileId) -> bool {
    let Some(key) = key() else {
        return false;
    };
    let Ok(e) = std::fs::read(seal_path(path)) else {
        return false;
    };
    let w = words(id, Policy::SEALED);
    e.len() == SNAPSHOT_ENTRY
        && e[..64] == bytes_of(&w)
        && same(
            &Keyed::new(&key).seal_identity(&w),
            e[64..].try_into().unwrap(),
        )
}

#[cfg(test)]
mod tests {
    /// spec 017 FR22: a merge lock's holder is alive while the kernel knows its process: this
    /// process is, a child that was waited for is not (on macOS too, where `/proc` is absent).
    #[test]
    fn a_lock_holders_liveness_is_asked_of_the_kernel() {
        assert!(!super::process_exited(std::process::id()));
        assert!(super::process_exited(4_000_000_000));
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("--list")
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let pid = child.id();
        child.wait().unwrap();
        assert!(super::process_exited(pid));
        assert!(
            !super::boot_id().is_empty()
                || cfg!(not(any(target_os = "linux", target_os = "macos")))
        );
    }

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

    /// The bytes of an entry for `w` without a digest, sealed under `key`.
    fn entry_of(key: &[u8; 32], w: &Words) -> [u8; ENTRY] {
        Entry {
            words: *w,
            digest: NO_DIGEST,
            seal: seal(key, w, &NO_DIGEST),
        }
        .bytes()
    }

    /// spec 017 FR22: an entry is found by its identity without the change time; at the same
    /// identity it is known; with the change time alone moved (a hard link made or removed), it
    /// stands for the file only when the bytes given have the digest it recorded (other bytes, an
    /// entry recorded without a digest, or no bytes to check: walked); a seal that does not check
    /// vouches for nothing; and a merge keeps the newest entry of an identity, the change time a
    /// later process recorded.
    #[test]
    fn moved_change_times_are_checked_by_the_bytes_digest() {
        let key = [4u8; 32];
        let keyed = Keyed::new(&key);
        let (bytes, other) = (b"the region's bytes".as_slice(), b"other bytes".as_slice());
        let w = words(&id(), Policy::DATA);
        let e = Entry {
            words: w,
            digest: digest(bytes),
            seal: keyed.seal(&w, &digest(bytes)),
        };
        let mut linked = id();
        linked.ctime += 7;
        let moved = words(&linked, Policy::DATA);
        assert_eq!(stable(&moved), stable(&w));
        assert_eq!(verdict(&keyed, &e, &w, None), Verdict::Known);
        assert_eq!(
            verdict(&keyed, &e, &moved, Some(&|| digest(bytes))),
            Verdict::Moved
        );
        assert_eq!(
            verdict(&keyed, &e, &moved, Some(&|| digest(other))),
            Verdict::Churned
        );
        assert_eq!(verdict(&keyed, &e, &moved, None), Verdict::Churned);
        let undigested = Entry {
            digest: NO_DIGEST,
            seal: keyed.seal(&w, &NO_DIGEST),
            ..e
        };
        assert_eq!(verdict(&keyed, &undigested, &w, None), Verdict::Known);
        assert_eq!(
            verdict(&keyed, &undigested, &moved, Some(&|| digest(bytes))),
            Verdict::Churned
        );
        // Another key's seal, or another digest under this one: nothing.
        let forged = Entry {
            seal: Keyed::new(&[5u8; 32]).seal(&w, &e.digest),
            ..e
        };
        assert_eq!(verdict(&keyed, &forged, &w, None), Verdict::Unknown);
        let swapped = Entry {
            digest: digest(other),
            ..e
        };
        assert_eq!(
            verdict(&keyed, &swapped, &moved, Some(&|| digest(other))),
            Verdict::Unknown
        );
        // A rewrite in place (other size or modification time) is another identity.
        let mut rewritten = id();
        rewritten.mtime_ns += 1;
        assert_ne!(stable(&words(&rewritten, Policy::DATA)), stable(&w));
        // Merged, the change time recorded last stands for the identity.
        let dir = std::env::temp_dir().join(format!("slean-valid-moved-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (log, idx) = (dir.join("rec"), dir.join("rec.idx"));
        let later = Entry {
            words: moved,
            seal: keyed.seal(&moved, &e.digest),
            ..e
        };
        let mut b = e.bytes().to_vec();
        b.extend_from_slice(&later.bytes());
        std::fs::write(&log, b).unwrap();
        merge(&log, &idx, 1000, &keyed).unwrap();
        let index = read_index(&idx);
        assert_eq!(index.len() / INDEX_ENTRY, 1);
        let found = index_find(&index, &stable(&w)).unwrap();
        assert_eq!(found.words, moved);
        assert_eq!(verdict(&keyed, &found, &moved, None), Verdict::Known);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR22: a content-addressed archive is recorded and looked up without its device and
    /// inode ([`archive_id`]): a copy (another device, inode and change time, its size and modification
    /// time kept, as `cp -a` keeps them) finds the archive's entry and stands for it when its bytes have
    /// the digest recorded, not with other bytes; an identity with its device and inode is not the
    /// archive's. (A copied region cache was walked whole again: 15.97 G instructions for an `import
    /// Lean` of a store-only toolchain instead of 1.73 G.)
    #[test]
    fn a_copied_archive_is_bridged_by_its_digest() {
        let key = [6u8; 32];
        let keyed = Keyed::new(&key);
        let (bytes, other) = (
            b"an archive's bytes".as_slice(),
            b"other bytes!!".as_slice(),
        );
        let w = words(&archive_id(&id()), Policy::DATA);
        let e = Entry {
            words: w,
            digest: digest(bytes),
            seal: keyed.seal(&w, &digest(bytes)),
        };
        let mut copy = id();
        copy.dev += 1;
        copy.ino += 100;
        copy.ctime += 9;
        let c = words(&archive_id(&copy), Policy::DATA);
        assert_eq!(stable(&c), stable(&w));
        assert_eq!(
            verdict(&keyed, &e, &c, Some(&|| digest(bytes))),
            Verdict::Moved
        );
        assert_eq!(
            verdict(&keyed, &e, &c, Some(&|| digest(other))),
            Verdict::Churned
        );
        assert_ne!(stable(&words(&copy, Policy::DATA)), stable(&w));
    }

    /// spec 017 FR22: a seal is the keyed BLAKE3 hash, under the key, of the version, the identity
    /// and the digest (a snapshot's: of the snapshot version and the identity), computed here
    /// independently; the key is reused across seals.
    #[test]
    fn keyed_seals_are_blake3_keyed_hashes() {
        let key: [u8; 32] = std::array::from_fn(|i| (i * 7 + 3) as u8);
        let keyed = Keyed::new(&key);
        let d = [7u8; 32];
        let mac = |msg: &[&[u8]]| -> [u8; 32] {
            let mut h = blake3::Hasher::new_keyed(&key);
            for m in msg {
                h.update(m);
            }
            *h.finalize().as_bytes()
        };
        for w in [words(&id(), Policy::DATA), words(&id(), Policy::SEALED)] {
            let expected = mac(&[&VERSION.to_le_bytes(), &bytes_of(&w), &d]);
            assert_eq!(keyed.seal(&w, &d), expected);
            assert_eq!(keyed.seal(&w, &d), expected, "the key is not consumed");
            assert_eq!(seal(&key, &w, &d), expected);
            // A snapshot's seal: its identity alone, under the snapshot version.
            let snapshot = mac(&[&SNAPSHOT_VERSION.to_le_bytes(), &bytes_of(&w)]);
            assert_eq!(keyed.seal_identity(&w), snapshot);
        }
    }

    /// spec 017 FR22: a seal depends on the key and on every field of the identity (the change
    /// time included).
    #[test]
    fn seals_depend_on_the_key_and_every_field() {
        let k1 = [1u8; 32];
        let k2 = [2u8; 32];
        let (d, d2) = ([1u8; 32], [2u8; 32]);
        let a = words(&id(), Policy::DATA);
        let mut b = id();
        b.ctime_ns += 1;
        assert!(!same(&seal(&k1, &a, &d), &seal(&k2, &a, &d)));
        assert!(!same(
            &seal(&k1, &a, &d),
            &seal(&k1, &words(&b, Policy::DATA), &d)
        ));
        assert!(!same(
            &seal(&k1, &a, &d),
            &seal(&k1, &words(&id(), Policy::SEALED), &d)
        ));
        assert!(!same(&seal(&k1, &a, &d), &seal(&k1, &a, &d2)));
        assert!(same(&seal(&k1, &a, &d), &seal(&k1, &a, &d)));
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
            let b = Entry {
                words: w,
                digest: NO_DIGEST,
                seal: seal(&[3u8; 32], &w, &NO_DIGEST),
            }
            .bytes()
            .to_vec();
            (w, b)
        };
        let (w0, b0) = entry(0);
        std::fs::write(&log, &b0).unwrap();
        // A running process's lock (this one's): left, the log too.
        std::fs::write(&lock, format!("{} {}\n", boot_id(), std::process::id())).unwrap();
        merge(&log, &idx, 1000, &Keyed::new(&[3u8; 32])).unwrap();
        assert!(log.exists() && lock.exists() && !idx.exists());
        // Another boot's lock with an exited process's id: left.
        std::fs::write(&lock, "another-boot 4000000000\n").unwrap();
        merge(&log, &idx, 1000, &Keyed::new(&[3u8; 32])).unwrap();
        assert!(log.exists() && !idx.exists());
        if boot_id().is_empty() {
            return;
        }
        // This boot's lock whose process has exited (no process has that id): taken over.
        std::fs::write(&lock, format!("{} 4000000000\n", boot_id())).unwrap();
        merge(&log, &idx, 1000, &Keyed::new(&[3u8; 32])).unwrap();
        assert!(!log.exists() && !lock.exists());
        assert!(index_find(&read_index(&idx), &stable(&w0)).is_some());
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
                b.extend_from_slice(&entry_of(&key, w));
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
        merge(&log, &idx, 1000, &Keyed::new(&key)).unwrap();
        let index = read_index(&idx);
        assert_eq!(index.len() / INDEX_ENTRY, 24);
        for w in mine.iter().chain(&orphan).chain(&cut_short[..4]) {
            let e = index_find(&index, &stable(w)).unwrap();
            assert!(same(&e.seal, &seal(&key, w, &NO_DIGEST)));
        }
        assert!(index_find(&index, &stable(&cut_short[4])).is_none());
        let left: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(left, vec![std::ffi::OsString::from("rec.idx")]);
        // An orphan alone, with no log of this process.
        let late: Vec<Words> = (30..33).map(ident).collect();
        write(&dir.join("rec.merging.4000003"), &late, 0);
        merge(&log, &idx, 1000, &Keyed::new(&key)).unwrap();
        let index = read_index(&idx);
        assert!(
            late.iter()
                .all(|w| index_find(&index, &stable(w)).is_some())
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// emptied) whose entries a binary search finds with their seals; past the cap, the identities
    /// of the oldest merges go; a merge that finds the lock taken leaves the log as it is.
    /// spec 017 FR22: a file's digest read through the page cache is its bytes' digest, and none is
    /// given for a file that is not (or no longer) the one of the identity.
    #[test]
    fn a_files_digest_is_read_only_while_it_is_the_identitys() {
        let dir = std::env::temp_dir().join(format!("slean-digest-file-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("r.olean");
        let bytes: Vec<u8> = (0..300_000u32).map(|i| (i % 251) as u8).collect();
        std::fs::write(&p, &bytes).unwrap();
        let path = p.to_str().unwrap();
        let id = FileId::of_path(path.as_bytes()).unwrap();
        assert_eq!(digest_file(path, &id), Some(digest(&bytes)));
        std::fs::write(&p, b"another file").unwrap();
        assert_eq!(digest_file(path, &id), None, "another file at the path");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR22: an identity and the same with another change time are in one shard (an entry
    /// is found by its identity without change time), and identities spread over the shards.
    #[test]
    fn identities_spread_over_shards_change_times_kept_together() {
        let id = |ino: u64, ctime: i64| FileId {
            size: 4096 + ino,
            mtime: 1_700_000_000,
            mtime_ns: 7,
            ctime,
            ctime_ns: 3,
            dev: 42,
            ino,
        };
        let mut used = [false; SHARDS];
        for ino in 0..4096 {
            let a = shard_of(&words(&id(ino, 1_700_000_000), Policy::DATA));
            let b = shard_of(&words(&id(ino, 1_800_000_000), Policy::DATA));
            assert_eq!(a, b, "a moved change time stays in its shard");
            used[a] = true;
        }
        assert!(
            used.iter().all(|&u| u),
            "every shard holds some of 4,096 identities"
        );
    }

    /// spec 017 FR22: a merge seals the index whole as well as entry by entry, and takes only the
    /// entries that check: a forged log entry (another key's seal) is dropped, never vouched for by
    /// the index's MAC; the MAC checks under the key, not under another, nor once a byte of an entry
    /// changes (whose own seal then fails too, the others' still checking); a version 2 index (no
    /// MAC) is read, and the next merge rewrites it in version 3 with only its entries that check.
    /// The search compares an entry's identity as [`stable`] does.
    #[test]
    fn a_merge_seals_the_index_whole_with_only_entries_that_check() {
        let dir = std::env::temp_dir().join(format!("slean-valid-whole-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (log, idx) = (dir.join("rec"), dir.join("rec.idx"));
        let key = [8u8; 32];
        let keyed = Keyed::new(&key);
        let ident = |i: u64| {
            let mut x = id();
            x.ino = 3000 + i;
            x.size = i * 5 % 11;
            words(&x, Policy::DATA)
        };
        let good: Vec<Words> = (0..20).map(ident).collect();
        let forged = ident(99);
        let mut b = Vec::new();
        for w in &good {
            b.extend_from_slice(&entry_of(&key, w));
        }
        b.extend_from_slice(&entry_of(&[1u8; 32], &forged));
        std::fs::write(&log, &b).unwrap();
        merge(&log, &idx, 1000, &keyed).unwrap();
        let index = read_index(&idx);
        assert_eq!(index.len() / INDEX_ENTRY, 20);
        assert!(index_find(&index, &stable(&forged)).is_none());
        assert!(
            good.iter()
                .all(|w| index_find(&index, &stable(w)).is_some())
        );
        let mac = *index.mac().unwrap();
        assert!(same(&keyed.index_mac(&index), &mac));
        assert!(!same(&Keyed::new(&[1u8; 32]).index_mac(&index), &mac));
        for e in index.chunks_exact(INDEX_ENTRY) {
            for w in good.iter().chain([&forged]) {
                let s = stable(w);
                assert_eq!(cmp_stable(e, &s), stable(&words_at(e)).cmp(&s));
            }
        }
        // A byte of the first entry's digest changed: neither the MAC nor that entry's seal checks.
        let mut bytes = std::fs::read(&idx).unwrap();
        bytes[INDEX_HEAD + 70] ^= 1;
        std::fs::write(&idx, &bytes).unwrap();
        let tampered = read_index(&idx);
        assert!(!same(&keyed.index_mac(&tampered), tampered.mac().unwrap()));
        assert!(!keyed.checks(&Entry::at(&tampered[..INDEX_ENTRY])));
        assert!(keyed.checks(&Entry::at(&tampered[INDEX_ENTRY..2 * INDEX_ENTRY])));
        // The same entries in a version 2 index: read without a MAC, then rewritten in version 3
        // by the next merge, without the entry that does not check.
        let mut v2 = INDEX_MAGIC_2.to_vec();
        v2.extend_from_slice(&tampered);
        drop(tampered);
        std::fs::write(&idx, &v2).unwrap();
        let old = read_index(&idx);
        assert!(old.mac().is_none());
        assert_eq!(old.len() / INDEX_ENTRY, 20);
        drop(old);
        std::fs::write(&log, entry_of(&key, &ident(50))).unwrap();
        merge(&log, &idx, 1000, &keyed).unwrap();
        let index = read_index(&idx);
        assert_eq!(index.len() / INDEX_ENTRY, 20);
        assert!(index_find(&index, &stable(&ident(50))).is_some());
        assert!(same(&keyed.index_mac(&index), index.mac().unwrap()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR22: a process checks a shard's index whole once it has checked one in seven of its
    /// entries one by one: an empty index at once, an index of half a million identities after
    /// 74,899 seals.
    #[test]
    fn the_whole_index_is_checked_once_it_pays() {
        assert!(index_pays(0, 0));
        assert!(!index_pays(1, 8));
        assert!(index_pays(1, 7));
        assert!(!index_pays(74_898, 1 << 19));
        assert!(index_pays(74_899, 1 << 19));
    }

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
                f.write_all(&entry_of(&key, w)).unwrap();
            }
        };
        let count = |index: &[u8]| index.len() / INDEX_ENTRY;
        let first: Vec<Words> = (0..50).rev().map(ident).collect();
        append(&first);
        merge(&log, &idx, 1000, &Keyed::new(&key)).unwrap();
        // The log moved aside and removed: appends start a fresh one.
        assert!(!log.exists());
        let index = read_index(&idx);
        assert_eq!(count(&index), 50);
        for w in &first {
            let e = index_find(&index, &stable(w)).unwrap();
            assert!(same(&e.seal, &seal(&key, w, &NO_DIGEST)));
        }
        assert!(index_find(&index, &stable(&ident(1000))).is_none());
        // Seen again, an identity counts once, under the newer merge; past the cap of 60, 20 of the
        // first merge's other 40 go.
        let second: Vec<Words> = (40..80).map(ident).collect();
        append(&second);
        merge(&log, &idx, 60, &Keyed::new(&key)).unwrap();
        let index = read_index(&idx);
        assert_eq!(count(&index), 60);
        assert!(
            second
                .iter()
                .all(|w| index_find(&index, &stable(w)).is_some())
        );
        assert_eq!(
            (0..40)
                .filter(|&i| index_find(&index, &stable(&ident(i))).is_some())
                .count(),
            20
        );
        let ws: Vec<Words> = index[..]
            .chunks_exact(INDEX_ENTRY)
            .map(|e| stable(&words_at(e)))
            .collect();
        assert!(ws.windows(2).all(|p| p[0] < p[1]));
        // The lock taken: the log stays.
        std::fs::write(with_suffix(&idx, ".lock"), b"").unwrap();
        append(&[ident(500)]);
        merge(&log, &idx, 60, &Keyed::new(&key)).unwrap();
        assert_eq!(std::fs::metadata(&log).unwrap().len(), ENTRY as u64);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
