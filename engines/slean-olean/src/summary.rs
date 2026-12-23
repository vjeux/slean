//! spec 017 FR27: what an import needs of a module file without reading the file's objects,
//! recorded per file identity the first time the file is read: whether the module is in the module
//! system, and its imports. A first read of a mapped page makes the 64 KiB around it resident
//! (Linux's fault-around), and walking the import graph read the root of every module file: on an
//! `import Mathlib` image hit, a 64 KiB window of each of its 44,000 region files.
//!
//! The record is a log per library (a `lib/lean` directory: a package's build output, the
//! toolchain's library) under the user's cache directory (`$XDG_CACHE_HOME/slean` or
//! `~/.cache/slean`), which a process appends the summaries it makes to and reads when it first
//! imports from that library, checking an entry when it looks the entry up. Each entry is sealed with keyed BLAKE3 under a key derived from the user's secret (spec 007 FR2), as
//! the record of validated files is: whoever can write the cache directory cannot make an import
//! read other modules than the files name. An entry is found by the file's whole identity
//! ([`FileId`]), so a file rewritten or replaced (its change time moves) is summarized again; one that can
//! change and keep it is not recorded. Tests keep
//! their own logs through `XDG_CACHE_HOME`; without a cache directory none is kept.

use crate::archive::FileId;
use rustc_hash::FxHashMap;
use slean_base::sync::{Mutex, OnceLock};
use std::io::Write;
use std::path::PathBuf;

/// A component of a module's name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Component {
    Str(String),
    Num(u64),
}

/// One import of a module file, as its `ModuleData` holds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// The imported module's name, its components from the root.
    pub module: Vec<Component>,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

/// What an import reads of a module file's `ModuleData` to walk the import graph: whether the
/// module is in the module system, and its imports, kept encoded (`[flags: u8][components: u32]`,
/// then each component `[0][len: u32][UTF-8]` or `[1][u64]`): the walk makes each distinct import
/// once ([`RawImport::bytes`] keys it), and reading a summary allocates nothing per import.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    pub is_module: bool,
    /// The imports' records, checked well formed.
    imports: Box<[u8]>,
    /// An IR file's declarations, for slean-ir's lookups ([`IrDecls`]).
    pub ir: Option<IrDecls>,
}

/// The declarations of an IR file's `declMapExt` entries (`Lean.IR.Decl`s, sorted by
/// `Name.quickLt`, so by name hash first): where their array is in the file's region, and the cached
/// hash (`Name.hash`) of each one's name, in order. A lookup searches the hashes, then compares the
/// names of equal hash only, rather than reading a declaration and its name at each step of a binary
/// search (each in a page of its own; slean-ir: 70% of an `import Mathlib` image hit's `.ir` pages).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrDecls {
    /// The array's address, in the region mapped at its base address (a relocated region's array is
    /// elsewhere, and finds no column).
    pub at: u64,
    pub hashes: Box<[u64]>,
}

/// One import of a [`Summary`], as its record.
#[derive(Clone, Copy, Debug)]
pub struct RawImport<'a> {
    /// The whole record: equal records are equal imports.
    pub bytes: &'a [u8],
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

/// A component of a [`RawImport`]'s module name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComponentRef<'a> {
    Str(&'a str),
    Num(u64),
}

impl Summary {
    /// The summary of a module file in the module system or not, with these imports.
    pub fn new(is_module: bool, imports: &[Import]) -> Summary {
        let mut out = Vec::new();
        for i in imports {
            // The record's length, filled in once it is written.
            let len_at = out.len();
            out.extend_from_slice(&0u32.to_le_bytes());
            out.push(
                u8::from(i.import_all) | u8::from(i.is_exported) << 1 | u8::from(i.is_meta) << 2,
            );
            out.extend_from_slice(&(i.module.len() as u32).to_le_bytes());
            for c in &i.module {
                match c {
                    Component::Str(s) => {
                        out.push(0);
                        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
                        out.extend_from_slice(s.as_bytes());
                    }
                    Component::Num(n) => {
                        out.push(1);
                        out.extend_from_slice(&n.to_le_bytes());
                    }
                }
            }
            let len = (out.len() - len_at - 4) as u32;
            out[len_at..len_at + 4].copy_from_slice(&len.to_le_bytes());
        }
        Summary {
            is_module,
            imports: out.into_boxed_slice(),
            ir: None,
        }
    }

    /// The imports, in order.
    pub fn imports(&self) -> impl Iterator<Item = RawImport<'_>> {
        let mut at = 0;
        std::iter::from_fn(move || {
            let (len, bytes) = record_at(&self.imports, at)?;
            at += 4 + len;
            let flags = bytes[0];
            Some(RawImport {
                bytes,
                import_all: flags & 1 != 0,
                is_exported: flags & 2 != 0,
                is_meta: flags & 4 != 0,
            })
        })
    }
}

impl<'a> RawImport<'a> {
    /// The module name's components, from the root.
    pub fn components(&self) -> impl Iterator<Item = ComponentRef<'a>> {
        let b = self.bytes;
        let n = u32::from_le_bytes(b[1..5].try_into().unwrap());
        let mut at = 5;
        (0..n).map(move |_| {
            if b[at] == 0 {
                let len = u32::from_le_bytes(b[at + 1..at + 5].try_into().unwrap()) as usize;
                let s = &b[at + 5..at + 5 + len];
                at += 5 + len;
                // UTF-8 as written; a string that is not would name no module.
                ComponentRef::Str(std::str::from_utf8(s).unwrap_or_default())
            } else {
                let k = u64::from_le_bytes(b[at + 1..at + 9].try_into().unwrap());
                at += 9;
                ComponentRef::Num(k)
            }
        })
    }
}

/// The import record at `at` in `b` (`[len: u32]`, then `len` bytes: `[flags: u8][components: u32]`
/// and the components): its length and its bytes after the length; `None` at the end or past it.
/// A record is found by its length alone: walking its components to find its end made reading
/// summaries 3% of `lean` on an empty file.
fn record_at(b: &[u8], at: usize) -> Option<(usize, &[u8])> {
    let len = u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?) as usize;
    let body = b.get(at + 4..(at + 4).checked_add(len)?)?;
    (len >= 5).then_some((len, body))
}

/// Bumped when a summary's content or encoding changes: a log of another version is not read.
/// Version 2: each import record starts with its length. Version 3: an IR file's declarations
/// ([`IrDecls`]). Version 4: an entry's payload starts with its file path's hash, so that a
/// library's log keeps only each path's last summary when it is compacted ([`shard`]). Version 5:
/// an IR file's declarations are kept in a log of their own ([`ir_library`]). Version 6: a library is a
/// package's modules under a `lib/lean` directory ([`library_of`]). Version 7: only a file whose
/// identity tells all of its later changes ([`crate::archive::told`]) is recorded.
const VERSION: u32 = 7;
/// The log's first bytes.
const MAGIC: &[u8; 8] = b"SLMSUM01";
/// Past this size a log is started afresh (summaries are made again as files are read).
const LOG_MAX: u64 = 16 << 20;
/// The purpose of the key that seals the log.
const KEY_PURPOSE: &str = "slean 2026-12-15 module summaries";

/// A file path's hash, the first word of an entry's payload: the entries of one path in a log are
/// versions of one file, of which a compacted log keeps the last.
fn path_hash(path: &[u8]) -> u64 {
    path.iter().fold(0xcbf2_9ce4_8422_2325_u64, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// The identity words an entry is found by.
fn words(id: &FileId) -> [u64; 7] {
    [
        id.size,
        id.mtime as u64,
        id.mtime_ns,
        id.ctime as u64,
        id.ctime_ns,
        id.dev,
        id.ino,
    ]
}

/// An entry's payload: `[is_module: u8][imports: u32]`, then the imports' records.
fn encode(s: &Summary, out: &mut Vec<u8>) {
    out.push(u8::from(s.is_module));
    out.extend_from_slice(&(s.imports().count() as u32).to_le_bytes());
    out.extend_from_slice(&(s.imports.len() as u32).to_le_bytes());
    out.extend_from_slice(&s.imports);
    match &s.ir {
        None => out.push(0),
        Some(ir) => {
            out.push(1);
            out.extend_from_slice(&ir.at.to_le_bytes());
            out.extend_from_slice(&(ir.hashes.len() as u32).to_le_bytes());
            for h in &ir.hashes {
                out.extend_from_slice(&h.to_le_bytes());
            }
        }
    }
}

fn decode(payload: &[u8]) -> Option<Summary> {
    let u32_at = |o: usize| -> Option<u32> {
        Some(u32::from_le_bytes(payload.get(o..o + 4)?.try_into().ok()?))
    };
    let u64_at = |o: usize| -> Option<u64> {
        Some(u64::from_le_bytes(payload.get(o..o + 8)?.try_into().ok()?))
    };
    let is_module = *payload.first()? != 0;
    let n = u32_at(1)?;
    let len = u32_at(5)? as usize;
    let records = payload.get(9..9usize.checked_add(len)?)?;
    let mut at = 0;
    for _ in 0..n {
        at += 4 + record_at(records, at)?.0;
    }
    if at != records.len() {
        return None;
    }
    let mut o = 9 + len;
    let ir = match *payload.get(o)? {
        0 => {
            o += 1;
            None
        }
        1 => {
            let at = u64_at(o + 1)?;
            let k = u32_at(o + 9)? as usize;
            o += 13;
            let mut hashes = Vec::with_capacity(k.min(1 << 20));
            for i in 0..k {
                hashes.push(u64_at(o + 8 * i)?);
            }
            o += 8 * k;
            Some(IrDecls {
                at,
                hashes: hashes.into_boxed_slice(),
            })
        }
        _ => return None,
    };
    (o == payload.len()).then(|| Summary {
        is_module,
        imports: records.into(),
        ir,
    })
}

/// The seal of an entry: keyed BLAKE3 of the version, the identity and the payload.
fn seal(key: &[u8; 32], w: &[u64; 7], payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(&VERSION.to_le_bytes());
    for x in w {
        h.update(&x.to_le_bytes());
    }
    h.update(payload);
    *h.finalize().as_bytes()
}

/// The log of one library ([`library_of`]) as this process read it, and the summaries it looked up
/// or made. The log's entries are checked when it is read: those a seal of the log's first bytes
/// covers (`<log>.seal`, written by a process that checked every entry before it) by one keyed hash
/// of those bytes, the others each by its own seal, and the log is sealed again when all were the
/// key's: a keyed hash per entry cost 2.4 K instructions, 7% of `lean` on an empty file.
struct Shard {
    /// Where the log is (`None`: no record is kept).
    file: Option<PathBuf>,
    /// The log as it was read and checked ([`Log`]).
    log: Log,
    /// Each checked entry's start in the log (its length word), by the hash of its identity
    /// ([`id_hash`]): a lookup compares the identity it finds there ([`Shard::find`]). Not a map
    /// of whole identities to ranges (80 bytes an entry: Mathlib's library log has 44,000).
    index: FxHashMap<u64, u32>,
    /// The summaries made by this process ([`note`], [`note_ir`]), which the log it read lacks. An
    /// entry of the log is decoded at each lookup, from the checked bytes, not kept twice.
    known: FxHashMap<[u64; 7], std::sync::Arc<Summary>>,
    /// The entries made since the last [`flush`], appended to the log in one write.
    pending: Vec<u8>,
}

/// A library's log as a process read it: mapped from its file when the file is the user's own and
/// no one else may write it (its pages the page cache's, shared with the other processes reading
/// it, not this process's heap: Mathlib's is 14 MB), else its bytes read. A mapped log's bytes are
/// the ones its check read: its owner's processes only ever append to it, and a log started
/// afresh or compacted is another file renamed into place ([`append`], [`compacted`]); a log
/// someone else may write could change after its check, so it is read.
enum Log {
    Mapped(memmap2::Mmap),
    Read(Vec<u8>),
}

impl Log {
    /// The log at `file`, `None` when there is none.
    fn open(file: &std::path::Path) -> Option<Log> {
        let f = std::fs::File::open(file).ok()?;
        #[cfg(unix)]
        if let Ok(meta) = f.metadata() {
            use std::os::unix::fs::MetadataExt as _;
            #[allow(unsafe_code)]
            // SAFETY: `geteuid` reads the process's effective user id.
            let me = unsafe { libc::geteuid() };
            if meta.len() > 0 && meta.uid() == me && meta.mode() & 0o022 == 0 {
                #[allow(unsafe_code)]
                // SAFETY: a file of the user's own that no one else may write, whose bytes its
                // writers (this module) only ever append to: the mapping's bytes do not change.
                if let Ok(m) = unsafe { memmap2::Mmap::map(&f) } {
                    return Some(Log::Mapped(m));
                }
            }
        }
        let mut bytes = Vec::new();
        std::io::Read::read_to_end(&mut { f }, &mut bytes).ok()?;
        Some(Log::Read(bytes))
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Log::Mapped(m) => m,
            Log::Read(v) => v,
        }
    }
}

/// The hash an entry's identity is indexed by ([`Shard::index`]).
fn id_hash(w: &[u64; 7]) -> u64 {
    let mut b = [0u8; 56];
    for (i, x) in w.iter().enumerate() {
        b[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
    xxhash_rust::xxh3::xxh3_64(&b)
}

/// The entry starting at `at` in a log's `bytes` (`[len: u32][identity: 7 x u64][payload][seal:
/// 32]`): its identity, its payload's range, then its seal's offset.
fn entry_at(bytes: &[u8], at: usize) -> Option<([u64; 7], (usize, usize, usize))> {
    let len = u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?) as usize;
    let body = at + 4;
    let end = body.checked_add(len).filter(|&e| e <= bytes.len())?;
    if len < 56 + 32 {
        return None;
    }
    let w: [u64; 7] = std::array::from_fn(|i| {
        u64::from_le_bytes(bytes[body + 8 * i..body + 8 * i + 8].try_into().unwrap())
    });
    Some((w, (body + 56, end - 32, end - 32)))
}

impl Shard {
    /// The checked entry of identity `w` in the log: its payload's range, then its seal's offset.
    fn find(&self, w: &[u64; 7]) -> Option<(usize, usize, usize)> {
        let &at = self.index.get(&id_hash(w))?;
        let (found, e) = entry_at(self.log.bytes(), at as usize)?;
        (found == *w).then_some(e)
    }

    /// The summary the log holds for identity `w`.
    fn logged(&self, w: &[u64; 7]) -> Option<Summary> {
        let (start, end, _) = self.find(w)?;
        // Checked when the log was read; past the path's hash.
        decode(self.log.bytes().get(start + 8..end)?)
    }
}

/// The process's view of the record: the key, the directory of the logs, the libraries read.
struct Record {
    dir: Option<PathBuf>,
    key: Option<[u8; 32]>,
    shards: FxHashMap<Vec<u8>, Shard>,
}

/// Where the logs are, or `None` when there are none (no cache directory).
fn logs_dir() -> Option<PathBuf> {
    slean_base::cache_dir("module-summaries")
}

/// The library a module file belongs to, whose log holds its summary: the path up to its last
/// `/lib/lean/` (a package's build output, the toolchain's library), else its directory. An
/// import of `Init` alone reads the toolchain's log only.
/// The key of the log of the IR files of `path`'s library ([`library_of`]): their declarations'
/// hashes ([`IrDecls`]) are kept apart, read only by the lookups that use them ([`lookup_ir`]), so
/// that a process that uses none reads none (a Lean toolchain's took its log from 0.7 to 2.9 MB, and
/// `lean` on an empty file read and hashed all of it: 4 M instructions).
fn ir_library(path: &[u8]) -> Vec<u8> {
    let mut l = library_of(path).to_vec();
    l.extend_from_slice(b"\0ir");
    l
}

/// The declarations recorded for the IR file `path` of identity `id` ([`note_ir`]), if any.
pub fn lookup_ir(path: &[u8], id: &FileId) -> Option<IrDecls> {
    let w = words(id);
    let mut r = record().lock().unwrap();
    r.key?;
    let s = shard(&mut r, &ir_library(path));
    if let Some(k) = s.known.get(&w) {
        return k.ir.clone();
    }
    s.logged(&w)?.ir
}

/// The library a module file's summary is logged with: under a `/lib/lean/` directory, that
/// directory and the module's root (`Init`, `Lean`, `Mathlib`: the first component of its name),
/// else the file's directory. Every `lean` reads its libraries' logs whole (their seals), so a log
/// holds one package's modules: with the whole Lean toolchain in one log (1.9 MB once a Mathlib
/// import had summarized its modules), `lean` on an empty file, which imports `Init` alone, read
/// all of it (3 M instructions more than with `Init`'s).
fn library_of(path: &[u8]) -> &[u8] {
    // Each `/` from the end: the directory up to it, when that ends in `/lib/lean/`.
    let dir = match path.iter().rposition(|&c| c == b'/') {
        Some(i) => &path[..i + 1],
        None => return b"",
    };
    let mut end = dir.len();
    while end > 0 {
        if path[..end].ends_with(b"/lib/lean/") {
            // With the module's root: up to the next `/`, or a top-level file's name up to its
            // first `.` (`Init.olean` and `Init/…` share `Init`'s log).
            let rest = &path[end..];
            let root = rest
                .iter()
                .position(|&c| c == b'/')
                .or_else(|| rest.iter().position(|&c| c == b'.'))
                .unwrap_or(rest.len());
            return &path[..end + root];
        }
        match path[..end - 1].iter().rposition(|&c| c == b'/') {
            Some(i) => end = i + 1,
            None => break,
        }
    }
    dir
}

/// Indexes a log's entries (`[len: u32][identity: 7 x u64][payload][seal: 32]` after the magic):
/// each entry's start by its identity's hash ([`id_hash`]), the last entry of an identity winning;
/// stops at the first malformed entry (a write cut short) or past 4 GiB.
fn index_log(bytes: &[u8]) -> FxHashMap<u64, u32> {
    let mut index = FxHashMap::default();
    if bytes.len() < MAGIC.len() || &bytes[..MAGIC.len()] != MAGIC {
        return index;
    }
    let mut at = MAGIC.len();
    while let Some((w, (_, _, seal_at))) = entry_at(bytes, at) {
        let Ok(start) = u32::try_from(at) else {
            break;
        };
        index.insert(id_hash(&w), start);
        at = seal_at + 32;
    }
    index
}

/// The summary of the entry at `entry` in `bytes`, when its seal is the key's.
fn verified(
    bytes: &[u8],
    entry: (usize, usize, usize),
    w: &[u64; 7],
    key: &[u8; 32],
) -> Option<Summary> {
    let (start, end, seal_at) = entry;
    let payload = bytes.get(start..end)?;
    let stored = bytes.get(seal_at..seal_at + 32)?;
    if seal(key, w, payload)[..] != stored[..] {
        return None;
    }
    decode(payload.get(8..)?)
}

fn record() -> &'static Mutex<Record> {
    static R: OnceLock<Mutex<Record>> = OnceLock::new();
    R.get_or_init(|| {
        let dir = logs_dir();
        let key = dir
            .as_ref()
            .and_then(|_| slean_base::secret_key(KEY_PURPOSE).ok());
        Mutex::new(Record {
            dir,
            key,
            shards: FxHashMap::default(),
        })
    })
}

/// The keyed hash of a log's first bytes, which its `.seal` file holds with their length.
fn prefix_seal(key: &[u8; 32], bytes: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(b"prefix");
    h.update(&VERSION.to_le_bytes());
    h.update(bytes);
    *h.finalize().as_bytes()
}

/// How many of the log's first bytes its seal file vouches for (0 without a valid one).
fn sealed_prefix(seal_file: &std::path::Path, bytes: &[u8], key: &[u8; 32]) -> usize {
    let Ok(s) = std::fs::read(seal_file) else {
        return 0;
    };
    if s.len() != 40 {
        return 0;
    }
    let n = u64::from_le_bytes(s[..8].try_into().unwrap()) as usize;
    match bytes.get(..n) {
        Some(p) if prefix_seal(key, p)[..] == s[8..] => n,
        _ => 0,
    }
}

/// Seals the log's bytes `bytes` (all of its entries checked), through a file renamed into place.
fn write_seal(seal_file: &std::path::Path, bytes: &[u8], key: &[u8; 32]) {
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;
    let mut s = (bytes.len() as u64).to_le_bytes().to_vec();
    s.extend_from_slice(&prefix_seal(key, bytes));
    let tmp = seal_file.with_extension(format!("seal.{}", std::process::id()));
    let mut opts = std::fs::OpenOptions::new();
    opts.create(true).write(true).truncate(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let written = opts.open(&tmp).and_then(|mut f| f.write_all(&s));
    if written.is_err() || std::fs::rename(&tmp, seal_file).is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// The shard of `library`, its log read and checked the first time.
fn shard<'r>(r: &'r mut Record, library: &[u8]) -> &'r mut Shard {
    if r.shards.contains_key(library) {
        return r.shards.get_mut(library).expect("present");
    }
    let (dir, key) = (r.dir.clone(), r.key);
    r.shards.entry(library.to_vec()).or_insert_with(|| {
        let file = dir.filter(|_| key.is_some()).map(|d| {
            let h = blake3::hash(library);
            let name: String = h.as_bytes()[..8]
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            // (spec 017 FR73: what a slean with another number read is read again)
            let number = &slean_base::made::hex()[..8];
            d.join(format!("{name}.v{VERSION}.{number}.log"))
        });
        let opened = file.as_ref().and_then(|f| Log::open(f));
        if let (None, Some(f)) = (&opened, &file) {
            // A first log in this version: the directory's logs of earlier versions are not read again
            // (a version may also change which files share a library, so they go by version).
            if let Some(dir) = f.parent()
                && let Ok(entries) = std::fs::read_dir(dir)
            {
                for e in entries.flatten() {
                    let name = e.file_name();
                    let Some(name) = name.to_str() else { continue };
                    let old = name
                        .split('.')
                        .nth(1)
                        .and_then(|v| v.strip_prefix('v'))
                        .and_then(|v| v.parse::<u32>().ok())
                        .is_some_and(|v| v < VERSION);
                    if old && (name.ends_with(".log") || name.ends_with(".seal")) {
                        let _ = std::fs::remove_file(e.path());
                    }
                }
                // spec 007 FR9: a new library's log brings the directory under its budget, least
                // recently written logs first (perf-snapshot, at olean/db's crate: a small
                // interface addition)
                slean_base::evict_lru(dir, slean_base::lru::module_summaries_budget(), &[]);
            }
        }
        let mut log = opened.unwrap_or(Log::Read(Vec::new()));
        let mut index = index_log(log.bytes());
        if let (Some(f), Some(key)) = (&file, key) {
            let seal_file = f.with_extension("seal");
            let bytes = log.bytes();
            let sealed = sealed_prefix(&seal_file, bytes, &key);
            if sealed < bytes.len() {
                // The entries past the sealed bytes, each by its own seal; the log sealed again
                // when every one is the key's.
                let before = index.len();
                index.retain(|_, &mut at| {
                    entry_at(bytes, at as usize).is_some_and(|(w, e)| {
                        e.0 < sealed || verified(bytes, e, &w, &key).is_some()
                    })
                });
                if index.len() == before && index_log_ends_clean(bytes) {
                    write_seal(&seal_file, bytes, &key);
                }
            }
            if let Some(c) = compacted(f, &seal_file, bytes, &index, &key) {
                index = index_log(&c);
                log = Log::Read(c);
            }
        }
        Shard {
            file,
            log,
            index,
            known: FxHashMap::default(),
            pending: Vec::new(),
        }
    })
}

/// The log at `log` rewritten with each file path's last entry only (its payload's first word),
/// sealed, when most of its entries are older versions of its files' summaries (a library rebuilt
/// in place: each build's files are new identities, and every process read every version): the
/// new bytes, or `None` when it was left as it is. `index`: its checked entries.
fn compacted(
    log: &std::path::Path,
    seal_file: &std::path::Path,
    bytes: &[u8],
    index: &FxHashMap<u64, u32>,
    key: &[u8; 32],
) -> Option<Vec<u8>> {
    let entries = count_entries(bytes);
    let mut last: FxHashMap<u64, usize> = FxHashMap::default();
    for &at in index.values() {
        // the payload's first word: its file path's hash
        let start = at as usize + 4 + 56;
        let h = u64::from_le_bytes(bytes.get(start..start + 8)?.try_into().ok()?);
        let e = last.entry(h).or_insert(start);
        *e = (*e).max(start);
    }
    if entries < 1024 || entries <= 2 * last.len() {
        return None;
    }
    let mut starts: Vec<usize> = last.into_values().collect();
    starts.sort_unstable();
    let mut out = MAGIC.to_vec();
    for start in starts {
        // `[len: u32][identity: 7 x u64][payload][seal]`, the payload starting at `start`.
        let at = start.checked_sub(56 + 4)?;
        let len = u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?) as usize;
        out.extend_from_slice(bytes.get(at..at + 4 + len)?);
    }
    let tmp = log.with_extension(format!("log.{}", std::process::id()));
    std::fs::write(&tmp, &out).ok()?;
    if std::fs::rename(&tmp, log).is_err() {
        let _ = std::fs::remove_file(&tmp);
        return None;
    }
    write_seal(seal_file, &out, key);
    Some(out)
}

/// How many entries a log holds, up to the first malformed one.
fn count_entries(bytes: &[u8]) -> usize {
    let mut n = 0;
    let mut at = MAGIC.len();
    while at + 4 <= bytes.len() {
        let len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        match (at + 4).checked_add(len) {
            Some(e) if e <= bytes.len() && len >= 56 + 32 => at = e,
            _ => break,
        }
        n += 1;
    }
    n
}

/// Whether a log's entries run to its end (no entry cut short or malformed), which a seal may then
/// cover whole.
fn index_log_ends_clean(bytes: &[u8]) -> bool {
    if bytes.len() < MAGIC.len() || &bytes[..MAGIC.len()] != MAGIC {
        return false;
    }
    let mut at = MAGIC.len();
    while at + 4 <= bytes.len() {
        let len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        match (at + 4).checked_add(len) {
            Some(e) if e <= bytes.len() && len >= 56 + 32 => at = e,
            _ => return false,
        }
    }
    at == bytes.len()
}

/// Whether summaries are kept (a directory for the logs and a key to seal them).
pub fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| record().lock().unwrap().key.is_some())
}

/// The summary recorded for the module file `path` of identity `id`, if any.
pub fn lookup(path: &[u8], id: &FileId) -> Option<std::sync::Arc<Summary>> {
    let w = words(id);
    let mut r = record().lock().unwrap();
    r.key?;
    let s = shard(&mut r, library_of(path));
    if let Some(k) = s.known.get(&w) {
        return Some(k.clone());
    }
    s.logged(&w).map(std::sync::Arc::new)
}

/// Whether the summary of the module file `path` is recorded, once its identity tells of every change: its
/// `.olean` parts' are, where they are kept ([`enabled`]). An IR file's imports, which few imports ask for, are
/// read of its data.
pub fn records(path: &[u8]) -> bool {
    let parts = [&b".olean"[..], b".olean.server", b".olean.private"];
    enabled() && parts.iter().any(|x| path.ends_with(x))
}

/// Whether the file `path`, of identity `id`, has a summary recorded: when it was, its identity told of every
/// change from then on, so that it holds what it held then for as long as it has that.
pub fn tells(path: &[u8], id: &FileId) -> bool {
    records(path) && recorded(path, id)
}

/// Whether what is to be recorded of the file `path`, of identity `id`, is ([`lookup`]).
pub fn recorded(path: &[u8], id: &FileId) -> bool {
    if !records(path) {
        return true;
    }
    let w = words(id);
    let mut r = record().lock().unwrap();
    if r.key.is_none() {
        return false;
    }
    let s = shard(&mut r, library_of(path));
    s.known.contains_key(&w) || s.logged(&w).is_some()
}

/// Records `s` as the summary of the module file `path` of identity `id`, written to its library's
/// log by the next [`flush`] (best effort: a summary that cannot be written is made again by the
/// next process); the summary recorded for it.
pub fn note(path: &[u8], id: &FileId, s: Summary) -> std::sync::Arc<Summary> {
    let w = words(id);
    let mut r = record().lock().unwrap();
    let key = r.key;
    let sh = shard(&mut r, library_of(path));
    if let Some(known) = sh.known.get(&w) {
        return known.clone();
    }
    let s = std::sync::Arc::new(s);
    sh.known.insert(w, s.clone());
    let (Some(_), Some(key)) = (sh.file.as_ref(), key) else {
        return s;
    };
    let mut payload = path_hash(path).to_le_bytes().to_vec();
    encode(&s, &mut payload);
    let mut body = Vec::with_capacity(56 + payload.len() + 32);
    for x in &w {
        body.extend_from_slice(&x.to_le_bytes());
    }
    body.extend_from_slice(&payload);
    body.extend_from_slice(&seal(&key, &w, &payload));
    sh.pending
        .extend_from_slice(&(body.len() as u32).to_le_bytes());
    sh.pending.extend_from_slice(&body);
    s
}

/// Records the IR file `path` of identity `id`'s declarations ([`IrDecls`]) in its summary (one
/// without imports when it has none: an IR file's are not read), replacing the summary this process
/// knows; written by the next [`flush`].
pub fn note_ir(path: &[u8], id: &FileId, ir: IrDecls) -> std::sync::Arc<Summary> {
    let w = words(id);
    let mut r = record().lock().unwrap();
    let key = r.key;
    let sh = shard(&mut r, &ir_library(path));
    let mut s = match sh.known.get(&w) {
        Some(k) => (**k).clone(),
        None => sh.logged(&w).unwrap_or_else(|| Summary::new(false, &[])),
    };
    s.ir = Some(ir);
    let s = std::sync::Arc::new(s);
    sh.known.insert(w, s.clone());
    let (Some(_), Some(key)) = (sh.file.as_ref(), key) else {
        return s;
    };
    let mut payload = path_hash(path).to_le_bytes().to_vec();
    encode(&s, &mut payload);
    let mut body = Vec::with_capacity(56 + payload.len() + 32);
    for x in &w {
        body.extend_from_slice(&x.to_le_bytes());
    }
    body.extend_from_slice(&payload);
    body.extend_from_slice(&seal(&key, &w, &payload));
    sh.pending
        .extend_from_slice(&(body.len() as u32).to_le_bytes());
    sh.pending.extend_from_slice(&body);
    s
}

/// Writes the entries [`note`] made to their libraries' logs, one write per log (an import calls
/// it when its walk ends).
pub fn flush() {
    let mut r = record().lock().unwrap();
    for sh in r.shards.values_mut() {
        if sh.pending.is_empty() {
            continue;
        }
        let pending = std::mem::take(&mut sh.pending);
        if let Some(file) = &sh.file {
            let _ = append(file, &pending);
        }
    }
}

/// This process's summary logs in memory (`SLEAN_LOG=import-census`): the bytes read, and the
/// approximate bytes of the indexes and the summaries looked up or made.
pub fn footprint() -> (usize, usize) {
    let r = record().lock().unwrap();
    let mut logs = 0;
    let mut maps = 0;
    for sh in r.shards.values() {
        // a mapped log's pages are the page cache's
        if let Log::Read(v) = &sh.log {
            logs += v.capacity();
        }
        logs += sh.pending.capacity();
        maps += sh.index.capacity() * (8 + 4 + 1) + sh.known.capacity() * (56 + 8 + 1);
    }
    (logs, maps)
}

/// Appends `entry` to the log in one write. A new or oversized log is started afresh, with the
/// magic, as another file renamed into place: a process mapping the old one keeps its bytes
/// ([`Log`]; truncated in place, its pages past the new end would fault).
fn append(path: &std::path::Path, entry: &[u8]) -> std::io::Result<()> {
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir)?;
    }
    let len = std::fs::metadata(path).map(|m| m.len()).unwrap_or(0);
    let fresh = len == 0 || len > LOG_MAX;
    let target = if fresh {
        path.with_extension(format!("log.{}", std::process::id()))
    } else {
        path.to_path_buf()
    };
    let mut opts = std::fs::OpenOptions::new();
    opts.create(true).write(true).append(!fresh).truncate(fresh);
    #[cfg(unix)]
    opts.mode(0o600);
    let mut f = opts.open(&target)?;
    let mut buf = Vec::with_capacity(MAGIC.len() + entry.len());
    if fresh {
        buf.extend_from_slice(MAGIC);
    }
    buf.extend_from_slice(entry);
    f.write_all(&buf)?;
    if fresh && let Err(e) = std::fs::rename(&target, path) {
        let _ = std::fs::remove_file(&target);
        return Err(e);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Summary {
        Summary::new(
            true,
            &[
                Import {
                    module: vec![Component::Str("Init".into())],
                    import_all: false,
                    is_exported: true,
                    is_meta: false,
                },
                Import {
                    module: vec![Component::Str("Mathlib".into()), Component::Num(7)],
                    import_all: true,
                    is_exported: false,
                    is_meta: true,
                },
            ],
        )
    }

    fn log_of(entries: &[([u64; 7], &[u8; 32], &[u8])]) -> Vec<u8> {
        let mut log = MAGIC.to_vec();
        for (w, key, payload) in entries {
            let mut body = Vec::new();
            for x in w {
                body.extend_from_slice(&x.to_le_bytes());
            }
            body.extend_from_slice(payload);
            body.extend_from_slice(&seal(key, w, payload));
            log.extend_from_slice(&(body.len() as u32).to_le_bytes());
            log.extend_from_slice(&body);
        }
        log
    }

    /// spec 017 FR27: a summary reads back as it was written, and an entry whose seal does not
    /// match its identity and payload (another key, a changed byte) is not read.
    #[test]
    fn summaries_read_back_only_under_their_seal() {
        let s = sample();
        let mut payload = Vec::new();
        encode(&s, &mut payload);
        assert_eq!(decode(&payload), Some(s.clone()));
        let names: Vec<Vec<ComponentRef<'_>>> =
            s.imports().map(|i| i.components().collect()).collect();
        assert_eq!(
            names,
            vec![
                vec![ComponentRef::Str("Init")],
                vec![ComponentRef::Str("Mathlib"), ComponentRef::Num(7)]
            ]
        );
        let flags: Vec<(bool, bool, bool)> = s
            .imports()
            .map(|i| (i.import_all, i.is_exported, i.is_meta))
            .collect();
        assert_eq!(flags, vec![(false, true, false), (true, false, true)]);
        assert_eq!(
            decode(&payload[..payload.len() - 1]),
            None,
            "a record cut short"
        );
        let w: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
        let key = [9u8; 32];
        // An entry's payload: its path's hash, then the summary.
        let payload = [path_hash(b"/l/A.olean").to_le_bytes().to_vec(), payload].concat();
        let log = log_of(&[(w, &key, &payload)]);
        let index = index_log(&log);
        let (found, e) = entry_at(&log, index[&id_hash(&w)] as usize).unwrap();
        assert_eq!(found, w);
        assert_eq!(verified(&log, e, &w, &key), Some(s));
        assert_eq!(verified(&log, e, &w, &[8u8; 32]), None, "another key");
        let mut changed = log.clone();
        let n = changed.len();
        changed[n - 40] ^= 1;
        assert_eq!(verified(&changed, e, &w, &key), None, "a changed byte");
    }

    /// spec 017 FR27: a log is indexed by its identities' hashes, and a lookup takes an entry only
    /// for the identity it holds (two identities of one hash: the other one's lookup finds
    /// nothing). A log of the user's own, which no one else may write, is mapped, not read into
    /// the heap; another is read.
    #[cfg(unix)]
    #[test]
    fn a_log_entry_is_found_by_its_identity_alone() {
        let key = [5u8; 32];
        let mut payload = path_hash(b"/l/A.olean").to_le_bytes().to_vec();
        encode(&sample(), &mut payload);
        let (a, b): ([u64; 7], [u64; 7]) = ([1, 2, 3, 4, 5, 6, 7], [7, 6, 5, 4, 3, 2, 1]);
        let dir = std::env::temp_dir().join(format!("slean-summary-find-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("x.v6.log");
        {
            use std::os::unix::fs::OpenOptionsExt as _;
            let mut opts = std::fs::OpenOptions::new();
            opts.create(true).write(true).truncate(true).mode(0o600);
            opts.open(&file)
                .unwrap()
                .write_all(&log_of(&[(a, &key, &payload)]))
                .unwrap();
        }
        let log = Log::open(&file).unwrap();
        assert!(
            matches!(log, Log::Mapped(_)),
            "the user's own log is mapped"
        );
        let mut index = index_log(log.bytes());
        // `b` given `a`'s entry, as a hash collision would
        let at = index[&id_hash(&a)];
        index.insert(id_hash(&b), at);
        let shard = Shard {
            file: None,
            log,
            index,
            known: FxHashMap::default(),
            pending: Vec::new(),
        };
        assert_eq!(shard.logged(&a), Some(sample()));
        assert_eq!(shard.logged(&b), None, "another identity at the entry");
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o622)).unwrap();
        }
        assert!(
            matches!(Log::open(&file), Some(Log::Read(_))),
            "a log others may write is read"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR27: an IR file's declaration hashes read back with its summary.
    #[test]
    fn an_ir_files_declaration_hashes_read_back() {
        let mut s = Summary::new(false, &[]);
        s.ir = Some(IrDecls {
            at: 0x1234_5678,
            hashes: vec![3, 3, 9, u64::MAX].into_boxed_slice(),
        });
        let mut payload = Vec::new();
        encode(&s, &mut payload);
        assert_eq!(decode(&payload), Some(s.clone()));
        assert_eq!(
            decode(&payload[..payload.len() - 1]),
            None,
            "a hash cut short"
        );
        let plain = sample();
        let mut payload = Vec::new();
        encode(&plain, &mut payload);
        assert_eq!(decode(&payload).map(|d| d.ir), Some(None));
    }

    /// spec 017 FR27: a log's seal vouches for the bytes it was written over and no others: bytes
    /// appended after it leave it valid for the first ones, a changed byte voids it.
    #[test]
    fn a_logs_seal_covers_its_first_bytes_only() {
        let dir = std::env::temp_dir().join(format!("slean-summary-seal-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("x.seal");
        let key = [3u8; 32];
        let mut payload = Vec::new();
        encode(&sample(), &mut payload);
        let log = log_of(&[([1, 2, 3, 4, 5, 6, 7], &key, &payload)]);
        assert!(index_log_ends_clean(&log));
        write_seal(&f, &log, &key);
        assert_eq!(sealed_prefix(&f, &log, &key), log.len());
        let mut longer = log.clone();
        longer.extend_from_slice(&log[MAGIC.len()..]);
        assert_eq!(
            sealed_prefix(&f, &longer, &key),
            log.len(),
            "appended bytes"
        );
        let mut changed = log.clone();
        changed[MAGIC.len() + 10] ^= 1;
        assert_eq!(sealed_prefix(&f, &changed, &key), 0, "a changed byte");
        assert_eq!(sealed_prefix(&f, &log, &[4u8; 32]), 0, "another key");
        assert_eq!(
            sealed_prefix(&f, &log[..log.len() - 1], &key),
            0,
            "a shorter log"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR27: a log of mostly older versions of its files' summaries is rewritten with each
    /// path's last entry, sealed; one that is not is left as it is.
    #[test]
    fn a_log_of_old_versions_keeps_each_paths_last() {
        let dir =
            std::env::temp_dir().join(format!("slean-summary-compact-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (log_path, seal_file) = (dir.join("x.v4.log"), dir.join("x.v4.seal"));
        let key = [7u8; 32];
        let mut body = Vec::new();
        encode(&sample(), &mut body);
        let payload = |p: &[u8]| [path_hash(p).to_le_bytes().to_vec(), body.clone()].concat();
        // 1,000 versions of one file, then 100 other files.
        let a = payload(b"/l/A.olean");
        let others: Vec<Vec<u8>> = (0..100)
            .map(|i| payload(format!("/l/B{i}.olean").as_bytes()))
            .collect();
        let mut entries: Vec<([u64; 7], &[u8; 32], &[u8])> = (0..1000u64)
            .map(|i| ([i, 1, 2, 3, 4, 5, 6], &key, a.as_slice()))
            .collect();
        entries.extend(
            others
                .iter()
                .enumerate()
                .map(|(i, p)| ([5000 + i as u64, 1, 2, 3, 4, 5, 6], &key, p.as_slice())),
        );
        let log = log_of(&entries);
        std::fs::write(&log_path, &log).unwrap();
        let index = index_log(&log);
        let out = compacted(&log_path, &seal_file, &log, &index, &key).expect("compacted");
        assert_eq!(count_entries(&out), 101);
        let kept = index_log(&out);
        assert!(
            kept.contains_key(&id_hash(&[999, 1, 2, 3, 4, 5, 6])),
            "the file's last version kept"
        );
        assert!(!kept.contains_key(&id_hash(&[998, 1, 2, 3, 4, 5, 6])));
        assert_eq!(std::fs::read(&log_path).unwrap(), out);
        assert_eq!(sealed_prefix(&seal_file, &out, &key), out.len(), "sealed");
        assert!(
            compacted(&log_path, &seal_file, &out, &kept, &key).is_none(),
            "nothing to drop"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR27: a module file's summary is in its library's log: the path up to its last
    /// `/lib/lean/` (a package's build output, the toolchain's), else its directory.
    #[test]
    fn a_module_files_library_is_its_lib_lean_directory() {
        assert_eq!(library_of(b"Foo.olean"), b"");
        assert_eq!(
            library_of(b"/p/.lake/build/lib/lean/Mathlib/Data/Nat.olean"),
            b"/p/.lake/build/lib/lean/Mathlib"
        );
        assert_eq!(
            library_of(b"/tc/lib/lean/Init/Prelude.olean"),
            b"/tc/lib/lean/Init"
        );
        assert_eq!(library_of(b"/tc/lib/lean/Init.olean"), b"/tc/lib/lean/Init");
        assert_eq!(
            library_of(b"/tc/lib/lean/Lean/Elab.olean.server"),
            b"/tc/lib/lean/Lean"
        );
        assert_eq!(library_of(b"/tmp/x/Foo.olean"), b"/tmp/x/");
    }
}
