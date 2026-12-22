//! spec 043 FR13: a run's reads of the state its imports hold, whatever frame is current (none, a
//! command's, a task's): what a later `lake build` checks against what its imports' rebuild
//! changed (spec 043 FR14's import delta), to keep the module's outputs instead of elaborating it
//! again.
//!
//! The frames' recordings (spec 031 FR88) leave out every read of an imported constant (within
//! one file the imports never change) and every read made outside a command; this sink, kept per
//! session (spec 044 FR3: a Lake worker builds modules at once as sessions of one process), takes
//! both. A thread first checks a read against the reads it already sank for the bound session,
//! so that a constant read a million times costs one thread-local lookup after the first.

use crate::{ConstPart, Fp, Read};
use rustc_hash::FxHashSet;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// What a run read of its imports' state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportReads {
    /// The reads: imported constants by name and part, extensions (whole, by key), and the
    /// iterations and indexes recorded as such.
    pub reads: FxHashSet<Read>,
    /// Why the run's outputs may depend on what no read records (a process, the clock, an
    /// environment variable, commands a snapshot gave back): such a module is always elaborated
    /// again.
    pub poisoned: Option<String>,
    /// The files and directories the run read through I/O, with the digest of what it saw
    /// ([`content_fp`]): a later build relies on the reads only while each still has it.
    pub files: BTreeMap<String, Option<Fp>>,
}

/// What a run sees of the path `p`: a file's bytes, a directory's entry names, `None` for
/// nothing there.
pub fn content_fp(p: &std::path::Path) -> Option<Fp> {
    let meta = std::fs::metadata(p).ok()?;
    if meta.is_dir() {
        let mut names: Vec<Vec<u8>> = std::fs::read_dir(p)
            .ok()?
            .flatten()
            .map(|e| e.file_name().as_encoded_bytes().to_vec())
            .collect();
        names.sort();
        let mut b = b"dir\0".to_vec();
        for n in names {
            b.extend_from_slice(&n);
            b.push(0);
        }
        Some(crate::fp_bytes(&b))
    } else {
        let mut b = b"file\0".to_vec();
        b.extend_from_slice(&std::fs::read(p).ok()?);
        Some(crate::fp_bytes(&b))
    }
}

/// The bound session's run read the file or directory `path` through I/O: its content as the
/// run sees it is kept with the reads (once per path).
pub fn record_file(path: &[u8]) {
    if !on() {
        return;
    }
    let Ok(s) = std::str::from_utf8(path) else {
        poison("it read a path that is not UTF-8 through I/O");
        return;
    };
    let known = SINK.with(|r| r.as_ref().is_some_and(|r| r.files.contains_key(s)));
    if known {
        return;
    }
    let fp = content_fp(std::path::Path::new(s));
    SINK.with(|r| {
        if let Some(r) = r.as_mut() {
            r.files.entry(s.to_string()).or_insert(fp);
        }
    });
}

/// [`ImportReads`] as a check across files reads them (spec 043 FR15): what of them an import's
/// delta may conflict with, without the reads themselves. A read no import's change can conflict
/// with (an option, the name generator, the type class cache, the text and positions) is left
/// out, the files read through I/O are kept by what was seen of them, and the keyed reads (a
/// constant's part, an extension's key, a constant realized for another) are a [`KeySet`] of
/// their hashes: what a check asks of them may answer a read was made that was not (a module then
/// elaborated again), never the reverse. Dec 21: a full `lake build` of Mathlib kept 19.4 GB of
/// reads, 2.2 MB a module at 33 bytes a read; as a [`KeySet`], an estimated 1.7 GB.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadsList {
    /// How many reads were sunk.
    pub n_reads: u64,
    pub poisoned: Option<String>,
    pub files: Vec<(String, Option<Fp>)>,
    /// The last part of every constant read, when the run read them all ([`Read::Consts`]).
    pub consts: Option<ConstPart>,
    /// Whether a read every check conflicts with was made ([`Read::Global`], [`Read::Volatile`],
    /// which poison the reads too).
    pub always: bool,
    /// The extensions read, by fingerprint, each with how ([`EXT_WHOLE`], [`EXT_KEYED`],
    /// [`EXT_INDEX`]).
    pub exts: Vec<(Fp, u8)>,
    /// The keyed reads, by [`const_key`], [`ext_key`] and [`realized_key`].
    pub keys: KeySet,
}

/// [`ReadsList::exts`]: the extension's state read whole ([`Read::Ext`]).
pub const EXT_WHOLE: u8 = 1;
/// [`ReadsList::exts`]: a key of the extension read ([`Read::ExtKey`]).
pub const EXT_KEYED: u8 = 2;
/// [`ReadsList::exts`]: the extension read as a discrimination tree ([`Read::Index`],
/// [`Read::IndexAll`]).
pub const EXT_INDEX: u8 = 4;

/// The hash of a key of a [`KeySet`]: its kind and its fields (fingerprints, uniform already),
/// mixed.
fn key_hash(kind: u64, a: Fp, b: Fp) -> u64 {
    let mut x = kind.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    for f in [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64] {
        x = (x ^ f).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29);
    }
    // splitmix64's finalizer
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// The [`KeySet`] key of a read of `part` of the constant `name`.
pub fn const_key(name: Fp, part: ConstPart) -> u64 {
    key_hash(1, name, part as u128)
}

/// The [`KeySet`] key of a read of the key `key` of the extension `ext`.
pub fn ext_key(ext: Fp, key: Fp) -> u64 {
    key_hash(2, ext, key)
}

/// The [`KeySet`] key of a read of a constant realized for the constant `for_const`.
pub fn realized_key(for_const: Fp) -> u64 {
    key_hash(3, for_const, 0)
}

/// The bits of a [`KeySet`] key below its quotient: a test of a key it does not hold answers yes
/// with probability 2^-KEY_BITS.
const KEY_BITS: u32 = 20;

/// A set of 64-bit hashes as Golomb-Rice codes (a Golomb-coded set): each hash taken to
/// `[0, n·2^KEY_BITS)` for its `n` hashes, the values sorted, each gap from the previous written
/// as its quotient by `2^KEY_BITS` in unary and its remainder in `KEY_BITS` bits, about
/// `KEY_BITS + 1.5` bits a hash. A test answers yes for every hash it was given, and for another
/// with probability about 2^-KEY_BITS.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KeySet {
    /// The values, sorted.
    values: Vec<u64>,
    /// The range they were taken to.
    range: u64,
}

impl KeySet {
    /// The set of the hashes `hashes`.
    pub fn new(hashes: impl IntoIterator<Item = u64>) -> KeySet {
        let hashes: Vec<u64> = hashes.into_iter().collect();
        let range = (hashes.len() as u64).saturating_mul(1 << KEY_BITS);
        let mut values: Vec<u64> = hashes.iter().map(|&h| reduce(h, range)).collect();
        values.sort_unstable();
        KeySet { values, range }
    }

    /// Whether the set may hold `h` (always when it was given it).
    pub fn contains(&self, h: u64) -> bool {
        self.range != 0 && self.values.binary_search(&reduce(h, self.range)).is_ok()
    }

    /// How many hashes it was given.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether it was given none.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The set as bytes: its number of values (`u64`), then the codes' bits, least significant
    /// first.
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.values.len() as u64).to_le_bytes());
        let mut w = BitWriter::default();
        let mut prev = 0u64;
        for &v in &self.values {
            let d = v - prev;
            prev = v;
            let mut q = d >> KEY_BITS;
            while q >= 32 {
                w.put(u32::MAX as u64, 32);
                q -= 32;
            }
            // q ones, then a zero
            w.put((1u64 << q) - 1, q as u32 + 1);
            w.put(d & ((1 << KEY_BITS) - 1), KEY_BITS);
        }
        let bytes = w.finish();
        out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        out.extend_from_slice(&bytes);
    }

    /// The set [`KeySet::encode`] wrote at the start of `input`, which it then moves past.
    fn decode(input: &mut &[u8]) -> Option<KeySet> {
        let (n, rest) = input.split_first_chunk::<8>()?;
        let n = u64::from_le_bytes(*n);
        let (len, rest) = rest.split_first_chunk::<8>()?;
        let len = usize::try_from(u64::from_le_bytes(*len)).ok()?;
        let (bits, rest) = rest.split_at_checked(len)?;
        *input = rest;
        let mut r = BitReader { bytes: bits, at: 0 };
        // each value takes at least KEY_BITS + 1 bits
        if n.checked_mul(u64::from(KEY_BITS) + 1)? > (len as u64) * 8 {
            return None;
        }
        let range = n.checked_mul(1 << KEY_BITS)?;
        let mut values = Vec::with_capacity(n as usize);
        let mut prev = 0u64;
        for _ in 0..n {
            let mut q = 0u64;
            while r.bit()? {
                q += 1;
            }
            let rem = r.bits(KEY_BITS)?;
            let v = prev.checked_add((q << KEY_BITS) | rem)?;
            if v >= range {
                return None;
            }
            values.push(v);
            prev = v;
        }
        Some(KeySet { values, range })
    }
}

/// `h` taken to `[0, range)`, uniformly.
fn reduce(h: u64, range: u64) -> u64 {
    ((u128::from(h) * u128::from(range)) >> 64) as u64
}

/// Bits written least significant first.
#[derive(Default)]
struct BitWriter {
    out: Vec<u8>,
    acc: u64,
    n: u32,
}

impl BitWriter {
    /// The low `bits` bits of `v` (`bits` at most 33).
    fn put(&mut self, v: u64, bits: u32) {
        let v = if bits == 64 {
            v
        } else {
            v & ((1u64 << bits) - 1)
        };
        self.acc |= v << self.n;
        let total = self.n + bits;
        if total >= 64 {
            self.out.extend_from_slice(&self.acc.to_le_bytes());
            self.acc = if self.n == 0 { 0 } else { v >> (64 - self.n) };
            self.n = total - 64;
        } else {
            self.n = total;
        }
    }

    fn finish(mut self) -> Vec<u8> {
        let bytes = self.n.div_ceil(8) as usize;
        self.out.extend_from_slice(&self.acc.to_le_bytes()[..bytes]);
        self.out
    }
}

/// Bits read least significant first.
struct BitReader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl BitReader<'_> {
    fn bit(&mut self) -> Option<bool> {
        let b = *self.bytes.get(self.at / 8)?;
        let v = (b >> (self.at % 8)) & 1 == 1;
        self.at += 1;
        Some(v)
    }

    fn bits(&mut self, n: u32) -> Option<u64> {
        let mut v = 0u64;
        for i in 0..n {
            if self.bit()? {
                v |= 1 << i;
            }
        }
        Some(v)
    }
}

impl ReadsList {
    /// What of the reads `reads` a check across files reads (spec 043 FR15).
    pub fn of(
        reads: impl IntoIterator<Item = Read>,
        poisoned: Option<String>,
        files: Vec<(String, Option<Fp>)>,
    ) -> ReadsList {
        let mut list = ReadsList {
            poisoned,
            files,
            ..ReadsList::default()
        };
        let mut exts: std::collections::BTreeMap<Fp, u8> = std::collections::BTreeMap::new();
        let mut keys = Vec::new();
        for r in reads {
            list.n_reads += 1;
            match r {
                Read::Const { name, part } => keys.push(const_key(name, part)),
                Read::Consts { part } => list.consts = list.consts.max(Some(part)),
                Read::Ext { ext } => *exts.entry(ext).or_default() |= EXT_WHOLE,
                Read::ExtKey { ext, key } => {
                    *exts.entry(ext).or_default() |= EXT_KEYED;
                    keys.push(ext_key(ext, key));
                }
                Read::Index { index, .. } | Read::IndexAll { index, .. } => {
                    *exts.entry(index).or_default() |= EXT_INDEX
                }
                Read::Realized { for_const, .. } => keys.push(realized_key(for_const)),
                Read::Global { .. } | Read::Volatile => list.always = true,
                // No import's change conflicts with them (the text, positions, options, name
                // generator and type class cache are compared directly; files by content).
                Read::Option { .. }
                | Read::FreshIdBase
                | Read::IoEnv { .. }
                | Read::TcCache { .. }
                | Read::Source
                | Read::Position
                | Read::IoFile { .. } => {}
            }
        }
        list.exts = exts.into_iter().collect();
        list.keys = KeySet::new(keys);
        list
    }

    /// The first read the reads may have made that an import's delta conflicts with (spec 043
    /// FR15): the delta's changed constants (each with the first of its parts that changed),
    /// whether a constant was added or removed, how each extension changed (`None`: it did not;
    /// `Some(None)`: at any key; else at those keys), and whether an extension's whole readers
    /// look only at what follows their command (Lean's `declRangeExt`). It is asked from the
    /// delta's side, as a read of what changed: every read that conflicts is found (a key set
    /// holds every key it was given), and a read the run did not make about once in 2^20
    /// ([`KeySet`]), its module then elaborated again.
    pub fn conflict(
        &self,
        consts: impl IntoIterator<Item = (Fp, ConstPart)> + Clone,
        const_set: bool,
        ext_change: impl Fn(Fp) -> Option<Option<Vec<Fp>>>,
        positional: impl Fn(Fp) -> bool,
    ) -> Option<Read> {
        if self.always {
            return Some(Read::Volatile);
        }
        if let Some(part) = self.consts
            && (const_set || consts.clone().into_iter().any(|(_, first)| part >= first))
        {
            return Some(Read::Consts { part });
        }
        for &(ext, how) in &self.exts {
            match ext_change(ext) {
                None => {}
                Some(None) => return Some(Read::Ext { ext }),
                Some(Some(keys)) => {
                    if how & EXT_WHOLE != 0 && !positional(ext) {
                        return Some(Read::Ext { ext });
                    }
                    if how & EXT_INDEX != 0 {
                        return Some(Read::IndexAll {
                            index: ext,
                            path: 0,
                        });
                    }
                    if how & EXT_KEYED != 0
                        && let Some(&key) =
                            keys.iter().find(|&&k| self.keys.contains(ext_key(ext, k)))
                    {
                        return Some(Read::ExtKey { ext, key });
                    }
                }
            }
        }
        for (name, first) in consts {
            for part in [
                ConstPart::Exists,
                ConstPart::Kind,
                ConstPart::Interface,
                ConstPart::Body,
            ] {
                if part >= first && self.keys.contains(const_key(name, part)) {
                    return Some(Read::Const { name, part });
                }
            }
            if self.keys.contains(realized_key(name)) {
                return Some(Read::Realized {
                    for_const: name,
                    name: 0,
                });
            }
        }
        None
    }

    /// How the extension `ext` was read ([`EXT_WHOLE`], [`EXT_KEYED`], [`EXT_INDEX`]; 0 for not).
    pub fn ext_reads(&self, ext: Fp) -> u8 {
        self.exts
            .binary_search_by_key(&ext, |e| e.0)
            .map_or(0, |i| self.exts[i].1)
    }

    /// The reads as bytes ([`MAGIC`]): the poison reason (its length and its UTF-8 bytes, 0 for
    /// none), the number of reads, the flags (bit 0 [`ReadsList::always`], the others
    /// [`ReadsList::consts`]: 0 for none, else the part and one), the extensions (their number, then each one's fingerprint and how
    /// it was read), the [`KeySet`], then the files.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 + self.exts.len() * 17 + self.keys.len() * 3);
        out.extend_from_slice(MAGIC);
        let why = self.poisoned.as_deref().unwrap_or("");
        out.extend_from_slice(&(why.len() as u32).to_le_bytes());
        out.extend_from_slice(why.as_bytes());
        out.extend_from_slice(&self.n_reads.to_le_bytes());
        out.push(u8::from(self.always) | (self.consts.map_or(0, |p| p as u8 + 1) << 1));
        out.extend_from_slice(&(self.exts.len() as u32).to_le_bytes());
        for (e, how) in &self.exts {
            out.extend_from_slice(&e.to_le_bytes());
            out.push(*how);
        }
        self.keys.encode(&mut out);
        out.extend_from_slice(&(self.files.len() as u64).to_le_bytes());
        for (p, fp) in &self.files {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            out.extend_from_slice(p.as_bytes());
            match fp {
                Some(f) => {
                    out.push(1);
                    out.extend_from_slice(&f.to_le_bytes());
                }
                None => out.push(0),
            }
        }
        out
    }

    /// The reads [`ReadsList::encode`] wrote, `None` for bytes it did not write.
    pub fn decode(bytes: &[u8]) -> Option<ReadsList> {
        let rest = bytes.strip_prefix(MAGIC.as_slice())?;
        let (len, rest) = rest.split_first_chunk::<4>()?;
        let len = u32::from_le_bytes(*len) as usize;
        let (why, rest) = rest.split_at_checked(len)?;
        let why = std::str::from_utf8(why).ok()?;
        let (n_reads, rest) = rest.split_first_chunk::<8>()?;
        let (&flags, rest) = rest.split_first()?;
        let (n, mut rest) = rest.split_first_chunk::<4>()?;
        let n = u32::from_le_bytes(*n);
        let mut exts = Vec::new();
        for _ in 0..n {
            let (e, r) = rest.split_first_chunk::<16>()?;
            let (&how, r) = r.split_first()?;
            exts.push((u128::from_le_bytes(*e), how));
            rest = r;
        }
        let keys = KeySet::decode(&mut rest)?;
        let (n, mut rest) = rest.split_first_chunk::<8>()?;
        let n = u64::from_le_bytes(*n);
        let mut files = Vec::new();
        for _ in 0..n {
            let (len, r) = rest.split_first_chunk::<4>()?;
            let len = u32::from_le_bytes(*len) as usize;
            let (p, r) = r.split_at_checked(len)?;
            let p = std::str::from_utf8(p).ok()?.to_string();
            let (tag, r) = r.split_first()?;
            let (fp, r) = match tag {
                1 => {
                    let (f, r) = r.split_first_chunk::<16>()?;
                    (Some(u128::from_le_bytes(*f)), r)
                }
                _ => (None, r),
            };
            files.push((p, fp));
            rest = r;
        }
        rest.is_empty().then_some(ReadsList {
            n_reads: u64::from_le_bytes(*n_reads),
            poisoned: (!why.is_empty()).then(|| why.to_string()),
            files,
            consts: match flags >> 1 {
                0 => None,
                p => Some(ConstPart::of(u128::from(p) - 1)?),
            },
            always: flags & 1 != 0,
            exts,
            keys,
        })
    }
}

/// The sessions sinking their reads (a relaxed load decides when none does).
static SINKING: AtomicUsize = AtomicUsize::new(0);

/// Moves whenever a session starts sinking: the threads' filters ([`SEEN`]) start over.
static GENERATION: AtomicU64 = AtomicU64::new(1);

/// The bound session's reads, while it sinks them (`None` otherwise).
static SINK: crate::PerSession<Option<ImportReads>> = crate::PerSession::new();

thread_local! {
    /// This thread's reads already sunk: (bound session, generation, reads).
    static SEEN: RefCell<(u64, u64, FxHashSet<Read>)> =
        RefCell::new((0, 0, FxHashSet::default()));
}

/// Starts sinking the bound session's reads of imported state (the process's outside any
/// session), from nothing.
pub fn start() {
    let was = SINK.with(|s| s.replace(ImportReads::default()).is_some());
    if !was {
        SINKING.fetch_add(1, Ordering::SeqCst);
    }
    GENERATION.fetch_add(1, Ordering::SeqCst);
}

/// Stops sinking the bound session's reads and returns them (`None` when it did not sink).
pub fn take() -> Option<ImportReads> {
    let r = SINK.with(|s| s.take());
    if r.is_some() {
        SINKING.fetch_sub(1, Ordering::SeqCst);
        GENERATION.fetch_add(1, Ordering::SeqCst);
    }
    r
}

/// Whether some session sinks its reads (one relaxed load).
#[inline]
pub(crate) fn sinking() -> bool {
    SINKING.load(Ordering::Relaxed) != 0
}

/// Whether some session sinks its reads, and this thread records at all (not under
/// [`crate::unrecorded`]): callers check it before computing a read's key.
#[inline]
pub fn on() -> bool {
    sinking() && crate::not_suppressed()
}

/// Sinks `read` for the bound session, when it sinks.
#[inline]
pub fn sink(read: Read) {
    if on() {
        sink_slow(read);
    }
}

#[cold]
fn sink_slow(read: Read) {
    let sid = slean_rt_core::session::bound_session_id();
    let generation = GENERATION.load(Ordering::Relaxed);
    let new = SEEN.with(|s| {
        let mut s = s.borrow_mut();
        if s.0 != sid || s.1 != generation {
            s.0 = sid;
            s.1 = generation;
            s.2.clear();
        }
        s.2.insert(read)
    });
    if !new {
        return;
    }
    SINK.with(|s| {
        if let Some(r) = s.as_mut() {
            if let Some(why) = poison_reason(&read)
                && r.poisoned.is_none()
            {
                r.poisoned = Some(why.to_string());
            }
            r.reads.insert(read);
        }
    });
}

/// The bound session's reads so far, when it sinks: what an import it made read, for a session
/// that takes the import as its own (spec 044 FR17's bases, [`merge`]).
pub fn snapshot() -> Option<ImportReads> {
    SINK.with(|s| s.clone())
}

/// spec 043 FR13: the reads another session made of an import the bound session takes as its own
/// ([`snapshot`]), sunk as the bound session's: they are what its environment depends on, though
/// it did not make them. `None` (the maker did not sink) poisons the bound session's reads.
pub fn merge(made: Option<&ImportReads>) {
    SINK.with(|s| {
        let Some(r) = s.as_mut() else {
            return;
        };
        let Some(m) = made else {
            if r.poisoned.is_none() {
                r.poisoned = Some("took an import another run made without its reads".into());
            }
            return;
        };
        r.reads.extend(m.reads.iter().copied());
        for (p, fp) in &m.files {
            r.files.entry(p.clone()).or_insert(*fp);
        }
        if r.poisoned.is_none() {
            r.poisoned = m.poisoned.clone();
        }
    });
}

/// Marks the bound session's reads poisoned: its outputs depend on `why`, which no read records.
pub fn poison(why: &str) {
    SINK.with(|s| {
        if let Some(r) = s.as_mut()
            && r.poisoned.is_none()
        {
            r.poisoned = Some(why.to_string());
        }
    });
}

/// A read of `part` of the imported constant `name` (spec 043 FR13): sunk only, never recorded in
/// a frame (within one file imported constants never change).
#[inline]
pub fn record_imported(name: Fp, part: ConstPart) {
    sink(Read::Const { name, part });
}

/// Why a read leaves the run's outputs to what no read records, if it does.
pub fn poison_reason(read: &Read) -> Option<&'static str> {
    match read {
        // Kept by content instead ([`record_file`]).
        Read::IoFile { .. } => None,
        Read::IoEnv { .. } => Some("it read an environment variable"),
        Read::Volatile => Some("it spawned a process or read the clock"),
        Read::Global { .. } => Some("it read a global reference another command wrote"),
        _ => None,
    }
}

/// The file's magic and its version.
const MAGIC: &[u8; 8] = b"SLNIRD04";

impl ImportReads {
    /// The reads as bytes, as a check across files reads them ([`ReadsList::encode`]): the same
    /// reads give the same bytes.
    pub fn encode(&self) -> Vec<u8> {
        self.list().encode()
    }

    /// What of the reads a check across files reads ([`ReadsList::of`]).
    pub fn list(&self) -> ReadsList {
        ReadsList::of(
            self.reads.iter().copied(),
            self.poisoned.clone(),
            self.files.iter().map(|(p, f)| (p.clone(), *f)).collect(),
        )
    }

    /// The reads [`ImportReads::encode`] wrote, `None` for bytes it did not write.
    pub fn decode_list(bytes: &[u8]) -> Option<ReadsList> {
        ReadsList::decode(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR13: a session's reads of imported state are sunk once each, whatever frame is
    /// current (none here), a poisoning read marks them, and they encode and decode as they were.
    #[test]
    fn import_reads_are_sunk_once_and_round_trip() {
        start();
        // Every read of the run is one reader's, outside a command too ([`crate::reader`]).
        assert_ne!(crate::reader(), 0);
        assert_eq!(crate::reader(), crate::reader());
        record_imported(7, ConstPart::Interface);
        record_imported(7, ConstPart::Interface);
        record_imported(7, ConstPart::Body);
        sink(Read::Ext { ext: 9 });
        crate::unrecorded(|| sink(Read::Ext { ext: 10 }));
        sink(Read::IoFile { path: 3 });
        let dir = std::env::temp_dir().join(format!("slean-record-ir-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("f.txt");
        std::fs::write(&file, "one").unwrap();
        record_file(file.to_string_lossy().as_bytes());
        record_file(dir.join("absent").to_string_lossy().as_bytes());
        sink(Read::Volatile);
        let r = take().expect("the session sank");
        assert!(take().is_none());
        assert_eq!(r.reads.len(), 5);
        assert!(r.reads.contains(&Read::Const {
            name: 7,
            part: ConstPart::Body
        }));
        assert!(!r.reads.contains(&Read::Ext { ext: 10 }));
        assert_eq!(
            r.poisoned.as_deref(),
            Some("it spawned a process or read the clock"),
            "a file read is kept by content, a process poisons"
        );
        assert_eq!(r.files.len(), 2);
        assert_eq!(
            r.files.get(file.to_string_lossy().as_ref()),
            Some(&content_fp(&file))
        );
        std::fs::write(&file, "two").unwrap();
        assert_ne!(
            r.files.get(file.to_string_lossy().as_ref()),
            Some(&content_fp(&file))
        );
        let _ = std::fs::remove_dir_all(&dir);
        let bytes = r.encode();
        let list = ImportReads::decode_list(&bytes).expect("a list");
        assert_eq!(list, r.list());
        assert_eq!(list.n_reads, 5);
        assert!(list.keys.contains(const_key(7, ConstPart::Interface)));
        assert!(list.keys.contains(const_key(7, ConstPart::Body)));
        assert_eq!(list.ext_reads(9), EXT_WHOLE);
        assert_eq!(list.ext_reads(10), 0);
        assert!(list.always, "a process read conflicts with every check");
        assert_eq!(list.files.len(), r.files.len());
        assert_eq!(ImportReads::decode_list(&bytes[..bytes.len() - 1]), None);
        // Not sinking: nothing is kept.
        sink(Read::Ext { ext: 11 });
        assert!(take().is_none());
    }

    /// spec 043 FR15: a key set holds every hash it was given, encoded and decoded, and answers
    /// yes for a hash it was not given about once in 2^20 (positive control: an empty set holds
    /// none); a read keeps its kind in its key.
    #[test]
    fn key_sets_hold_their_keys_and_few_others() {
        let mut x = 0x1234_5678_9abc_def0u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let given: Vec<u64> = (0..100_000).map(|_| next()).collect();
        let set = KeySet::new(given.iter().copied());
        let mut bytes = Vec::new();
        set.encode(&mut bytes);
        assert!(
            bytes.len() < given.len() * 3,
            "about 21.5 bits a key: {} bytes",
            bytes.len()
        );
        let mut rest = bytes.as_slice();
        let back = KeySet::decode(&mut rest).expect("decodes");
        assert!(rest.is_empty());
        assert_eq!(back, set);
        assert!(given.iter().all(|&h| back.contains(h)));
        let others = (0..1_000_000).filter(|_| back.contains(next())).count();
        assert!(others <= 10, "{others} false positives in 1,000,000");
        let empty = KeySet::new([]);
        assert!(!empty.contains(given[0]));
        let mut b = Vec::new();
        empty.encode(&mut b);
        assert_eq!(KeySet::decode(&mut b.as_slice()), Some(empty));
        assert!(KeySet::decode(&mut &bytes[..bytes.len() - 1]).is_none());
        assert_ne!(const_key(5, ConstPart::Kind), const_key(5, ConstPart::Body));
        assert_ne!(ext_key(5, 6), ext_key(6, 5));
        assert_ne!(realized_key(5), const_key(5, ConstPart::Exists));
    }
}
