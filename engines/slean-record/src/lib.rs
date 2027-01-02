//! Read recording: every query runs in a frame, every read of
//! shared state made while a frame is current is recorded with a fingerprint of what it saw, and
//! a cached result is valid when every recorded read still has its recorded fingerprint
//! (a verifying trace).
//!
//! Recording is per thread: a frame is current on the thread that runs its query, and runtime
//! tasks install their spawning frame (or a frame of their own) with [`with_frame`]. When no frame
//! is current, [`record`] is one thread-local load and a branch.
//!
//! Debugging: `SLEAN_DEBUG=record-names` keeps names for fingerprints (shown in the `record` log,
//! `SLEAN_LOG=record=<file>`), `SLEAN_DEBUG=record-frameless` prints writes made outside frames.

use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{self, Name, Part};
use slean_base::sync::{Arc, Mutex};
use slean_rt_core::task_context::TaskContextHooks;
use std::cell::RefCell;
use std::collections::HashMap;

/// A 128-bit fingerprint (BLAKE3-128 for anything persisted or shared).
pub type Fp = u128;

/// The fingerprint of the `Name` with these parts, the first one first (BLAKE3-128, tag `N`: 0 anonymous; 1 `str`: prefix, string; 2 `num`:
/// prefix, number as a `u64`; 3 `num` from 2^64 on: prefix, count of limbs, limbs): the key every keyed read and write of a
/// declaration uses.
pub fn name_parts_fp(parts: &[Part<'_>]) -> Fp {
    // The anonymous name's fingerprint, the root of every name's.
    static ROOT: slean_base::sync::OnceLock<Fp> = slean_base::sync::OnceLock::new();
    let mut fp = *ROOT.get_or_init(|| fp_bytes(b"N\0"));
    let mut b = Vec::with_capacity(64);
    for p in parts {
        b.clear();
        match p {
            Part::Str(_) | Part::NoText(_) => {
                let s = p.as_bytes().unwrap_or_default();
                b.extend_from_slice(b"N\x01");
                b.extend_from_slice(&fp.to_le_bytes());
                b.extend_from_slice(&(s.len() as u64).to_le_bytes());
                b.extend_from_slice(s);
            }
            Part::Num(v) => {
                b.extend_from_slice(b"N\x02");
                b.extend_from_slice(&fp.to_le_bytes());
                b.extend_from_slice(&v.to_le_bytes());
            }
            Part::Big(text) => {
                // (one below zero is another number, and so is one that Lean never makes so: it has all its limbs, or fewer digits than any that Lean has)
                let (below_zero, limbs) = slean_base::names::object_of(text);
                b.extend_from_slice(if below_zero { b"N\x04" } else { b"N\x03" });
                b.extend_from_slice(&fp.to_le_bytes());
                b.extend_from_slice(&(limbs.len() as u64).to_le_bytes());
                limbs
                    .iter()
                    .for_each(|l| b.extend_from_slice(&l.to_le_bytes()));
            }
        }
        fp = fp_bytes(&b);
    }
    if hints_enabled() {
        hint(fp, names::text(parts, true));
    }
    fp
}

/// That of the name whose parts have the fingerprint `fp` and whose object holds `hash`, another one than these parts make ([`Name::holding`]): another name to Lean.
pub fn name_fp_holding(fp: Fp, hash: u64) -> Fp {
    fp_bytes(&[&b"N\x05"[..], &fp.to_le_bytes(), &hash.to_le_bytes()].concat())
}

/// Keyed recording over lean-types handles, for ports on the safe API.
#[cfg(feature = "keyed")]
#[forbid(unsafe_code)]
pub mod keyed;

/// spec 043 FR19: what commands do with reference cells they did not make.
pub mod cells;

/// BLAKE3-128 of `bytes`: the first 16 bytes of the BLAKE3 hash, little-endian.
pub fn fp_bytes(bytes: &[u8]) -> Fp {
    u128::from_le_bytes(slean_base::hash::digest(bytes)[..16].try_into().unwrap())
}

/// XXH3-128 of `bytes`: the digest of what recording compares inside one process (entries,
/// state diffs, versions; lean-obj's `Walk::in_memory`), or a run's with those of the snapshot it loads (`--incr-load`, spec 043). Two values of
/// one XXH3 digest can be made by whoever looks for them: it decides between two versions of one file alone,
/// whose elaboration runs whatever code its imports have anyway (spec 031 FR90). Names, inputs and syntax keep
/// [`fp_bytes`] (BLAKE3). XXH3 rather than SIMD BLAKE3 for these short inputs:
/// 98 against 514 instructions:u for 48 bytes, 781 against 6,197 for 1 KiB (BLAKE3's SIMD needs
/// several 1 KiB chunks), and 2.6x faster over a whole object graph (lean-obj's `fast_digest`).
pub fn mem_fp(bytes: &[u8]) -> Fp {
    xxhash_rust::xxh3::xxh3_128(bytes)
}

/// The fingerprint recorded for something that does not exist (a negative lookup).
pub const ABSENT: Fp = 0;

/// Which part of a constant a read looked at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum ConstPart {
    Exists = 0,
    Kind = 1,
    Interface = 2,
    Body = 3,
}

impl ConstPart {
    /// The part numbered `p` (`part as u128`), if one is.
    fn of(p: u128) -> Option<ConstPart> {
        Some(match p {
            0 => ConstPart::Exists,
            1 => ConstPart::Kind,
            2 => ConstPart::Interface,
            3 => ConstPart::Body,
            _ => return None,
        })
    }
}

/// What a read looked at. Keys are content fingerprints (of names, key sequences, paths), never
/// process-local ids, so that a recording can be validated in another process or machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Read {
    /// A constant, by name.
    Const { name: Fp, part: ConstPart },
    /// Every constant, each up to its `part`: an iteration over them, or their map given to code
    /// whose own lookups in it nothing records ([`record_consts`]).
    Consts { part: ConstPart },
    /// A whole environment extension's state.
    Ext { ext: Fp },
    /// One key of an extension with keyed access.
    ExtKey { ext: Fp, key: Fp },
    /// [`Read::Const`], asked of the branch alone that asks. A proof is made on a branch of its own, and what it adds there (lemmas, what was
    /// worked out for another constant, extensions' entries) the commands below don't have on theirs, though the kernel's environment has it.
    OwnConst { name: Fp, part: ConstPart },
    /// [`Read::Ext`] of that branch.
    OwnExt { ext: Fp },
    /// [`Read::ExtKey`] of that branch.
    OwnExtKey { ext: Fp, key: Fp },
    /// [`Read::Branch`] of a constant that the asking branch has itself.
    OwnBranch { ext: Fp, of: Fp },
    /// A constant that the kernel asked for, and that the branch hasn't itself that it checks something for ([`for_a_branch`]).
    Checked { name: Fp, part: ConstPart },
    /// A whole extension's state as the constant `of` left it on the branch that it was made on: Lean keeps the states there with the
    /// constant.
    Branch { ext: Fp, of: Fp },
    /// One step of a discrimination-tree lookup: the child `key` of the node at `path`.
    Index { index: Fp, path: Fp, key: Fp },
    /// A wildcard step that visits every child of the node at `path`.
    IndexAll { index: Fp, path: Fp },
    /// An option, by name.
    Option { name: Fp },
    /// What's kept with a constant of the file for what is worked out of it later (`enableRealizationsForConst`): whether anything can be,
    /// in which environment and under which options.
    Realized { for_const: Fp },
    /// A lookup in a cache that outlives a command (hit or miss).
    TcCache { key: Fp },
    /// The source text outside the command's own text.
    Source,
    /// A line of the file as a number: the one that the command stands on, which it wrote into what it leaves (`panic!`'s), or
    /// one that a program's code asked for. Its columns stay.
    Position,
    /// The byte in the file that something stands at, as a program's code reads it out of a syntax.
    Byte,
    /// The command made a `sorry` that knows its lines (`mkLabeledSorry`), of an error's term too: what the command leaves
    /// names them. A message does only where its text says so.
    Label,
    /// The number that the command's fresh names begin with: one of them showed ([`numbers_from`]).
    FreshIdBase,
    /// How far the file's own counter of auxiliary declarations (`auxDeclNGen`) was at the command's start: the command has a name of it.
    AuxNames,
    /// The info trees that the command made, in what its linters did: nobody has those of a command that's given back out of a module's file.
    InfoTrees,
    /// What the stateful linters of the command before left for this one's.
    LinterStates,
    /// The environment's own fields, by loads of a program's own: as whoever makes another environment of it by himself has to, of which no journal of it has a step then.
    Whole,
    /// A file read through I/O.
    IoFile { path: Fp },
    /// An environment variable.
    IoEnv { name: Fp },
    /// A reference cell the command did not make, by its address, with how often it had been
    /// written ([`cells`]).
    Global { ref_id: u64 },
    /// Time, randomness, processes, network: never matches, so the result is never reused.
    Volatile,
}

/// The reads of one query, in the order they happened, deduplicated by key (the first
/// fingerprint wins, as in Lean's `recordExtGenAccess`), without the reads of state the query
/// wrote itself.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Recording {
    pub reads: Vec<(Read, Fp)>,
    /// The state the query wrote, in the order of the first write to each.
    pub writes: Vec<Read>,
    /// The constants the query added, by name fingerprint ([`const_added`]).
    pub added: Vec<Fp>,
    /// The entries the query added to persistent extensions ([`write_ext_entry`]), in order:
    /// (extension, entry fingerprint).
    pub entries: Vec<(Fp, Fp)>,
    /// The extensions the query wrote other than by adding entries (their versions then come
    /// from the query's inputs).
    pub opaque: Vec<Fp>,
    /// The keys the query wrote in map-like extensions ([`write_ext_key`]), in order:
    /// (extension, key, value fingerprint).
    pub key_writes: Vec<(Fp, Fp, Fp)>,
    /// The extensions the query wrote other than key by key (any write but [`write_ext_key`]):
    /// their key-by-key readers depend on these too ([`record_ext_key`]).
    pub whole: Vec<Fp>,
    /// The number of its frame ([`reader`]), 0 for another process's ([`cells::moved`]).
    pub frame: u64,
    /// Those of the runs of its command that it goes on from ([`goes_on`]), whose reads and writes are in it.
    pub earlier: Vec<u64>,
    /// What [`names_begin`] was told in all of these, and in its own.
    pub names: Names,
    /// What the command's linters read and wrote, where that is apart from what it did itself
    /// ([`begin_linters`]).
    pub linters: Option<Arc<Linted>>,
}

/// With which objects the names of a command begin, by which its elaborator knows them. They say nothing of what the command read.
#[derive(Clone, Default)]
pub struct Names(pub Vec<Held>);

impl PartialEq for Names {
    fn eq(&self, _: &Names) -> bool {
        true
    }
}

impl Eq for Names {}

impl std::fmt::Debug for Names {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Names")
    }
}

/// spec 043 FR21: the recording of a command's linters, which run as a task of their own once the command is
/// elaborated, and so can run again without it.
#[derive(Clone, Debug)]
pub struct Linted {
    pub rec: Recording,
    /// What [`begin_linters`] was given, to begin them again with.
    pub from: Arc<dyn std::any::Any + Send + Sync>,
    /// Whether they read or wrote a reference cell of the command's own, which it makes anew when it is
    /// elaborated again.
    pub in_its_cells: bool,
    /// What each of them read and wrote, by its name, where that was asked for ([`one_linter`]).
    pub each: Vec<(Name, Recording)>,
}

impl PartialEq for Linted {
    fn eq(&self, other: &Linted) -> bool {
        self.rec == other.rec && self.in_its_cells == other.in_its_cells && self.each == other.each
    }
}

impl Eq for Linted {}

impl Read {
    /// A canonical serialization of the key (a tag byte, then the fields, little-endian), for
    /// fingerprints over recordings.
    pub fn key_bytes(&self, out: &mut Vec<u8>) {
        let mut put = |tag: u8, fields: &[u128]| {
            out.push(tag);
            for f in fields {
                out.extend_from_slice(&f.to_le_bytes());
            }
        };
        match *self {
            Read::Const { name, part } => put(0, &[name, part as u128]),
            Read::Consts { part } => put(1, &[part as u128]),
            Read::Ext { ext } => put(2, &[ext]),
            Read::ExtKey { ext, key } => put(3, &[ext, key]),
            Read::Index { index, path, key } => put(4, &[index, path, key]),
            Read::IndexAll { index, path } => put(5, &[index, path]),
            Read::Option { name } => put(6, &[name]),
            Read::Realized { for_const } => put(7, &[for_const]),
            Read::TcCache { key } => put(8, &[key]),
            Read::Source => put(9, &[]),
            Read::Position => put(10, &[]),
            Read::FreshIdBase => put(11, &[]),
            Read::IoFile { path } => put(12, &[path]),
            Read::IoEnv { name } => put(13, &[name]),
            Read::Global { ref_id } => put(14, &[ref_id as u128]),
            Read::Volatile => put(15, &[]),
            Read::Byte => put(16, &[]),
            Read::Label => put(17, &[]),
            Read::Branch { ext, of } => put(18, &[ext, of]),
            Read::OwnConst { name, part } => put(19, &[name, part as u128]),
            Read::OwnExt { ext } => put(20, &[ext]),
            Read::OwnExtKey { ext, key } => put(21, &[ext, key]),
            Read::Checked { name, part } => put(22, &[name, part as u128]),
            Read::OwnBranch { ext, of } => put(23, &[ext, of]),
            Read::AuxNames => put(24, &[]),
            Read::InfoTrees => put(25, &[]),
            Read::LinterStates => put(27, &[]),
            Read::Whole => put(26, &[]),
        }
    }
}

impl Read {
    /// The read [`Read::key_bytes`] wrote at the start of `input`, which it then moves past.
    pub fn from_key_bytes(input: &mut &[u8]) -> Option<Read> {
        let (&tag, rest) = input.split_first()?;
        *input = rest;
        let mut field = || -> Option<u128> {
            let (b, rest) = input.split_first_chunk::<16>()?;
            *input = rest;
            Some(u128::from_le_bytes(*b))
        };
        Some(match tag {
            0 => Read::Const {
                name: field()?,
                part: ConstPart::of(field()?)?,
            },
            1 => Read::Consts {
                part: ConstPart::of(field()?)?,
            },
            2 => Read::Ext { ext: field()? },
            3 => Read::ExtKey {
                ext: field()?,
                key: field()?,
            },
            4 => Read::Index {
                index: field()?,
                path: field()?,
                key: field()?,
            },
            5 => Read::IndexAll {
                index: field()?,
                path: field()?,
            },
            6 => Read::Option { name: field()? },
            7 => Read::Realized {
                for_const: field()?,
            },
            8 => Read::TcCache { key: field()? },
            9 => Read::Source,
            10 => Read::Position,
            11 => Read::FreshIdBase,
            12 => Read::IoFile { path: field()? },
            13 => Read::IoEnv { name: field()? },
            14 => Read::Global {
                ref_id: u64::try_from(field()?).ok()?,
            },
            15 => Read::Volatile,
            16 => Read::Byte,
            17 => Read::Label,
            18 => Read::Branch {
                ext: field()?,
                of: field()?,
            },
            19 => Read::OwnConst {
                name: field()?,
                part: ConstPart::of(field()?)?,
            },
            20 => Read::OwnExt { ext: field()? },
            21 => Read::OwnExtKey {
                ext: field()?,
                key: field()?,
            },
            22 => Read::Checked {
                name: field()?,
                part: ConstPart::of(field()?)?,
            },
            23 => Read::OwnBranch {
                ext: field()?,
                of: field()?,
            },
            24 => Read::AuxNames,
            25 => Read::InfoTrees,
            27 => Read::LinterStates,
            26 => Read::Whole,
            _ => return None,
        })
    }
}

impl Recording {
    /// spec 043 FR4: the recording as bytes, which [`Recording::decode`] reads back (a run with
    /// `--incr-save` stores every command's beside its snapshot): each list's length (`u32`,
    /// little-endian), then its items, reads and writes as [`Read::key_bytes`] writes them,
    /// fingerprints as 16 little-endian bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        if self.linters.is_some() {
            return Recording::of_all(self.parts()).encode(out);
        }
        let len = |out: &mut Vec<u8>, n: usize| {
            out.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes())
        };
        let fp = |out: &mut Vec<u8>, f: Fp| out.extend_from_slice(&f.to_le_bytes());
        len(out, self.reads.len());
        for (r, f) in &self.reads {
            r.key_bytes(out);
            fp(out, *f);
        }
        len(out, self.writes.len());
        for r in &self.writes {
            r.key_bytes(out);
        }
        len(out, self.added.len());
        for f in &self.added {
            fp(out, *f);
        }
        len(out, self.entries.len());
        for (a, b) in &self.entries {
            fp(out, *a);
            fp(out, *b);
        }
        len(out, self.opaque.len());
        for f in &self.opaque {
            fp(out, *f);
        }
        len(out, self.key_writes.len());
        for (a, b, c) in &self.key_writes {
            fp(out, *a);
            fp(out, *b);
            fp(out, *c);
        }
        len(out, self.whole.len());
        for f in &self.whole {
            fp(out, *f);
        }
    }

    /// The recording [`Recording::encode`] wrote at the start of `input`, which it then moves
    /// past; `None` for bytes it did not write.
    pub fn decode(input: &mut &[u8]) -> Option<Recording> {
        fn len(input: &mut &[u8]) -> Option<usize> {
            let (b, rest) = input.split_first_chunk::<4>()?;
            *input = rest;
            usize::try_from(u32::from_le_bytes(*b)).ok()
        }
        fn fp(input: &mut &[u8]) -> Option<Fp> {
            let (b, rest) = input.split_first_chunk::<16>()?;
            *input = rest;
            Some(u128::from_le_bytes(*b))
        }
        let mut r = Recording::default();
        for _ in 0..len(input)? {
            let read = Read::from_key_bytes(input)?;
            r.reads.push((read, fp(input)?));
        }
        for _ in 0..len(input)? {
            r.writes.push(Read::from_key_bytes(input)?);
        }
        for _ in 0..len(input)? {
            r.added.push(fp(input)?);
        }
        for _ in 0..len(input)? {
            r.entries.push((fp(input)?, fp(input)?));
        }
        for _ in 0..len(input)? {
            r.opaque.push(fp(input)?);
        }
        for _ in 0..len(input)? {
            r.key_writes.push((fp(input)?, fp(input)?, fp(input)?));
        }
        for _ in 0..len(input)? {
            r.whole.push(fp(input)?);
        }
        Some(r)
    }

    /// The recording's parts: what the command did itself, then what its linters did where that is apart.
    pub fn parts(&self) -> impl Iterator<Item = &Recording> {
        std::iter::once(self).chain(self.linters.iter().map(|l| &l.rec))
    }

    /// What `parts` read and wrote, as one.
    pub fn of_all<'a>(parts: impl Iterator<Item = &'a Recording>) -> Recording {
        let mut all = Recording::default();
        for r in parts {
            all.reads.extend_from_slice(&r.reads);
            all.writes.extend_from_slice(&r.writes);
            all.added.extend_from_slice(&r.added);
            all.entries.extend_from_slice(&r.entries);
            all.opaque.extend_from_slice(&r.opaque);
            all.key_writes.extend_from_slice(&r.key_writes);
            all.whole.extend_from_slice(&r.whole);
        }
        all
    }

    /// That of a run which goes on from another one of its command, with what that one did, `before`: each read and each write once. (Of a cell that was written in between they saw different things, and that's a read for
    /// each. The linters are its own alone: they run again.)
    fn behind(self, before: &Recording) -> Recording {
        let own = Recording {
            linters: None,
            ..self.clone()
        };
        let mut all = Recording::of_all([before, &own].into_iter());
        let (mut read, mut written) = (FxHashSet::default(), FxHashSet::default());
        all.reads.retain(|(r, fp)| {
            let times = matches!(r, Read::Global { .. }).then_some(*fp);
            read.insert((*r, times))
        });
        all.writes.retain(|w| written.insert(*w));
        Recording {
            frame: self.frame,
            earlier: self.earlier,
            names: self.names,
            linters: self.linters,
            ..all
        }
    }

    /// Whether the recording forbids reuse (that of the linters apart: [`Recording::parts`]).
    pub fn is_volatile(&self) -> bool {
        self.reads.iter().any(|(r, _)| *r == Read::Volatile)
    }

    /// Validates the recording against the current state: the first read whose fingerprint
    /// differs, if any. Reads are checked in order, so the check stops early, and a read is
    /// only evaluated if every read before it matched (later reads may only make sense then).
    pub fn first_mismatch(&self, source: &dyn ReadSource) -> Option<(Read, Fp, Option<Fp>)> {
        for &(r, fp) in &self.reads {
            if r == Read::Volatile {
                return Some((r, fp, None));
            }
            let now = source.fingerprint(&r);
            if now != Some(fp) {
                return Some((r, fp, now));
            }
        }
        None
    }

    pub fn is_valid(&self, source: &dyn ReadSource) -> bool {
        self.first_mismatch(source).is_none()
    }
}

/// Whoever owns the data answers reads during validation (the frontend for local state,
/// the importer for imported state, the kernel for check results). `None` means the read cannot be
/// evaluated, which never matches.
pub trait ReadSource {
    fn fingerprint(&self, read: &Read) -> Option<Fp>;
}

/// A read's marks in a frame ([`FrameState::marks`]): it was recorded; the frame wrote the cell that it reads, or made it
/// ([`cells::shared`]); or it changed the extension, or a key of one, where it still sees what was there before: that's what it
/// made its own of, and what it finds again once it takes that back.
const SEEN: u8 = 1;
const WRITTEN: u8 = 2;
const OWN: u8 = 4;
const CHANGED: u8 = 8;

/// An extension's marks in a frame ([`FrameState::ext_marks`]): in its opaque writes, in its whole
/// writes.
const OPAQUE: u8 = 1;
const WHOLE: u8 = 2;

struct FrameState {
    reads: Vec<(Read, Fp)>,
    /// Each read the frame recorded ([`SEEN`]) or whose state it wrote ([`WRITTEN`]): one table
    /// (keys are fingerprints already, so a multiply-and-rotate hash), one lookup a read.
    marks: FxHashMap<Read, u8>,
    writes: Vec<Read>,
    added: Vec<Fp>,
    entries: Vec<(Fp, Fp)>,
    opaque: Vec<Fp>,
    key_writes: Vec<(Fp, Fp, Fp)>,
    whole: Vec<Fp>,
    /// Which of [`FrameState::opaque`] and [`FrameState::whole`] hold each extension: a write
    /// adds one once without scanning them (a section's commands write a hundred extensions).
    ext_marks: FxHashMap<Fp, u8>,
    /// The thread that opened the frame (`None`: a frame of tasks alone).
    #[cfg(feature = "keyed")]
    thread: Option<std::thread::ThreadId>,
    /// The frame of the command's linters and what they begin with, once [`begin_linters`] made it.
    linters: Option<(Frame, Arc<dyn std::any::Any + Send + Sync>)>,
    /// In the frame of a command's linters, the numbers of the command's, and of those of the runs that it goes on from.
    lints: Option<Arc<[u64]>>,
    /// [`Linted::in_its_cells`].
    in_its_cells: bool,
    /// In that frame, those of its linters that are recorded one by one ([`one_linter`]).
    each: Vec<(Name, Frame)>,
    /// Where its command stands, and the file's map, held ([`stands_at`]).
    stands: Option<(Stands, Held)>,
    /// The values that it was given while work on them still ran ([`given`]).
    given: Vec<Arc<Noted>>,
    /// Held once more by all that a task of a program's own has of the frame, until that ends ([`Frame::waits_for_a_program`]).
    own_tasks: Arc<()>,
    /// How many have the frame only to ask what's in it ([`AtRest`]).
    at_rest: usize,
    /// The run of its command that it may go on from ([`begins`]), and the one that it does ([`goes_on`]).
    offered: Option<Past>,
    past: Option<Past>,
    /// [`Recording::earlier`].
    earlier: Vec<u64>,
    names: Names,
}

/// A recording frame, with its number and the works in progress whose reads are noted beside it, the outermost first; while the
/// kernel works for a branch, that one ([`for_a_branch`]); and the numbers that its command's fresh names have.
/// Cloning shares the frame, also across threads (for tasks spawned inside the query, which the runtime makes current on
/// their worker thread).
#[derive(Clone)]
pub struct Frame(
    Arc<Mutex<FrameState>>,
    u64,
    Vec<Work>,
    Option<Branch>,
    Arc<Numbers>,
    /// [`FrameState::own_tasks`], in the hands of such a task and of what it does.
    Option<Arc<()>>,
);

/// Whether a branch of the environment has a constant itself, which it's given as its owner names it.
pub type Branch = Arc<dyn Fn(&dyn std::any::Any) -> bool + Send + Sync>;

/// spec 043 FR38: which numbers a command's fresh names have: `first` or a higher one ([`numbers_from`]); [`UNKNOWN`] if nobody said it.
struct Numbers {
    first: std::sync::atomic::AtomicU64,
    /// The same where somebody has to look for one that shows, [`UNKNOWN`] once it's noted ([`numbers_looked_for`]).
    looked_for: std::sync::atomic::AtomicU64,
    /// How many objects were looked at for that ([`numbers_looked_at`]).
    looked_at: std::sync::atomic::AtomicU64,
}

const UNKNOWN: u64 = u64::MAX;

/// How many objects are looked at for one command (some 20 ms of work): with more it counts as one of whose names a number shows.
const MOST_LOOKED_AT: u64 = 1 << 20;

impl Numbers {
    fn from(first: u64) -> Arc<Numbers> {
        Arc::new(Numbers {
            first: first.into(),
            looked_for: first.into(),
            looked_at: 0.into(),
        })
    }

    fn first(&self) -> u64 {
        self.first.load(std::sync::atomic::Ordering::Relaxed)
    }
}

/// Work on a value that other commands are given too ([`noting`]), while something of it runs.
#[derive(Clone)]
struct Work {
    noted: Arc<Noted>,
    /// Who reads now ([`reader`]).
    number: u64,
    _running: Arc<()>,
}

/// What a value that commands share was made of ([`noting`]): all that its work read, with what it saw, what its command
/// had read or written before as well.
pub struct Noted {
    reads: Mutex<std::collections::BTreeMap<Read, Fp>>,
    /// The values that the work was given while work on them still ran: what that read is a part of this too.
    given: Mutex<Vec<Arc<Noted>>>,
    /// [`Work::_running`], gone with the last of the work.
    running: std::sync::Weak<()>,
}

impl Noted {
    /// What a command made that had read what `rec` says.
    pub fn of(rec: &Recording) -> Arc<Noted> {
        Arc::new(Noted {
            reads: Mutex::new(rec.reads.iter().copied().collect()),
            given: Mutex::default(),
            running: std::sync::Weak::new(),
        })
    }

    /// Whether a task of the work may still read.
    fn runs(&self) -> bool {
        self.running.strong_count() > 0
    }

    fn reads(&self) -> std::collections::BTreeMap<Read, Fp> {
        self.reads.lock().unwrap().clone()
    }

    /// Whether the work read something that no edit tells of, or was given a value made of that.
    pub fn is_volatile(self: &Arc<Self>) -> bool {
        let all = with_theirs(std::slice::from_ref(self));
        all.iter()
            .any(|of| of.reads().contains_key(&Read::Volatile))
    }
}

/// `given`, with what these were given in turn.
fn with_theirs(given: &[Arc<Noted>]) -> Vec<Arc<Noted>> {
    let mut all = given.to_vec();
    let mut next = 0;
    while let Some(of) = all.get(next).cloned() {
        for more in of.given.lock().unwrap().iter() {
            if !all.iter().any(|known| Arc::ptr_eq(known, more)) {
                all.push(more.clone());
            }
        }
        next += 1;
    }
    all
}

thread_local! {
    static CURRENT: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
}

impl FrameState {
    /// How many have the frame and only ask what's in it. (A frame of linters is its command's alone, which does nothing else with it.)
    fn only_ask(&self) -> usize {
        self.at_rest.max(1)
    }

    /// Adds `ext` to the frame's opaque and whole writes (`bits`), each once, in order.
    fn mark_ext(&mut self, ext: Fp, bits: u8) {
        let m = self.ext_marks.entry(ext).or_insert(0);
        let new = bits & !*m;
        *m |= bits;
        if new & OPAQUE != 0 {
            self.opaque.push(ext);
        }
        if new & WHOLE != 0 {
            self.whole.push(ext);
        }
    }

    /// Whether recording `read` does nothing: the frame did before, or its state is the frame's own.
    fn knows(&self, read: &Read) -> bool {
        self.marks.get(read).is_some_and(|m| m & !CHANGED != 0)
    }

    /// Reads `read`, which saw `fp`, unless the frame [`knows`](FrameState::knows) it.
    fn read(&mut self, read: Read, fp: impl FnOnce() -> Fp) {
        let m = self.marks.entry(read).or_insert(0);
        if *m & !CHANGED == 0 {
            *m |= SEEN;
            self.reads.push((read, fp()));
        }
    }

    /// Reads what work that still ran when the frame was given its value has read by now.
    fn read_given(&mut self) {
        for (read, fp) in with_theirs(&self.given).iter().flat_map(|of| of.reads()) {
            self.read(read, || current_fp(&read).unwrap_or(fp));
        }
    }

    /// Marks the cell that `read` reads written by the frame, the first time as one of its writes.
    fn mark_written(&mut self, read: Read) {
        self.mark_write(read, WRITTEN);
    }

    /// Marks what `read` reads, an extension's state or a key in it, changed by the frame ([`CHANGED`]).
    fn mark_changed(&mut self, read: Read) {
        self.mark_write(read, CHANGED);
    }

    fn mark_write(&mut self, read: Read, how: u8) {
        let m = self.marks.entry(read).or_insert(0);
        if *m & (WRITTEN | CHANGED) == 0 {
            self.writes.push(read);
        }
        *m |= how;
    }
}

/// The number of the next frame.
static NEXT_FRAME: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

/// A number that no other frame has, nor any other work ([`Work::number`]).
fn new_number() -> u64 {
    NEXT_FRAME.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// The number of the last frame or work of the process.
pub(crate) fn frames_made() -> u64 {
    NEXT_FRAME.load(std::sync::atomic::Ordering::Relaxed) - 1
}

impl Frame {
    fn new() -> Frame {
        Frame::numbered(UNKNOWN)
    }

    /// A new one, whose command's fresh names have the number `first` or a higher one ([`Numbers`]).
    fn numbered(first: u64) -> Frame {
        let state = FrameState {
            reads: Vec::new(),
            marks: FxHashMap::default(),
            writes: Vec::new(),
            added: Vec::new(),
            entries: Vec::new(),
            opaque: Vec::new(),
            key_writes: Vec::new(),
            whole: Vec::new(),
            ext_marks: FxHashMap::default(),
            #[cfg(feature = "keyed")]
            thread: Some(std::thread::current().id()),
            linters: None,
            lints: None,
            in_its_cells: false,
            each: Vec::new(),
            stands: None,
            given: Vec::new(),
            own_tasks: Arc::new(()),
            at_rest: 0,
            offered: None,
            past: None,
            earlier: Vec::new(),
            names: Names::default(),
        };
        let state = Arc::new(Mutex::new(state));
        let numbers = Numbers::from(first);
        Frame(state, new_number(), Vec::new(), None, numbers, None)
    }

    /// A new one for a part of what the current frame's command does.
    fn of_a_part() -> Frame {
        Frame::numbered(current_frame().map_or(UNKNOWN, |f| f.4.first()))
    }

    /// The frame of a command recorded before as `rec` (its linters aside), under the number it had.
    fn again(rec: &Recording) -> Frame {
        let frame = Frame::new();
        let mut st = frame.0.lock().unwrap();
        for &(read, _) in &rec.reads {
            st.marks.insert(read, SEEN);
        }
        for &w in &rec.writes {
            match w {
                Read::Ext { .. } | Read::ExtKey { .. } => st.mark_changed(w),
                _ => st.mark_written(w),
            }
        }
        rec.opaque.iter().for_each(|e| st.mark_ext(*e, OPAQUE));
        rec.whole.iter().for_each(|e| st.mark_ext(*e, WHOLE));
        st.reads.clone_from(&rec.reads);
        st.added.clone_from(&rec.added);
        st.entries.clone_from(&rec.entries);
        st.key_writes.clone_from(&rec.key_writes);
        st.earlier.clone_from(&rec.earlier);
        st.names.clone_from(&rec.names);
        drop(st);
        Frame(frame.0, rec.frame, Vec::new(), None, frame.4, None)
    }

    /// Whether nothing can record into the frame any more, nor into its linters'.
    fn settled(&self) -> bool {
        self.is_through() && {
            let st = self.0.lock().unwrap();
            let linters = st.linters.as_ref();
            linters.is_none_or(|(l, _)| l.settled()) && st.each.iter().all(|(_, l)| l.settled())
        }
    }

    /// The same of this frame alone: whoever has it only asks.
    fn is_through(&self) -> bool {
        let st = self.0.lock().unwrap();
        Arc::strong_count(&self.0) == st.only_ask()
            && !with_theirs(&st.given).iter().any(|of| of.runs())
    }

    /// Whether a task of a program's own still has it, or one of its linters' frames, and nothing else does that ends by itself: a kernel check, or a linter.
    fn waits_for_a_program(&self) -> bool {
        self.held_by_programs().is_some_and(|n| n > 0)
    }

    /// How many hold it, and its linters' frames, for tasks of a program's own. None if anybody else does.
    fn held_by_programs(&self) -> Option<usize> {
        let st = self.0.lock().unwrap();
        let all = Arc::strong_count(&self.0);
        let own = Arc::strong_count(&st.own_tasks) - 1;
        if all != st.only_ask() + own || with_theirs(&st.given).iter().any(|of| of.runs()) {
            return None;
        }
        let linters = st.linters.iter().map(|(l, _)| l);
        let theirs = linters.chain(st.each.iter().map(|(_, l)| l));
        theirs.fold(Some(own), |n, l| Some(n? + l.held_by_programs()?))
    }

    /// What its command did by now, in this run and in those that it goes on from.
    fn into_recording(self) -> Recording {
        let (is_all, mut all) = self.with_earlier();
        // (nobody waits for those, and nobody knows what they still ask for)
        if !is_all && !all.is_volatile() {
            all.reads.push((Read::Volatile, 0));
        }
        all
    }

    /// The same, and whether that's all of what the earlier ones did.
    fn with_earlier(&self) -> (bool, Recording) {
        let own = self.itself();
        let mut st = self.0.lock().unwrap();
        match st.past.as_mut().map(Past::known) {
            None => (true, own),
            Some((is_all, before)) => (is_all, own.behind(&before)),
        }
    }

    /// What was recorded into this frame, and into its linters'.
    fn itself(&self) -> Recording {
        let mut st = self.0.lock().unwrap();
        st.read_given();
        Recording {
            reads: st.reads.clone(),
            writes: st.writes.clone(),
            added: st.added.clone(),
            entries: st.entries.clone(),
            opaque: st.opaque.clone(),
            key_writes: st.key_writes.clone(),
            whole: st.whole.clone(),
            frame: self.1,
            earlier: st.earlier.clone(),
            names: st.names.clone(),
            linters: st.linters.as_ref().map(|(l, from)| {
                let (mut in_its_cells, each) = {
                    let st = l.0.lock().unwrap();
                    (st.in_its_cells, st.each.clone())
                };
                let each = each.into_iter().map(|(name, l)| {
                    in_its_cells |= l.0.lock().unwrap().in_its_cells;
                    (name, l.into_recording())
                });
                let each: Vec<_> = each.collect();
                let own = l.clone().into_recording();
                let rec = match each.is_empty() {
                    true => own,
                    false => Recording {
                        frame: own.frame,
                        ..Recording::of_all(std::iter::once(&own).chain(each.iter().map(|e| &e.1)))
                    },
                };
                Arc::new(Linted {
                    rec,
                    from: from.clone(),
                    in_its_cells,
                    each,
                })
            }),
        }
    }
}

/// Whether a frame is current on this thread: callers check it before computing a read's key
/// and fingerprint, so that recording costs one thread-local load and a branch when it is off.
#[inline]
pub fn active() -> bool {
    CURRENT.with(|c| !c.borrow().is_empty()) && SUPPRESSED.with(|s| s.get() == 0)
}

/// Whose reads are recorded now: the number of the current frame, 0 outside any (a relaxed load in a
/// process that records nothing). What a memo that outlives a command computed from reads it answers
/// to the reader that made them only: another would have the answer, and not the reads in its
/// recording (spec 031 FR88).
#[inline]
pub fn reader() -> u64 {
    if !RECORDING.load(std::sync::atomic::Ordering::Relaxed) || !not_suppressed() {
        return 0;
    }
    let number = |f: &Frame| f.2.last().map_or(f.1, |work| work.number);
    CURRENT.with(|c| c.borrow().last().map_or(0, number))
}

/// Whether this thread records at all (not under [`unrecorded`]).
#[inline]
fn not_suppressed() -> bool {
    SUPPRESSED.with(|s| s.get() == 0)
}

/// Runs `f` in a new frame and returns its result with what it read. Frames nest: the reads of
/// an inner query belong to the inner frame only; the outer query records the inner query's
/// result instead (as a read of that query's output, by the engine).
pub fn recording<T>(f: impl FnOnce() -> T) -> (T, Recording) {
    let frame = Frame::of_a_part();
    let r = with_frame(frame.clone(), f);
    (r, frame.into_recording())
}

/// Makes `frame` current on this thread while `f` runs (for runtime tasks).
pub fn with_frame<T>(frame: Frame, f: impl FnOnce() -> T) -> T {
    RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
    CURRENT.with(|c| c.borrow_mut().push(frame));
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            CURRENT.with(|c| {
                c.borrow_mut().pop();
            });
        }
    }
    let _pop = Pop;
    f()
}

/// `f`, in which the kernel checks something for the branch `of`: what it asks for and that branch has itself counts as asked of the branch
/// ([`record_checked`]). (`None` where nothing is recorded.)
pub fn for_a_branch<T>(of: Option<Branch>, f: impl FnOnce() -> T) -> T {
    match current_frame().filter(|_| of.is_some()) {
        Some(frame) => with_frame(Frame(frame.0, frame.1, frame.2, of, frame.4, frame.5), f),
        None => f(),
    }
}

/// The frame current on this thread, if any (for runtime tasks to inherit).
pub fn current_frame() -> Option<Frame> {
    CURRENT.with(|c| c.borrow().last().cloned())
}

/// spec 044 FR3: a table each session keeps of its own (the bound session's, the process's outside
/// any session), dropped with the session: concurrent sessions of one process each record their
/// own file (two `--incr-load` runs at once mixed their commands' recordings and wrote wrong
/// `.ilean` files).
struct PerSession<T: Default + Send + 'static>(slean_rt_core::session::SessionLocal<Mutex<T>>);

impl<T: Default + Send + 'static> PerSession<T> {
    const fn new() -> Self {
        PerSession(slean_rt_core::session::SessionLocal::new())
    }

    /// `f` on the bound session's table, or the process's.
    fn with<R>(&'static self, f: impl FnOnce(&mut T) -> R) -> R {
        self.0
            .with(|m| f(&mut m.lock().unwrap_or_else(|e| e.into_inner())))
    }
}

/// Whether commands are collected for a resident checker ([`collect_commands`]), by session.
static COLLECTING: slean_rt_core::session::SessionLocal<std::sync::atomic::AtomicBool> =
    slean_rt_core::session::SessionLocal::new();

/// The commands collected since the last [`take_collected`], by session.
static COLLECTED: PerSession<Vec<CollectedCommand>> = PerSession::new();

/// A command whose frame was collected (spec 031 FR99): where it starts, its syntax's
/// fingerprint, and its frame, which the tasks it spawned may still record into until they end; or
/// one given back from an earlier version ([`CollectedCommand::given`]), with its recording.
pub struct CollectedCommand {
    /// The command's byte position in the file.
    pub pos: u64,
    /// The fingerprint of the command's syntax.
    pub syntax: Fp,
    reads: CommandReads,
    /// The command's syntax itself, held ([`CollectedCommand::is_for`]).
    stx: StxKeep,
}

enum CommandReads {
    Frame(AtRest),
    Given(Arc<Recording>),
}

/// A frame in the hands of somebody who only asks what's in it, and records nothing. He has it a little before he's counted as such ([`FrameState::only_ask`]), and a little longer: in between it looks as if somebody
/// recorded into it, and never the other way round.
struct AtRest(Frame);

impl AtRest {
    fn of(frame: Frame) -> AtRest {
        frame.0.lock().unwrap().at_rest += 1;
        AtRest(frame)
    }
}

impl Clone for AtRest {
    fn clone(&self) -> AtRest {
        AtRest::of(self.0.clone())
    }
}

impl Drop for AtRest {
    fn drop(&mut self) {
        let mut st = self.0.0.lock().unwrap_or_else(|e| e.into_inner());
        st.at_rest -= 1;
    }
}

/// What a run of a command did, with those that it went on from itself: for another one that goes on from it ([`goes_on`]).
pub struct Past(CommandReads);

impl Past {
    /// Of the run that was recorded as `rec`.
    pub fn of(rec: Arc<Recording>) -> Past {
        Past(CommandReads::Given(rec))
    }

    /// Of one of which nobody knows what it did.
    #[cfg(feature = "keyed")]
    fn unknown() -> Past {
        let reads = vec![(Read::Volatile, 0)];
        Past::of(Arc::new(Recording {
            reads,
            ..Recording::default()
        }))
    }

    /// What's known of it by now, and whether that's all: nobody records into its frame any more, nor into an earlier one's.
    fn known(&mut self) -> (bool, Arc<Recording>) {
        let frame = match &self.0 {
            CommandReads::Frame(f) => &f.0,
            CommandReads::Given(all) => return (true, all.clone()),
        };
        // (asked first: what's read behind a yes is all)
        let is_through = frame.is_through();
        let (earlier, all) = frame.with_earlier();
        let is_all = is_through && earlier;
        let all = Arc::new(Recording {
            // (they're nothing to the run that goes on)
            linters: None,
            ..all
        });
        if is_all {
            // (otherwise each version of a theorem would hold the frames of all those before it)
            self.0 = CommandReads::Given(all.clone());
        }
        (is_all, all)
    }

    /// The numbers of its frame and of those that it went on from, and what its names and theirs begin with. (Another process's run has no number.)
    fn runs(&self) -> (Vec<u64>, Names) {
        let (mut all, last, names) = match &self.0 {
            CommandReads::Frame(f) => {
                let st = f.0.0.lock().unwrap();
                (st.earlier.clone(), f.0.1, st.names.clone())
            }
            CommandReads::Given(r) => (r.earlier.clone(), r.frame, r.names.clone()),
        };
        all.extend((last != 0).then_some(last));
        (all, names)
    }
}

/// A command's syntax, held while its frame is open or collected: a command elaborated again, even
/// to the same text at the same position, is parsed again into a syntax of its own, so the syntax's
/// identity names one elaboration of the command (held, so that no later syntax takes its address). Its names may lie in a region
/// that the command freed, so that a [`Kept`](slean_base::regions::Kept) lets go of it.
#[cfg(feature = "keyed")]
type StxKeep = Option<slean_base::regions::Kept<lean_obj::Shared<lean_obj::Obj>>>;
#[cfg(not(feature = "keyed"))]
type StxKeep = ();

impl CollectedCommand {
    /// spec 043 FR12: the command whose syntax is `stx`, at `pos`, which a splice gave back moved
    /// from an earlier version instead of elaborating it: the recording of the command it was.
    #[cfg(feature = "keyed")]
    pub fn given(pos: u64, stx: &lean_obj::Obj, rec: Arc<Recording>) -> CollectedCommand {
        CollectedCommand {
            pos,
            syntax: syntax_fp_of(stx),
            reads: CommandReads::Given(rec),
            stx: keep_syntax(stx),
        }
    }

    /// Whether nothing can record into the command's frame any more: its thread popped it, and
    /// every task it spawned released it.
    pub fn settled(&self) -> bool {
        match &self.reads {
            CommandReads::Frame(f) => f.0.settled(),
            CommandReads::Given(_) => true,
        }
    }

    /// The same, and nothing can record into the frame of the run that it goes on from: all that it did is known.
    pub fn is_known(&self) -> bool {
        let before_is_known = |f: &Frame| {
            let mut st = f.0.lock().unwrap();
            st.past.as_mut().is_none_or(|past| past.known().0)
        };
        self.settled()
            && match &self.reads {
                CommandReads::Frame(f) => before_is_known(&f.0),
                CommandReads::Given(_) => true,
            }
    }

    /// Whether it isn't settled only since tasks that a program made still run. One of those can run as long as it likes, and nobody waits for it but who asks for what it comes to.
    pub fn waits_for_a_program(&self) -> bool {
        matches!(&self.reads, CommandReads::Frame(f) if f.0.waits_for_a_program())
    }

    /// What the command recorded so far.
    pub fn recording(&self) -> Arc<Recording> {
        match &self.reads {
            CommandReads::Frame(f) => Arc::new(f.0.clone().into_recording()),
            CommandReads::Given(r) => r.clone(),
        }
    }

    /// The same for a run of the command that goes on from it.
    pub fn past(&self) -> Past {
        Past(match &self.reads {
            CommandReads::Frame(f) => CommandReads::Frame(f.clone()),
            CommandReads::Given(r) => CommandReads::Given(r.clone()),
        })
    }

    /// Whether this is the frame of the elaboration of the command whose syntax is `stx` (the very
    /// object: a version that elaborated the same text at the same position has a syntax of its
    /// own, and a version cancelled midway left a frame missing the reads it never made).
    #[cfg(feature = "keyed")]
    pub fn is_for(&self, stx: &lean_obj::Obj) -> bool {
        is_syntax(&self.stx, stx)
    }

    /// The address of the command's syntax, for who has it.
    #[cfg(feature = "keyed")]
    pub fn syntax_at(&self) -> Option<usize> {
        let held = self.stx.as_ref().and_then(slean_base::regions::Kept::held);
        held.map(|stx| stx.get().addr())
    }

    /// Whether nothing but this frame holds the command's syntax any more: the snapshot that held
    /// it is gone (a cancelled version's, an earlier version's not reused), so no version can ask
    /// for this frame. (So, too, once a region was freed: nothing is read of the syntax then, and a version that isn't done with it
    /// elaborates the command again.)
    #[cfg(feature = "keyed")]
    pub fn orphaned(&self) -> bool {
        self.stx
            .as_ref()
            .is_some_and(|s| s.current().is_none_or(|s| s.get().is_likely_unshared()))
    }
}

/// `stx`, held from now on.
#[cfg(feature = "keyed")]
fn keep_syntax(stx: &lean_obj::Obj) -> StxKeep {
    let held = lean_obj::Shared::new(stx.clone());
    Some(slean_base::regions::Kept::new(held))
}

/// Whether `kept` is the very object `stx`. (Nothing is read of either.)
#[cfg(feature = "keyed")]
fn is_syntax(kept: &StxKeep, stx: &lean_obj::Obj) -> bool {
    let kept = kept.as_ref().and_then(slean_base::regions::Kept::held);
    kept.is_some_and(|s| s.get().ptr_eq(stx))
}

/// Collects every command's frame (spec 031 FR99): each command elaborated from now on records
/// into a frame that [`take_collected`] returns after the command, with the reads its tasks make
/// later, whether or not `SLEAN_LOG=record` logs it.
pub fn collect_commands(on: bool) {
    if on {
        RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    COLLECTING.with(|c| c.store(on, std::sync::atomic::Ordering::Relaxed));
}

/// Whether commands are collected.
pub fn collecting() -> bool {
    COLLECTING.with(|c| c.load(std::sync::atomic::Ordering::Relaxed))
}

fn collected(pos: u64, syntax: Fp, frame: Frame, stx: StxKeep) {
    COLLECTED.with(|c| {
        c.push(CollectedCommand {
            pos,
            syntax,
            reads: CommandReads::Frame(AtRest::of(frame)),
            stx,
        })
    });
}

/// The commands being elaborated, by their syntax, with their frames, by session.
#[cfg(feature = "keyed")]
static RUNNING: PerSession<Vec<(StxKeep, AtRest)>> = PerSession::new();

/// spec 043 FR43: the command `stx`, whose frame is current, begins. `old` is the syntax of the one that an earlier version of the file had in its place, behind the same commands, if Lean has that one's snapshot for it: its elaborator
/// may go on from there ([`goes_on`]). `ended` finds that run where it isn't at work any more.
#[cfg(feature = "keyed")]
pub fn begins(
    stx: &lean_obj::Obj,
    old: Option<&lean_obj::Obj>,
    ended: impl FnOnce() -> Option<Past>,
) {
    let Some(frame) = current_frame().filter(|_| collecting()) else {
        return;
    };
    if let Some(old) = old {
        let running = RUNNING.with(|all| {
            let its = all.iter().rev().find(|(s, _)| is_syntax(s, old));
            its.map(|(_, f)| Past(CommandReads::Frame(f.clone())))
        });
        let past = running.or_else(ended).unwrap_or_else(Past::unknown);
        frame.0.lock().unwrap().offered = Some(past);
    }
    let its = (keep_syntax(stx), AtRest::of(frame));
    let _gone = RUNNING.with(|all| {
        // (one that an error of a program's left in the middle is no stack's any more, and never comes to its end)
        let gone = all.extract_if(.., |(_, f)| f.0.is_through());
        let gone = gone.collect::<Vec<_>>();
        all.push(its);
        gone
    });
}

/// The command whose frame that is has ended, and is collected where commands are.
#[cfg(feature = "keyed")]
fn has_ended(frame: &Arc<Mutex<FrameState>>) {
    // (what it was offered and hasn't taken; otherwise each version of a definition would hold all those before it)
    let _offered = frame.lock().unwrap().offered.take();
    let its = |(_, f): &mut (StxKeep, AtRest)| Arc::ptr_eq(&f.0.0, frame);
    // (what's let go of goes behind the lock)
    let _gone = RUNNING.with(|all| all.extract_if(.., its).collect::<Vec<_>>());
}

/// spec 043 FR43: the elaborator of the command whose frame is current is about to get the snapshot of the run that [`begins`] was told of. A theorem whose proof is edited at its end has its statement from there, and the proof's first
/// steps: what was asked for to make these isn't asked again, and the theorem goes by it all the same. Nobody is told how much it takes, so all that the earlier run read and wrote counts as this one's, too.
pub fn goes_on() {
    let Some(frame) = current_frame() else { return };
    let mut st = frame.0.lock().unwrap();
    let Some(past) = st.offered.take() else {
        // (the second command that one macro makes; or somebody else who elaborates it once more, a linter: nobody knows what that one takes)
        if st.past.is_none() {
            st.read(Read::Volatile, || 0);
        }
        return;
    };
    if let CommandReads::Frame(f) = &past.0 {
        // (the run before that one is through by now, however fast somebody types: so there's never a long row of them)
        let mut before = f.0.0.lock().unwrap();
        before.past.as_mut().map(Past::known);
    }
    let names;
    (st.earlier, names) = past.runs();
    st.names.0.extend(names.0);
    st.past = Some(past);
}

/// The names of the command whose frame is current begin with these objects.
pub fn names_begin(with: Held) {
    if let Some(frame) = current_frame() {
        frame.0.lock().unwrap().names.0.push(with);
    }
}

/// What [`names_begin`] was told of the command whose frame is current, in this run and in those that it goes on from.
pub fn names() -> Names {
    let frame = current_frame();
    frame.map_or_else(Names::default, |f| f.0.lock().unwrap().names.clone())
}

/// The commands parsed and not begun yet, by their syntax, with the frames of their parses, by session.
static PARSED: PerSession<Vec<(StxKeep, Frame)>> = PerSession::new();

/// spec 043 FR22: parses a command. A parser of a program reads what it likes of the environment and the process,
/// so what the parse reads is the command's: its frame, for [`parsed`].
pub fn parsing<T>(parse: impl FnOnce() -> T) -> (T, Option<Frame>) {
    if !collecting() {
        return (parse(), None);
    }
    let frame = Frame::new();
    (with_frame(frame.clone(), parse), Some(frame))
}

/// The command `stx` is to be elaborated: its frame is that of its parse, `frame`.
#[cfg(feature = "keyed")]
pub fn parsed(stx: &lean_obj::Obj, frame: Option<Frame>) {
    if let Some(frame) = frame {
        PARSED.with(|p| p.push((keep_syntax(stx), frame)));
    }
}

/// Opens the frame of the command `stx`: its parse's, or a new one.
fn begin_command(stx: &StxKeep) {
    #[cfg(feature = "keyed")]
    {
        let stx = stx.as_ref().and_then(slean_base::regions::Kept::held);
        let same = |(s, _): &(StxKeep, Frame)| stx.is_some_and(|stx| is_syntax(s, stx.get()));
        let of_parse = PARSED.with(|p| p.iter().position(same).map(|i| p.swap_remove(i).1));
        if let Some(frame) = of_parse {
            frame.0.lock().unwrap().thread = Some(std::thread::current().id());
            CURRENT.with(|c| c.borrow_mut().push(frame));
            return;
        }
    }
    let _ = stx;
    push_frame();
}

/// spec 043 FR21: the linters of the command `stx` are about to be started as a task, and nothing after them is
/// the command's: what they do ([`in_linters`]) is a part of its own of the command's recording, kept with
/// `from`. `false` when no command is collected, or when `stx` isn't the command itself but one that it
/// elaborates (`#guard_msgs in …`), whose linters are a step of the command.
///
/// `from` MUST hold names and numbers alone, nothing that a program can have made: it goes where the last task ends that carries the frame, with the task manager's locks held
/// ([`task_release`]), and a function or a promise would run code there, or take these locks.
#[cfg(feature = "keyed")]
pub fn begin_linters(
    stx: &lean_obj::Obj,
    from: impl FnOnce() -> Arc<dyn std::any::Any + Send + Sync>,
) -> bool {
    let is = |(_, s): &(Fp, StxKeep)| is_syntax(s, stx);
    if !collecting() || !COMMANDS.with(|c| c.borrow().last().is_some_and(is)) {
        return false;
    }
    let Some(command) = current_frame() else {
        return false;
    };
    let linters = Frame::of_a_part();
    {
        let mut st = linters.0.lock().unwrap();
        st.thread = None;
    }
    let mut st = command.0.lock().unwrap();
    {
        let mut its = linters.0.lock().unwrap();
        let runs = st.earlier.iter().copied().chain([command.1]);
        (its.stands, its.lints) = (st.stands.clone(), Some(runs.collect()));
    }
    st.linters = Some((linters, from()));
    true
}

/// Runs the linters of the command whose frame is current, recorded in their own part ([`begin_linters`]
/// answered `true`).
pub fn in_linters<T>(f: impl FnOnce() -> T) -> T {
    let linters = current_frame().and_then(|c| {
        let st = c.0.lock().unwrap();
        st.linters.as_ref().map(|(l, _)| l.clone())
    });
    match linters {
        Some(l) => with_frame(l, f),
        None => f(),
    }
}

/// Runs the linter `name`, one of those that [`in_linters`] runs, whose reads and writes are noted of it alone, too ([`Linted::each`]); the number of
/// its frame, by which it's known what it did with cells ([`cells::meets`]); and whether it looked at the command's info trees. (Where nobody records the linters, it just runs.)
pub fn one_linter<T>(name: &Name, f: impl FnOnce() -> T) -> (T, u64, bool) {
    // (what the one before asked in vain is nothing to this one)
    slean_rt_core::task::has_an_answer();
    let all = current_frame().filter(|all| active() && all.0.lock().unwrap().lints.is_some());
    let Some(all) = all else {
        return (f(), 0, false);
    };
    let own = Frame::of_a_part();
    {
        let mut st = all.0.lock().unwrap();
        let mut its = own.0.lock().unwrap();
        #[cfg(feature = "keyed")]
        {
            its.thread = None;
        }
        (its.lints, its.stands) = (st.lints.clone(), st.stands.clone());
        st.each.push((name.clone(), own.clone()));
    }
    let r = with_frame(own.clone(), f);
    let st = own.0.lock().unwrap();
    let looked = st.reads.iter().any(|(read, _)| *read == Read::InfoTrees);
    (r, own.1, looked)
}

/// The command just begun is one given back, whose linters alone run again: `rec` is what it did itself.
pub fn given_back(rec: &Recording) {
    CURRENT.with(|c| {
        if let Some(f) = c.borrow_mut().last_mut() {
            *f = Frame::again(rec);
        }
    });
}

/// The commands collected since the last call, in the order they ended.
pub fn take_collected() -> Vec<CollectedCommand> {
    COLLECTED.with(std::mem::take)
}

/// The frames carried to tasks ([`task_context_hooks`]), by token (index + 1): frames are not
/// plain data, so the runtime holds tokens.
static TASK_FRAMES: Mutex<Vec<Option<Frame>>> = Mutex::new(Vec::new());

/// (What a program's task has slean's own code make tasks for is that task's, too.)
fn task_capture(by_a_program: bool) -> usize {
    if SUPPRESSED.with(|s| s.get() != 0) {
        return 0;
    }
    let Some(mut frame) = current_frame() else {
        return 0;
    };
    if by_a_program {
        let own = frame.0.lock().unwrap().own_tasks.clone();
        frame.5 = Some(own);
    }
    let mut slots = TASK_FRAMES.lock().unwrap_or_else(|e| e.into_inner());
    match slots.iter().position(Option::is_none) {
        Some(i) => {
            slots[i] = Some(frame);
            i + 1
        }
        None => {
            slots.push(Some(frame));
            slots.len()
        }
    }
}

fn task_enter(token: usize) {
    let frame = TASK_FRAMES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(token - 1)
        .cloned()
        .flatten();
    if let Some(frame) = frame {
        RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
        CURRENT.with(|c| c.borrow_mut().push(frame));
    }
}

/// The number of the frame that a task carries.
pub(crate) fn number_of(token: usize) -> Option<u64> {
    let frames = TASK_FRAMES.lock().unwrap_or_else(|e| e.into_inner());
    let frame = frames.get(token.checked_sub(1)?)?.as_ref()?;
    Some(frame.1)
}

fn task_exit(token: usize) {
    let had = TASK_FRAMES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(token - 1)
        .is_some_and(Option::is_some);
    if had {
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }
}

/// (A worker calls it with the task manager's locks held. What goes with a frame's last holder is names, numbers and the file's map of lines, [`begin_linters`]; none that a task carries is
/// for a branch, [`for_a_branch`], as the kernel makes no task.)
fn task_release(token: usize) {
    let frame = {
        let mut frames = TASK_FRAMES.lock().unwrap_or_else(|e| e.into_inner());
        frames.get_mut(token - 1).and_then(Option::take)
    };
    drop(frame);
}

/// The hooks that make frames follow tasks (spec 031 FR88), for the runtime. A task created while a frame is
/// current runs in that frame on whichever thread runs it.
pub fn task_context_hooks() -> TaskContextHooks {
    TaskContextHooks {
        capture: task_capture,
        enter: task_enter,
        exit: task_exit,
        release: task_release,
    }
}

/// Opens a frame on this thread without a closure, for hooks that see a query's start and end as
/// two calls (`slean_hook_command_begin` and `_end`). Pair with [`pop_frame`].
pub fn push_frame() {
    RECORDING.store(true, std::sync::atomic::Ordering::Relaxed);
    let frame = Frame::of_a_part();
    CURRENT.with(|c| c.borrow_mut().push(frame));
}

/// The end-of-command check of the typed states (`keyed::drop_noop_states`), registered by
/// `keyed::set_state_fn`.
#[cfg(feature = "keyed")]
type TypedNoopCheck = fn(Option<&mut Recording>, usize, &lean_obj::Obj) -> usize;

#[cfg(feature = "keyed")]
static TYPED_NOOP_CHECK: slean_base::sync::OnceLock<TypedNoopCheck> =
    slean_base::sync::OnceLock::new();

#[cfg(feature = "keyed")]
pub(crate) fn set_typed_noop_check(f: TypedNoopCheck) {
    let _ = TYPED_NOOP_CHECK.set(f);
}

/// The number of frames open on this thread.
#[cfg(feature = "keyed")]
pub(crate) fn frame_depth() -> usize {
    CURRENT.with(|c| c.borrow().len())
}

/// Whether the current frame was opened on this thread (its command runs here).
#[cfg(feature = "keyed")]
pub(crate) fn frame_is_local() -> bool {
    CURRENT.with(|c| {
        c.borrow()
            .last()
            .is_some_and(|f| f.0.lock().unwrap().thread == Some(std::thread::current().id()))
    })
}

/// Where a command stands in its file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stands {
    /// The first line and the last, counted from 1.
    pub lines: (u64, u64),
    /// Its first byte, and the one behind it, where the next command begins.
    pub bytes: (u64, u64),
    /// The address of the file's map of lines.
    pub map: usize,
}

/// An object that's held for its address, which no other gets meanwhile.
pub type Held = Arc<dyn std::any::Any + Send + Sync>;

/// The command whose frame is current stands there, in the file whose map is `map`.
pub fn stands_at(place: Stands, map: Held) {
    if let Some(frame) = current_frame() {
        frame.0.lock().unwrap().stands = Some((place, map));
    }
}

/// Where the current command stands, its tasks' too, if that's known.
pub fn own_place() -> Option<Stands> {
    let frame = current_frame()?;
    let state = frame.0.lock().unwrap();
    state.stands.as_ref().map(|(place, _)| *place)
}

/// spec 043 FR38: the fresh names of the command whose frame is current have the number `first` or a higher one. (`first` of a command that's given back,
/// whose linters alone run again, is the lower one of what they began with then and would begin with now: these look at what it made then.)
pub fn numbers_from(first: u64) {
    if let Some(frame) = current_frame() {
        let is_noted = frame.0.lock().unwrap().knows(&Read::FreshIdBase);
        let looked_for = if is_noted { UNKNOWN } else { first };
        let Numbers {
            first: of,
            looked_for: at,
            ..
        } = &*frame.4;
        of.store(first, std::sync::atomic::Ordering::Relaxed);
        at.store(looked_for, std::sync::atomic::Ordering::Relaxed);
    }
}

/// The number that the fresh names begin with of the command that this thread works for, where it isn't noted yet that one shows
/// (`slean_base::numbers`): under [`unrecorded`] too, which is of an extension's state that somebody has noted by a key.
#[inline]
pub fn numbers_looked_for() -> Option<u64> {
    CURRENT.with(|c| {
        let c = c.borrow();
        let looked_for = &c.last()?.4.looked_for;
        let first = looked_for.load(std::sync::atomic::Ordering::Relaxed);
        (first != UNKNOWN).then_some(first)
    })
}

/// `objects` more were looked at to see whether one shows of the command that this thread works for.
pub fn numbers_looked_at(objects: u64) {
    let is_too_much = CURRENT.with(|c| {
        let c = c.borrow();
        let looked_at = &c.last()?.4.looked_at;
        let before = looked_at.fetch_add(objects, std::sync::atomic::Ordering::Relaxed);
        Some(before.wrapping_add(objects) > MOST_LOOKED_AT)
    });
    if is_too_much == Some(true) && numbers_looked_for().is_some() {
        a_number_shows();
    }
}

/// The number shows of a fresh name of the command that this thread works for.
pub fn a_number_shows() {
    if let Some(frame) = current_frame() {
        record(Read::FreshIdBase, frame.4.first().into());
        let looked_for = &frame.4.looked_for;
        looked_for.store(UNKNOWN, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Whether the current frame already changed extension `ext`.
#[cfg(feature = "keyed")]
pub(crate) fn frame_wrote(ext: Fp) -> bool {
    CURRENT.with(|c| {
        c.borrow().last().is_some_and(|f| {
            f.0.lock()
                .unwrap()
                .marks
                .get(&Read::Ext { ext })
                .is_some_and(|m| m & CHANGED != 0)
        })
    })
}

/// Closes the innermost frame opened by [`push_frame`] and returns its reads.
pub fn pop_frame() -> Option<Recording> {
    CURRENT
        .with(|c| c.borrow_mut().pop())
        .map(Frame::into_recording)
}

/// The fingerprints of the constants added so far by the file being elaborated, by name
/// fingerprint: what a read of a local constant saw. Imported constants are
/// not here: they cannot change while a file elaborates, and the file's dependency on its imports
/// is its module-level trace.
static LOCALS: PerSession<Option<FxHashMap<Fp, Fp>>> = PerSession::new();

/// Sets the fingerprint of the local constant `name` (the output fingerprint of the command that
/// added it), called by the command driver as commands add constants.
pub fn set_local(name: Fp, fp: Fp) {
    LOCALS.with(|g| {
        g.get_or_insert_with(FxHashMap::default).insert(name, fp);
    });
}

/// The fingerprint of the local constant `name`, if the file added it.
pub fn local(name: Fp) -> Option<Fp> {
    LOCALS.with(|g| g.as_ref().and_then(|m| m.get(&name).copied()))
}

/// Forgets the local constants (a new file).
pub fn clear_locals() {
    LOCALS.with(|g| *g = None);
}

/// Whether any frame was ever made current in this process: writes bump extension versions
/// only then (a write on a thread without a frame still invalidates readers in other frames).
static RECORDING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this process records (see [`RECORDING`]); one relaxed load (and, when it does, the
/// thread's [`unrecorded`] depth).
#[inline]
pub fn recording_enabled() -> bool {
    RECORDING.load(std::sync::atomic::Ordering::Relaxed) && SUPPRESSED.with(|s| s.get() == 0)
}

thread_local! {
    /// How many [`unrecorded`] calls are running on this thread.
    static SUPPRESSED: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// What this thread records, noted before an evaluation (`slean_base::scoped`).
pub fn note() -> slean_base::scoped::PutBack {
    slean_base::noted! {
        fn frames { commands: stack(COMMANDS), current: stack(CURRENT), suppressed: cell(SUPPRESSED) }
    }
    #[cfg(feature = "keyed")]
    {
        slean_base::scoped::PutBack::all([frames(), keyed::note()])
    }
    #[cfg(not(feature = "keyed"))]
    frames()
}

/// Runs `f` with recording off on this thread: no read or write it makes is recorded. A keyed
/// accessor records its key itself and runs the whole-state read or write it is built on this way
/// (the state write that implements a keyed write is not recorded again).
pub fn unrecorded<T>(f: impl FnOnce() -> T) -> T {
    SUPPRESSED.with(|s| s.set(s.get() + 1));
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            SUPPRESSED.with(|s| s.set(s.get() - 1));
        }
    }
    let _restore = Restore;
    f()
}

/// The current version of each environment extension's state, by the extension's name
/// fingerprint: 0 until the file writes it. A command's writes move it at the command's end to
/// H(version, the command's input fingerprint, ext) ([`finish`]): the state a command leaves is a
/// function of its inputs (the verifying-trace rule), so equal versions mean equal states, across
/// runs too. A write outside any frame (none of a command's inputs known) moves it to a value no
/// other process produces (a per-process nonce and a count), so its readers are not reused across
/// processes.
static EXT_VERSIONS: PerSession<Option<FxHashMap<Fp, Fp>>> = PerSession::new();

fn ext_version(ext: Fp) -> Fp {
    EXT_VERSIONS.with(|g| g.as_ref().and_then(|m| m.get(&ext).copied()).unwrap_or(0))
}

/// A fingerprint no other process produces, for state changed outside any frame.
fn frameless_fp(key: Fp) -> Fp {
    static NONCE: slean_base::sync::OnceLock<u128> = slean_base::sync::OnceLock::new();
    static COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let nonce = *NONCE.get_or_init(|| {
        let t = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let mut b = Vec::with_capacity(20);
        b.extend_from_slice(&t.to_le_bytes());
        b.extend_from_slice(&std::process::id().to_le_bytes());
        mem_fp(&b)
    });
    let n = COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut b = Vec::with_capacity(40);
    b.extend_from_slice(&nonce.to_le_bytes());
    b.extend_from_slice(&key.to_le_bytes());
    b.extend_from_slice(&n.to_le_bytes());
    mem_fp(&b)
}

fn mix(a: Fp, b: Fp, c: Fp) -> Fp {
    let mut v = Vec::with_capacity(48);
    for x in [a, b, c] {
        v.extend_from_slice(&x.to_le_bytes());
    }
    mem_fp(&v)
}

/// Records a read of the extension `ext`'s state in the current frame.
pub fn record_ext(ext: Fp) {
    if active() {
        trace_whole_read(ext);
        record_with(Read::Ext { ext }, || ext_version(ext));
    }
}

/// [`record_ext`] of the state that the branch has that asks ([`Read::OwnExt`]).
pub fn record_own_ext(ext: Fp) {
    if active() {
        trace_whole_read(ext);
        record_with(Read::OwnExt { ext }, || ext_version(ext));
    }
}

/// `SLEAN_TUNE=record-trace-ext=<extension name>` (with `SLEAN_DEBUG=record-names`): prints where each
/// recorded whole read of that extension comes from, to find reads a key would make precise.
fn trace_whole_read(ext: Fp) {
    static TRACED: slean_base::sync::OnceLock<Option<String>> = slean_base::sync::OnceLock::new();
    let Some(name) = TRACED.get_or_init(|| slean_base::tune::<String>("record-trace-ext")) else {
        return;
    };
    if hint_of(&Read::Ext { ext }).as_deref() == Some(name.as_str()) {
        slean_base::eprintln!(
            "slean-record: whole read of {name}\n{}",
            slean_base::panic::backtrace()
        );
    }
}

/// The versions of single keys of map-like extensions, by (extension, key): 0 until the file
/// writes the key ([`write_ext_key`]).
static KEY_VERSIONS: PerSession<Option<FxHashMap<(Fp, Fp), Fp>>> = PerSession::new();

fn key_version(ext: Fp, key: Fp) -> Fp {
    KEY_VERSIONS.with(|g| {
        g.as_ref()
            .and_then(|m| m.get(&(ext, key)).copied())
            .unwrap_or(0)
    })
}

/// Records a read of one key of the map-like extension `ext` (a `MapDeclarationExtension` or
/// tag lookup by declaration name, say): it depends on that key's value only, so writes of other
/// keys do not invalidate it.
pub fn record_ext_key(ext: Fp, key: Fp) {
    if active() {
        record_with(Read::ExtKey { ext, key }, || key_fp(ext, key));
    }
}

/// [`record_ext_key`] in the state that the branch has that asks ([`Read::OwnExtKey`]).
pub fn record_own_ext_key(ext: Fp, key: Fp) {
    if active() {
        record_with(Read::OwnExtKey { ext, key }, || key_fp(ext, key));
    }
}

/// Records a read of the extension `ext` on the constant `of`'s branch ([`Read::Branch`], or [`Read::OwnBranch`]), inside [`unrecorded`] too: who asks for one
/// key alone doesn't know whose state it's looked up in.
pub fn record_branch(own: bool, ext_and_of: impl FnOnce() -> (Fp, Fp)) {
    if CURRENT.with(|c| !c.borrow().is_empty()) {
        let (ext, of) = ext_and_of();
        let read = match own {
            true => Read::OwnBranch { ext, of },
            false => Read::Branch { ext, of },
        };
        record_with(read, || local(of).unwrap_or(0));
    }
}

/// What a read of the key `key` of extension `ext` sees now: the key's version, with the
/// extension's whole-write epoch.
fn key_fp(ext: Fp, key: Fp) -> Fp {
    let (k, e) = (key_version(ext, key), epoch(ext));
    if e == 0 { k } else { mix(k, e, key) }
}

/// spec 017 FR48: the fingerprint a read of `read` would record now, for the reads whose
/// fingerprint the recording keeps itself (an extension whole or at a key, a constant the file
/// added or did not); `None` for the others. Equal fingerprints mean equal states, across runs
/// too ([`EXT_VERSIONS`]).
pub fn current_fp(read: &Read) -> Option<Fp> {
    match *read {
        Read::Ext { ext } | Read::OwnExt { ext } => Some(ext_version(ext)),
        Read::ExtKey { ext, key } | Read::OwnExtKey { ext, key } => Some(key_fp(ext, key)),
        Read::Const { name, .. }
        | Read::OwnConst { name, .. }
        | Read::Checked { name, .. }
        | Read::Branch { of: name, .. }
        | Read::OwnBranch { of: name, .. }
        | Read::Realized { for_const: name } => Some(local(name).unwrap_or(0)),
        Read::FreshIdBase => Some(current_frame()?.4.first().into()),
        _ => None,
    }
}

/// spec 017 FR48: what the current frame's query depended on so far: its reads, and the state
/// each extension and key it wrote had before it (its version moves at the query's end). Of a command that goes on from an earlier run ([`goes_on`]) that run's, too. `None` without a frame, or where nobody knows all of it.
pub fn frame_dependencies() -> Option<Vec<(Read, Fp)>> {
    let (is_all, all) = current_frame()?.with_earlier();
    let mut out = all.reads;
    for w in all.writes {
        match w {
            Read::Ext { ext } => out.push((w, ext_version(ext))),
            Read::ExtKey { ext, key } => out.push((w, key_fp(ext, key))),
            _ => {}
        }
    }
    is_all.then_some(out)
}

/// A write of one key of the map-like extension `ext`, with the content fingerprint of its new
/// value: the key's version moves by it when the frame's command finishes (now, outside any
/// frame), and the whole extension's version moves as for an added entry of (key, value).
pub fn write_ext_key(ext: Fp, key: Fp, value: Fp) {
    if !recording_enabled() {
        return;
    }
    let in_frame = CURRENT.with(|c| {
        let c = c.borrow();
        let Some(frame) = c.last() else { return false };
        let mut st = frame.0.lock().unwrap();
        st.key_writes.push((ext, key, value));
        st.mark_changed(Read::ExtKey { ext, key });
        true
    });
    if !in_frame {
        KEY_VERSIONS.with(|g| {
            let m = g.get_or_insert_with(FxHashMap::default);
            let v = m.get(&(ext, key)).copied().unwrap_or(0);
            m.insert((ext, key), mix(v, value, key));
        });
    }
    write_entry(ext, Some(mix(key, value, 3)), false);
}

/// A write of the extension `ext`'s state: its version moves when the current frame's command finishes ([`finish`]); outside
/// any frame it moves now ([`frameless_fp`]). A later read of it in the frame is a dependency as any: what's written is made of what was
/// there before.
pub fn write_ext(ext: Fp) {
    if !recording_enabled() {
        return;
    }
    if active() {
        CURRENT.with(|c| {
            if let Some(frame) = c.borrow().last() {
                let mut st = frame.0.lock().unwrap();
                st.mark_changed(Read::Ext { ext });
                st.mark_ext(ext, OPAQUE | WHOLE);
            }
        });
    } else {
        if slean_base::debug("record-frameless") {
            slean_base::eprintln!(
                "slean-record: frameless write of {:?}\n{}",
                hint_of(&Read::Ext { ext }),
                slean_base::panic::backtrace()
            );
        }
        let v = EXT_VERSIONS.with(|g| {
            let m = g.get_or_insert_with(FxHashMap::default);
            let v = m.get(&ext).copied().unwrap_or(0);
            let v = mix(v, frameless_fp(ext), ext);
            m.insert(ext, v);
            v
        });
        bump_epoch(ext, v);
    }
}

/// Each extension's whole-write epoch: it moves with every write that is not key by key (by the
/// version that write gave the extension, so it follows content as the version does), and every
/// key-by-key read depends on it as well as on its key ([`record_ext_key`]). A write that bypasses
/// an extension's keyed accessors (a realization's replay, a `modifyState` on a map's state) then
/// invalidates the keyed readers too, while the keyed writes of [`write_ext_key`] leave it alone.
static EPOCHS: PerSession<Option<FxHashMap<Fp, Fp>>> = PerSession::new();

fn epoch(ext: Fp) -> Fp {
    EPOCHS.with(|g| g.as_ref().and_then(|m| m.get(&ext).copied()).unwrap_or(0))
}

fn bump_epoch(ext: Fp, version: Fp) {
    EPOCHS.with(|g| {
        let m = g.get_or_insert_with(FxHashMap::default);
        let e = m.get(&ext).copied().unwrap_or(0);
        m.insert(ext, mix(e, version, ext ^ 1));
    });
}

/// An entry added to the persistent extension `ext` (`PersistentEnvExtension.addEntry`), with
/// its content fingerprint ([`keyed::entry_digest`]; `None` for an entry that cannot be fingerprinted, which
/// counts as any other write): when a command's only writes to `ext` add entries, its version
/// moves by the entries' contents, in order, rather than by the command's inputs, so a command
/// that is re-elaborated but adds the same entries leaves the same version.
pub fn write_ext_entry(ext: Fp, entry: Option<Fp>) {
    write_entry(ext, entry, true);
}

/// [`write_ext_entry`]; `whole` unless it implements a key-by-key write ([`write_ext_key`]).
fn write_entry(ext: Fp, entry: Option<Fp>, whole: bool) {
    let Some(efp) = entry else {
        return write_ext(ext);
    };
    if !recording_enabled() {
        return;
    }
    if active() {
        CURRENT.with(|c| {
            if let Some(frame) = c.borrow().last() {
                let mut st = frame.0.lock().unwrap();
                st.mark_changed(Read::Ext { ext });
                st.entries.push((ext, efp));
                if whole {
                    st.mark_ext(ext, WHOLE);
                }
            }
        });
    } else {
        let v = EXT_VERSIONS.with(|g| {
            let m = g.get_or_insert_with(FxHashMap::default);
            let v = m.get(&ext).copied().unwrap_or(0);
            let v = mix(v, efp, ext);
            m.insert(ext, v);
            v
        });
        if whole {
            bump_epoch(ext, v);
        }
    }
}

/// The file added the constant `name` (by name fingerprint; Lean's `registerConstAdded`): its
/// fingerprint is set when the frame's command finishes, from the command's inputs ([`finish`]).
/// Outside any frame it gets a fingerprint no other process produces. So also where the frame keeps what's needed to work something out of
/// the constant later ([`Read::Realized`]). (What the frame reads of it later
/// is a read as any other: it can have taken the constant back, and see one of that name from before it.)
pub fn const_added(name: Fp) {
    if !recording_enabled() {
        return;
    }
    let in_frame = CURRENT.with(|c| {
        let c = c.borrow();
        let Some(frame) = c.last() else { return false };
        let mut st = frame.0.lock().unwrap();
        st.added.push(name);
        true
    });
    if !in_frame {
        set_local(name, frameless_fp(name));
    }
}

/// The fingerprint of a command's inputs: its syntax and every read with what it saw, in key order:
/// the tasks a command spawns record into its frame concurrently (spec 031 FR88), so the order of
/// its reads varies between runs while the set does not.
pub fn input_fp(syntax: Fp, rec: &Recording) -> Fp {
    let mut reads: Vec<&(Read, Fp)> = rec.reads.iter().collect();
    reads.sort_unstable();
    let mut b = Vec::with_capacity(16 + reads.len() * 56);
    b.extend_from_slice(&syntax.to_le_bytes());
    for (r, fp) in reads {
        r.key_bytes(&mut b);
        b.extend_from_slice(&fp.to_le_bytes());
    }
    fp_bytes(&b)
}

/// Finishes a command whose frame recorded `rec`: the extensions it wrote move to
/// H(version, input, ext) and the constants it added get H(name, input, 0), `input` being
/// [`input_fp`]. Returns the input fingerprint.
pub fn finish(syntax: Fp, rec: &Recording) -> Fp {
    let input = input_fp(syntax, rec);
    let bumps = EXT_VERSIONS.with(|g| {
        let m = g.get_or_insert_with(FxHashMap::default);
        let mut bumps = Vec::new();
        for w in &rec.writes {
            if let Read::Ext { ext } = *w {
                let mut v = m.get(&ext).copied().unwrap_or(0);
                if rec.opaque.contains(&ext) {
                    v = mix(v, input, ext);
                } else {
                    for &(_, efp) in rec.entries.iter().filter(|(e, _)| *e == ext) {
                        v = mix(v, efp, ext);
                    }
                }
                m.insert(ext, v);
                if rec.whole.contains(&ext) {
                    bumps.push((ext, v));
                }
            }
        }
        bumps
    });
    for (ext, v) in bumps {
        bump_epoch(ext, v);
    }
    KEY_VERSIONS.with(|g| {
        let m = g.get_or_insert_with(FxHashMap::default);
        // Other commands see only the key's last value in this one: a key written twice (a
        // declaration saved, then saved again after a pass) moves by its final value, so an
        // intermediate value that differs (fresh ids before normalization) is not a dependency.
        let mut last: Vec<(Fp, Fp, Fp)> = Vec::new();
        for &(ext, key, value) in rec.key_writes.iter().rev() {
            if !last.iter().any(|&(e, k, _)| e == ext && k == key) {
                last.push((ext, key, value));
            }
        }
        for &(ext, key, value) in last.iter().rev() {
            let v = m.get(&(ext, key)).copied().unwrap_or(0);
            m.insert((ext, key), mix(v, value, key));
        }
    });
    for &name in &rec.added {
        set_local(name, mix(name, input, 0));
    }
    input
}

/// Forgets the extension versions (a new file).
pub fn clear_exts() {
    EXT_VERSIONS.with(|g| *g = None);
    KEY_VERSIONS.with(|g| *g = None);
    EPOCHS.with(|g| *g = None);
}

/// Records a read of the local constant `name` (`part` of it) in the current frame: the seen
/// fingerprint is [`local`]'s, or 0 for a name the file has not added (an absent constant).
pub fn record_local(name: Fp, part: ConstPart) {
    if !active() {
        return;
    }
    record_with(Read::Const { name, part }, || local(name).unwrap_or(0));
}

/// [`record_local`] by the kernel, which has what every proof made on a branch of its own ([`Read::Checked`]): `constant` as the branch that it
/// checks for names it ([`for_a_branch`]). One that this has itself is there whatever others made.
pub fn record_checked(name: Fp, part: ConstPart, constant: &dyn std::any::Any) {
    if !active() {
        return;
    }
    let of = CURRENT.with(|c| c.borrow().last().and_then(|frame| frame.3.clone()));
    let read = match of.is_some_and(|has| has(constant)) {
        true => Read::OwnConst { name, part },
        false => Read::Checked { name, part },
    };
    record_with(read, || local(name).unwrap_or(0));
}

/// [`record_local`] of what the branch has under the name that asks ([`Read::OwnConst`]).
pub fn record_own(name: Fp, part: ConstPart) {
    if active() {
        record_with(Read::OwnConst { name, part }, || local(name).unwrap_or(0));
    }
}

/// Records in the current frame a read of every constant the file has, each up to its `part`: the
/// caller goes through them, or gives their map to code whose own lookups in it nothing records.
/// Its fingerprint is none's: what the read saw is compared constant by constant (spec 031 FR99's
/// changed constants), never by a version.
pub fn record_consts(part: ConstPart) {
    slean_base::step::spoils("a walk over the file's constants");
    if active() {
        record_with(Read::Consts { part }, || ABSENT);
    }
}

/// spec 043 FR27: runs `f`, which makes a value that other commands are given too, and says what it was made of: all that
/// `f` reads, on this thread and in the tasks it makes, what its command had read or written before as well. `None` where
/// nobody records.
pub fn noting<T>(f: impl FnOnce() -> T) -> (T, Option<Arc<Noted>>) {
    if !active() {
        return (f(), None);
    }
    let _running = Arc::new(());
    let noted = Arc::new(Noted {
        reads: Mutex::default(),
        given: Mutex::default(),
        running: Arc::downgrade(&_running),
    });
    let mut frame = current_frame().expect("active");
    // (what the command has noted already isn't noted of this work yet)
    frame.4 = Numbers::from(frame.4.first());
    frame.2.push(Work {
        noted: noted.clone(),
        // (its own: what a memo has for the command before would not tell what it was made of)
        number: new_number(),
        _running,
    });
    (with_frame(frame, f), Some(noted))
}

/// The current command is given a value that was worked out before, made of `of` ([`noting`]): it has read that, and what
/// a task of that work reads from now on.
pub fn given(of: &Arc<Noted>) {
    let Some(frame) = current_frame().filter(|_| active()) else {
        return;
    };
    let all = with_theirs(std::slice::from_ref(of));
    if all.iter().any(|of| of.runs()) {
        frame.0.lock().unwrap().given.push(of.clone());
        for work in frame.2.iter().filter(|work| !Arc::ptr_eq(&work.noted, of)) {
            work.noted.given.lock().unwrap().push(of.clone());
        }
    }
    for (read, fp) in all.iter().flat_map(|of| of.reads()) {
        record_with(read, || current_fp(&read).unwrap_or(fp));
    }
}

/// Whether recording `read` now would do nothing (no frame, or the frame already read or wrote
/// it), so that a hook can skip computing its fingerprint.
pub fn is_recorded(read: &Read) -> bool {
    CURRENT.with(|c| {
        c.borrow().last().is_none_or(|f| {
            let noted = |work: &Work| work.noted.reads.lock().unwrap().contains_key(read);
            f.2.iter().all(noted) && f.0.lock().unwrap().knows(read)
        })
    })
}

/// Records a read in the current frame; a no-op when no frame is current. Reads of a cell that the
/// frame made or wrote, and repeated reads of the same key, are not recorded.
#[inline]
pub fn record(read: Read, fp: Fp) {
    record_with(read, || fp);
}

/// [`record`], the fingerprint computed only for a read the frame records (not one it already read
/// or wrote), under the frame's lock: the versions behind it are looked up once a key.
#[inline]
pub fn record_with(read: Read, fp: impl FnOnce() -> Fp) {
    CURRENT.with(|c| {
        let c = c.borrow();
        let Some(frame) = c.last() else { return };
        if frame.2.is_empty() {
            return frame.0.lock().unwrap().read(read, fp);
        }
        let fp = fp();
        for work in &frame.2 {
            work.noted.reads.lock().unwrap().insert(read, fp);
        }
        frame.0.lock().unwrap().read(read, || fp);
    });
}

/// Records that the current frame wrote the cell that `read` reads: that it did is what its command is elaborated again for, whatever
/// it reads there later.
pub fn wrote(read: Read) {
    CURRENT.with(|c| {
        let c = c.borrow();
        if let Some(frame) = c.last() {
            frame.0.lock().unwrap().mark_written(read);
        }
    });
}

/// What the current frame [`wrote`] there is undone: a later read is one of its dependencies again.
pub(crate) fn unwrote(read: Read) {
    CURRENT.with(|c| {
        let c = c.borrow();
        if let Some(frame) = c.last() {
            let mut st = frame.0.lock().unwrap();
            st.writes.retain(|w| *w != read);
            if let std::collections::hash_map::Entry::Occupied(mut m) = st.marks.entry(read) {
                *m.get_mut() &= !WRITTEN;
                if *m.get() == 0 {
                    m.remove();
                }
            }
        }
    });
}

/// One cached result: what its query read, and the fingerprint of its output.
#[derive(Clone, Debug)]
pub struct Entry<O> {
    pub recording: Recording,
    pub output: O,
}

/// An in-memory action cache with verifying traces: each query key maps to a few entries (for
/// different environments: two branches, two import orders), and a lookup returns the first
/// entry whose reads all still hold. The persistent and shared store (section 8) has the same
/// shape on disk.
pub struct ActionCache<K, O> {
    entries: HashMap<K, Vec<Entry<O>>>,
    pub max_entries_per_key: usize,
}

impl<K: std::hash::Hash + Eq + Clone, O: Clone> Default for ActionCache<K, O> {
    fn default() -> Self {
        ActionCache {
            entries: HashMap::new(),
            max_entries_per_key: 4,
        }
    }
}

/// How a cached query was answered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Hit,
    Miss,
}

impl<K: std::hash::Hash + Eq + Clone, O: Clone> ActionCache<K, O> {
    pub fn lookup(&self, key: &K, source: &dyn ReadSource) -> Option<&Entry<O>> {
        self.entries
            .get(key)?
            .iter()
            .find(|e| e.recording.is_valid(source))
    }

    /// Answers `key` from the cache if a valid entry exists, else runs `compute` in a frame and
    /// stores its result (unless it read something volatile). The most recently used entry
    /// moves first.
    pub fn query(
        &mut self,
        key: K,
        source: &dyn ReadSource,
        compute: impl FnOnce() -> O,
    ) -> (O, Outcome) {
        if let Some(list) = self.entries.get_mut(&key)
            && let Some(i) = list.iter().position(|e| e.recording.is_valid(source))
        {
            let e = list.remove(i);
            let out = e.output.clone();
            list.insert(0, e);
            return (out, Outcome::Hit);
        }
        let (out, recording) = recording(compute);
        if !recording.is_volatile() {
            let list = self.entries.entry(key).or_default();
            list.insert(
                0,
                Entry {
                    recording,
                    output: out.clone(),
                },
            );
            list.truncate(self.max_entries_per_key);
        }
        (out, Outcome::Miss)
    }

    pub fn len(&self) -> usize {
        self.entries.values().map(Vec::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

// ---- The command frames of lean-patches/0070 ---------------------------------------------------

/// Where command recordings are logged (`SLEAN_LOG=record[=<file>]`, one JSON line per command),
/// which also turns recording on; `None` (the default) makes the command hooks identities.
fn record_log() -> Option<&'static slean_base::LogTarget> {
    static LOG: slean_base::sync::OnceLock<Option<slean_base::LogTarget>> =
        slean_base::sync::OnceLock::new();
    LOG.get_or_init(|| slean_base::log("record")).as_ref()
}

/// Debugging names for fingerprints (`SLEAN_DEBUG=record-names`): the text of each name whose
/// fingerprint was computed, shown next to its reads in the `record` log.
static HINTS: PerSession<Option<FxHashMap<Fp, String>>> = PerSession::new();

/// Whether names are kept for the log (`SLEAN_DEBUG=record-names`).
pub fn hints_enabled() -> bool {
    static ON: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("record-names"))
}

/// Keeps `text` as the name of the fingerprint `fp` (when [`hints_enabled`]).
pub fn hint(fp: Fp, text: String) {
    HINTS.with(|g| {
        g.get_or_insert_with(FxHashMap::default).insert(fp, text);
    });
}

/// The name kept for a fingerprint by [`hint`], if any (`SLEAN_DEBUG=record-names`).
pub fn hint_text(fp: Fp) -> Option<String> {
    HINTS.with(|g| g.as_ref()?.get(&fp).cloned())
}

pub fn hint_of(read: &Read) -> Option<String> {
    let key = match read {
        Read::Const { name, .. } | Read::OwnConst { name, .. } | Read::Checked { name, .. } => {
            *name
        }
        Read::Ext { ext }
        | Read::OwnExt { ext }
        | Read::Branch { ext, .. }
        | Read::OwnBranch { ext, .. } => *ext,
        _ => return None,
    };
    HINTS.with(|g| g.as_ref()?.get(&key).cloned())
}

/// One logged command: its byte position, its reads (with what they saw) and its writes.
fn log_line(pos: usize, syntax: Fp, input: Fp, noop: usize, rec: &Recording) -> String {
    let reads: Vec<String> = rec
        .reads
        .iter()
        .map(|(r, fp)| {
            let name = hint_of(r)
                .map(|h| format!(",\"{}\"", h.replace(['"', '\\'], "'")))
                .unwrap_or_default();
            format!(
                "[\"{}\",\"{fp:032x}\"{name}]",
                format!("{r:?}").replace('"', "'")
            )
        })
        .collect();
    let writes: Vec<String> = rec
        .writes
        .iter()
        .map(|w| {
            let how = match w {
                Read::Ext { ext } if rec.opaque.contains(ext) => " opaque",
                Read::Ext { ext } if rec.entries.iter().any(|(e, _)| e == ext) => " entries",
                _ => "",
            };
            let name = hint_of(w).map(|h| format!(" {h}")).unwrap_or_default();
            format!("\"{}{how}{name}\"", format!("{w:?}").replace('"', "'"))
        })
        .collect();
    let key_writes: Vec<String> = rec
        .key_writes
        .iter()
        .map(|(e, k, v)| format!("[\"{e:032x}\",\"{k:032x}\",\"{v:032x}\"]"))
        .collect();
    format!(
        "{{\"pos\":{pos},\"syntax\":\"{syntax:032x}\",\"input\":\"{input:032x}\",\"added\":{},\"noop\":{noop},\"reads\":[{}],\"writes\":[{}],\"key_writes\":[{}],\"whole\":[{}]}}\n",
        rec.added.len(),
        reads.join(","),
        writes.join(","),
        key_writes.join(","),
        rec.whole
            .iter()
            .map(|e| format!("\"{e:032x}\""))
            .collect::<Vec<_>>()
            .join(",")
    )
}

/// A Lean `Nat` argument's value when it is a scalar (`lean_box`), else 0.
fn unbox_nat(o: *mut std::ffi::c_void) -> usize {
    let v = o as usize;
    if v & 1 == 1 { v >> 1 } else { 0 }
}

/// [`syntax_fp`] of a syntax object: what [`CollectedCommand::syntax`] holds, for a consumer
/// matching collected frames to the commands of a snapshot (the language server's fast path,
/// spec 031 FR99).
#[cfg(feature = "keyed")]
pub fn syntax_fp_of(stx: &lean_obj::Obj) -> Fp {
    // SAFETY: `stx` is a live `Lean.Syntax` (the caller's handle keeps it alive for the walk).
    unsafe { syntax_fp(lean_obj::ffi::as_raw(stx).cast()) }
}

/// A fingerprint of a command's `Syntax` without its source positions (`SourceInfo` is
/// skipped), so a command can be matched across edits that move it. Reads Lean's object layout
/// (lean.h, v4.36): an 8-byte header (`m_rc`, `m_cs_sz`, `m_other` = field count, `m_tag`), then
/// the fields; `Syntax` is `missing` (scalar), `node info kind args` (1), `atom info val` (2),
/// `ident info rawVal val preresolved` (3); a `Name` caches its hash after its two fields;
/// arrays (tag 246) hold their size at 8 and elements from 24; strings (249) their byte size at
/// 8 and bytes from 32.
///
/// # Safety
/// `stx` must be a valid `Lean.Syntax`.
pub unsafe fn syntax_fp(stx: *mut std::ffi::c_void) -> Fp {
    unsafe fn tag(o: *const u8) -> u8 {
        unsafe { *o.add(7) }
    }
    unsafe fn field(o: *const u8, i: usize) -> *const u8 {
        unsafe { *(o.add(8 + 8 * i) as *const *const u8) }
    }
    unsafe fn name_hash(n: *const u8) -> u64 {
        if (n as usize) & 1 == 1 {
            slean_base::names::ANONYMOUS_HASH
        } else {
            // SAFETY: a `Name.str` or `Name.num` (two object fields), whose cached hash follows its
            // fields.
            unsafe { *(n.add(8 + 16) as *const u64) }
        }
    }
    unsafe fn string(s: *const u8) -> &'static [u8] {
        // SAFETY: a live string object: its byte size (with the NUL) at 8 and its bytes from 32,
        // alive while the syntax holding it is.
        unsafe {
            let size = *(s.add(8) as *const usize);
            std::slice::from_raw_parts(s.add(32), size.saturating_sub(1))
        }
    }
    unsafe fn walk(o: *const u8, out: &mut Vec<u8>) {
        // SAFETY: `o` is a live `Syntax` node or the scalar `missing` (the caller's contract), its
        // fields as `Syntax`'s constructors declare them.
        unsafe {
            if (o as usize) & 1 == 1 {
                out.push(0);
                return;
            }
            let t = tag(o);
            out.push(t);
            match t {
                1 => {
                    out.extend_from_slice(&name_hash(field(o, 1)).to_le_bytes());
                    let args = field(o, 2);
                    let n = *(args.add(8) as *const usize);
                    out.extend_from_slice(&(n as u64).to_le_bytes());
                    for i in 0..n {
                        walk(*(args.add(24 + 8 * i) as *const *const u8), out);
                    }
                }
                2 => {
                    let s = string(field(o, 1));
                    out.extend_from_slice(&(s.len() as u64).to_le_bytes());
                    out.extend_from_slice(s);
                }
                3 => out.extend_from_slice(&name_hash(field(o, 2)).to_le_bytes()),
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    // SAFETY: this function's contract.
    unsafe { walk(stx as *const u8, &mut out) };
    fp_bytes(&out)
}

thread_local! {
    /// The syntax fingerprints of the commands whose frames are open on this thread, with their
    /// syntax ([`CollectedCommand::is_for`]).
    static COMMANDS: RefCell<Vec<(Fp, StxKeep)>> = const { RefCell::new(Vec::new()) };
}

/// lean-patches/0070's `sleanRecordCommandBegin (pos : @& Nat) (stx : Syntax) : Syntax`: a
/// command starts (a new frame when recording); the identity on `stx`.
///
/// # Safety
/// Called by Lean's compiled `doElab`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_record_command_begin(
    _pos: *mut std::ffi::c_void,
    stx: *mut std::ffi::c_void,
) -> *mut std::ffi::c_void {
    if record_log().is_some() || collecting() {
        // SAFETY: `stx` is the `Syntax` Lean passes, alive for the call.
        let fp = unsafe { syntax_fp(stx) };
        #[cfg(feature = "keyed")]
        let keep: StxKeep = {
            let slot = stx as *mut lean_obj::ffi::lean_object;
            // SAFETY: as above; what's kept is a reference of its own (multi-threaded: a collected
            // command goes to whichever thread reads the stash).
            keep_syntax(unsafe { lean_obj::ffi::borrow::<lean_obj::Obj>(&slot) })
        };
        #[cfg(not(feature = "keyed"))]
        let keep: StxKeep = ();
        begin_command(&keep);
        COMMANDS.with(|c| c.borrow_mut().push((fp, keep)));
    }
    stx
}

/// lean-patches/0070's `sleanRecordCommandEnd (pos : @& Nat) (s : Command.State)`: the command
/// ended (its frame's recording is logged); the identity on `s`.
///
/// # Safety
/// Called by Lean's compiled `doElab`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_record_command_end(
    pos: *mut std::ffi::c_void,
    s: *mut std::ffi::c_void,
) -> *mut std::ffi::c_void {
    let log = record_log();
    if log.is_none() && !collecting() {
        return s;
    }
    let Some(frame) = CURRENT.with(|c| c.borrow_mut().pop()) else {
        return s;
    };
    let (syntax, stx) = COMMANDS.with(|c| c.borrow_mut().pop()).unwrap_or_default();
    // Mutated by the keyed build's state check. (What's collected is the frame, which the command's tasks still write.)
    #[cfg_attr(not(feature = "keyed"), allow(unused_mut))]
    let mut rec = log.is_some().then(|| frame.clone().into_recording());
    // The popped frame's depth, for the typed states it kept (`keyed::write_state`).
    #[cfg(feature = "keyed")]
    let depth = frame_depth() + 1;
    // The typed check of the states the frame kept (`keyed::write_state`), which releases them.
    #[cfg(feature = "keyed")]
    let noop = {
        // SAFETY: `s` is the `Command.State` Lean passes (alive for this call), whose first field,
        // the command's final environment, it holds.
        let env = unsafe { *((s as *const u8).add(8) as *const *mut lean_obj::ffi::lean_object) };
        TYPED_NOOP_CHECK.get().map_or(0, |check| {
            // SAFETY: as above: `env` stays alive for the check.
            check(rec.as_mut(), depth, unsafe {
                lean_obj::ffi::borrow::<lean_obj::Obj>(&env)
            })
        })
    };
    #[cfg(not(feature = "keyed"))]
    let noop = 0;
    #[cfg(feature = "keyed")]
    let of = frame.0.clone();
    if collecting() {
        collected(unbox_nat(pos) as u64, syntax, frame, stx);
    }
    // (behind that: whoever looks for the command finds it in one of the two)
    #[cfg(feature = "keyed")]
    has_ended(&of);
    if let (Some(log), Some(rec)) = (log, rec) {
        let input = finish(syntax, &rec);
        log.write(&log_line(unbox_nat(pos), syntax, input, noop, &rec));
    }
    s
}

/// The command hooks, referenced from binaries so the linker keeps them.
pub fn entry_points() -> [*const (); 2] {
    [
        slean_record_command_begin as *const (),
        slean_record_command_end as *const (),
    ]
}

#[cfg(test)]
mod encoding_tests {
    use super::*;

    /// spec 043 FR4: a recording read back from its bytes is the recording, every kind of read
    /// and every list included; bytes it did not write are refused.
    #[test]
    fn recordings_read_back_from_their_bytes() {
        let reads = [
            Read::Const {
                name: 1,
                part: ConstPart::Body,
            },
            Read::Const {
                name: u128::MAX,
                part: ConstPart::Exists,
            },
            Read::Consts {
                part: ConstPart::Interface,
            },
            Read::Ext { ext: 3 },
            Read::ExtKey { ext: 4, key: 5 },
            Read::Index {
                index: 6,
                path: 7,
                key: 8,
            },
            Read::IndexAll { index: 9, path: 10 },
            Read::Option { name: 11 },
            Read::Realized { for_const: 12 },
            Read::TcCache { key: 14 },
            Read::Source,
            Read::Position,
            Read::FreshIdBase,
            Read::IoFile { path: 15 },
            Read::IoEnv { name: 16 },
            Read::Global { ref_id: 17 },
            Read::Volatile,
            Read::Byte,
            Read::Label,
            Read::Branch { ext: 18, of: 19 },
            Read::OwnConst {
                name: 20,
                part: ConstPart::Kind,
            },
            Read::OwnExt { ext: 21 },
            Read::OwnExtKey { ext: 22, key: 23 },
            Read::Checked {
                name: 24,
                part: ConstPart::Interface,
            },
            Read::OwnBranch { ext: 25, of: 26 },
            Read::AuxNames,
        ];
        let rec = Recording {
            reads: reads
                .iter()
                .enumerate()
                .map(|(i, r)| (*r, i as Fp * 31))
                .collect(),
            writes: vec![Read::Ext { ext: 3 }, Read::ExtKey { ext: 4, key: 99 }],
            added: vec![7, 8],
            entries: vec![(3, 40)],
            opaque: vec![41],
            key_writes: vec![(4, 99, 42)],
            whole: vec![43, 44],
            ..Recording::default()
        };
        let mut bytes = Vec::new();
        rec.encode(&mut bytes);
        Recording::default().encode(&mut bytes);
        let mut input = &bytes[..];
        assert_eq!(Recording::decode(&mut input), Some(rec));
        assert_eq!(Recording::decode(&mut input), Some(Recording::default()));
        assert!(input.is_empty());
        let mut cut = &bytes[..bytes.len() / 2];
        assert_eq!(Recording::decode(&mut cut), None);
        let mut bad = &[1, 0, 0, 0, 99][..];
        assert_eq!(Recording::decode(&mut bad), None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::cell::RefCell;
    use std::collections::HashMap;

    /// Held by a test that collects commands, which are its session's, and all the tests' (they run in none).
    fn collecting() -> slean_base::sync::MutexGuard<'static, ()> {
        static COLLECTING: Mutex<()> = Mutex::new(());
        COLLECTING.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// spec 031 FR96: a keyed read or write names a declaration by the fingerprint of its name
    /// (128-bit BLAKE3, node by node: `N\0` for the anonymous name, then each component over its
    /// parent's fingerprint), the one slean-leanobj's raw `name_fp` and every other recorder use
    /// (`keyed`'s `name_fp` gives these components from a lean-types `Name`). The expected values
    /// are the ones slean-db's `fp` gave before slean-db went (spec 017 DEC-9).
    #[test]
    fn name_keys_are_the_databases() {
        assert_eq!(name_parts_fp(&[]), 0xe3b634cc051117c85676be6f5488298a);
        let n = [Part::Str("Lean"), Part::Str("Environment")];
        assert_eq!(name_parts_fp(&n), 0xf18a98ae961590c7b10c644e497b3569);
        let u = [Part::Str("Mathlib"), Part::Str("αβ.γ")];
        assert_eq!(name_parts_fp(&u), 0x97f6f5d91f4cb09f514e1d0e55734b85);
        let k = [Part::Str("_private"), Part::Num(7)];
        assert_eq!(name_parts_fp(&k), 0xd2cda5f19d76d07f9de1ed20621b774b);
    }

    /// A toy environment: constants with interface and body fingerprints, read through a
    /// recording accessor as the frontend's choke points will.
    #[derive(Default)]
    struct Env {
        consts: RefCell<HashMap<Fp, (Fp, Fp)>>,
    }

    impl Env {
        fn find(&self, name: Fp, part: ConstPart) -> Option<Fp> {
            let r = self.consts.borrow().get(&name).map(|&(i, b)| match part {
                ConstPart::Body => b,
                _ => i,
            });
            record(Read::Const { name, part }, r.unwrap_or(ABSENT));
            r
        }

        fn add(&self, name: Fp, iface: Fp, body: Fp) {
            self.consts.borrow_mut().insert(name, (iface, body));
        }
    }

    impl ReadSource for Env {
        fn fingerprint(&self, read: &Read) -> Option<Fp> {
            match *read {
                Read::Const { name, part } => Some(
                    self.consts
                        .borrow()
                        .get(&name)
                        .map(|&(i, b)| if part == ConstPart::Body { b } else { i })
                        .unwrap_or(ABSENT),
                ),
                _ => None,
            }
        }
    }

    /// spec 043 FR38: a command for which more objects were looked at than there's time for counts as one of whose names a number shows; up to there it doesn't.
    #[test]
    fn a_command_with_too_many_looks_counts_as_one_whose_number_shows() {
        let ((), rec) = recording(|| {
            numbers_from(500);
            (0..4).for_each(|_| numbers_looked_at(MOST_LOOKED_AT / 4));
            assert_eq!(numbers_looked_for(), Some(500));
        });
        assert!(rec.reads.is_empty(), "{:?}", rec.reads);
        let ((), rec) = recording(|| {
            numbers_from(500);
            numbers_looked_at(MOST_LOOKED_AT);
            numbers_looked_at(1);
            assert_eq!(numbers_looked_for(), None);
            numbers_looked_at(u64::MAX);
        });
        let reads: Vec<_> = rec.reads.iter().map(|(read, _)| *read).collect();
        assert_eq!(reads, [Read::FreshIdBase]);
    }

    /// spec 031 FR88: reads in order, each once.
    #[test]
    fn records_in_order_without_duplicates() {
        let env = Env::default();
        env.add(1, 10, 100);
        let ((), rec) = recording(|| {
            env.find(1, ConstPart::Interface);
            env.find(2, ConstPart::Interface); // absent
            env.find(1, ConstPart::Interface); // repeated
            env.find(1, ConstPart::Body);
        });
        assert_eq!(
            rec.reads,
            vec![
                (
                    Read::Const {
                        name: 1,
                        part: ConstPart::Interface
                    },
                    10
                ),
                (
                    Read::Const {
                        name: 2,
                        part: ConstPart::Interface
                    },
                    ABSENT
                ),
                (
                    Read::Const {
                        name: 1,
                        part: ConstPart::Body
                    },
                    100
                ),
            ]
        );
        // Outside a frame nothing is recorded.
        env.find(1, ConstPart::Interface);
    }

    /// Serializes the tests that use the process-wide registries (extension versions, locals).
    static GLOBALS: Mutex<()> = Mutex::new(());

    /// spec 043 FR31: a command that has changed an extension's state, or a key in it, or added a constant, still depends on what was
    /// there, whichever way it changed it.
    #[test]
    fn who_changes_an_extension_still_reads_what_was_there() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_exts();
        let changes: [fn(); 3] = [
            || write_ext(5),
            || write_ext_entry(5, Some(1)),
            || write_ext_key(5, 6, 1),
        ];
        for change in changes {
            let ((), rec) = recording(|| {
                change();
                change();
                record_ext(5);
                record_ext(5);
            });
            assert_eq!(rec.reads, vec![(Read::Ext { ext: 5 }, 0)]);
            let of_it = |w: &&Read| **w == Read::Ext { ext: 5 };
            assert_eq!(rec.writes.iter().filter(of_it).count(), 1);
        }
        // (so with a key, and with a constant: it can have taken back what it did)
        let ((), rec) = recording(|| {
            write_ext_key(5, 6, 1);
            record_ext_key(5, 6);
            const_added(8);
            record_local(8, ConstPart::Body);
        });
        let of_it = Read::Const {
            name: 8,
            part: ConstPart::Body,
        };
        let key = Read::ExtKey { ext: 5, key: 6 };
        assert_eq!(rec.reads, vec![(key, 0), (of_it, 0)]);
        assert_eq!(rec.writes, [key, Read::Ext { ext: 5 }]);
        clear_exts();
    }

    /// spec 043 FR36: a constant that the kernel asks for while it checks something for a branch counts as asked of that branch if it has the constant itself, on another
    /// thread too; and as asked of all that the kernel has if it hasn't, or outside such a check.
    #[test]
    fn what_a_branch_has_itself_is_asked_of_it() {
        let part = ConstPart::Kind;
        let has: Branch = Arc::new(|n| n.downcast_ref::<u32>() == Some(&7));
        let ((), rec) = recording(|| {
            for_a_branch(Some(has), || {
                record_checked(7, part, &7_u32);
                let frame = current_frame().expect("a frame");
                let other = move || with_frame(frame, || record_checked(8, part, &8_u32));
                slean_base::thread::spawn(other).join().unwrap();
            });
            record_checked(9, part, &7_u32);
        });
        let expected = [
            Read::OwnConst { name: 7, part },
            Read::Checked { name: 8, part },
            Read::Checked { name: 9, part },
        ];
        let reads: Vec<Read> = rec.reads.iter().map(|(read, _)| *read).collect();
        assert_eq!(reads, expected);
    }

    /// spec 031 FR88: extension reads see versions; one read before a change and again behind it is one.
    #[test]
    fn extension_reads_see_versions_and_are_recorded_once() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_exts();
        let command = || {
            recording(|| {
                record_ext(5);
                write_ext(5);
                record_ext(5); // (there already)
            })
            .1
        };
        let first = command();
        assert_eq!(first.reads, vec![(Read::Ext { ext: 5 }, 0)]);
        assert_eq!(first.writes, vec![Read::Ext { ext: 5 }]);
        // The version moves when the command finishes, from its inputs.
        let ((), before) = recording(|| record_ext(5));
        assert_eq!(before.reads[0].1, 0);
        finish(1, &first);
        let ((), second) = recording(|| record_ext(5));
        let v = second.reads[0].1;
        assert_ne!(v, 0);
        // Another run of the same command with the same inputs reaches the same version; a
        // different command (syntax) a different one.
        clear_exts();
        finish(1, &command());
        assert_eq!(ext_version(5), v);
        clear_exts();
        finish(2, &command());
        assert_ne!(ext_version(5), v);
        // A write outside any frame moves the version to a value of this process only.
        let w = ext_version(5);
        write_ext(5);
        assert_ne!(ext_version(5), w);
        clear_exts();
    }

    /// spec 031 FR90: entry writes version by content.
    #[test]
    fn entry_writes_version_by_content() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_exts();
        let command = |entry: Fp, opaque: bool| {
            recording(|| {
                write_ext_entry(21, Some(entry));
                if opaque {
                    write_ext(21);
                }
            })
            .1
        };
        // Different commands (syntax 1 and 2) adding the same entry reach the same version.
        finish(1, &command(100, false));
        let v = ext_version(21);
        clear_exts();
        finish(2, &command(100, false));
        assert_eq!(ext_version(21), v);
        // Another entry, another version; an opaque write versions by the command's inputs.
        clear_exts();
        finish(1, &command(101, false));
        assert_ne!(ext_version(21), v);
        clear_exts();
        finish(1, &command(100, true));
        let w = ext_version(21);
        clear_exts();
        finish(2, &command(100, true));
        assert_ne!(ext_version(21), w);
        clear_exts();
    }

    /// spec 031 FR90: other commands see a key's last value in a command, so a key written twice
    /// (a declaration saved before and after its fresh ids are normalized) moves by its final
    /// value only.
    #[test]
    fn key_versions_follow_the_final_value() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        let after = |first: Fp| {
            clear_exts();
            finish(
                5,
                &recording(|| {
                    write_ext_key(30, 1, first);
                    write_ext_key(30, 1, 77);
                })
                .1,
            );
            key_version(30, 1)
        };
        assert_eq!(after(10), after(11));
        clear_exts();
        finish(6, &recording(|| write_ext_key(30, 1, 77)).1);
        let once = key_version(30, 1);
        assert_eq!(after(12), once);
        clear_exts();
    }

    /// spec 031 FR89: a key-by-key read depends on its key only, and on writes that are not key by
    /// key.
    #[test]
    fn keyed_reads_see_only_their_key() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_exts();
        // A command writes key 1 of extension 30; a reader of key 2 is unaffected, a reader of
        // key 1 or of the whole extension sees the change.
        let read = || {
            recording(|| {
                record_ext_key(30, 1);
                record_ext_key(30, 2);
                record_ext(30);
            })
            .1
            .reads
        };
        let before = read();
        let ((), w) = recording(|| write_ext_key(30, 1, 77));
        assert_eq!(
            w.writes,
            vec![Read::ExtKey { ext: 30, key: 1 }, Read::Ext { ext: 30 }]
        );
        finish(5, &w);
        let after = read();
        assert_ne!(after[0], before[0]);
        assert_eq!(after[1], before[1]);
        assert_ne!(after[2], before[2]);
        // The same value written by another command gives the same key version.
        let k = key_version(30, 1);
        clear_exts();
        finish(6, &recording(|| write_ext_key(30, 1, 77)).1);
        assert_eq!(key_version(30, 1), k);
        // A write that is not key by key (a replay, a `modifyState` on the map's state) moves
        // every key's reader; keyed writes did not (key 2 above).
        let before = read();
        finish(7, &recording(|| write_ext_entry(30, Some(5))).1);
        let after = read();
        assert_ne!(after[0], before[0]);
        assert_ne!(after[1], before[1]);
        assert_ne!(after[2], before[2]);
        // ... by content: the same whole write from a fresh start gives the same readings.
        let again = || {
            clear_exts();
            finish(6, &recording(|| write_ext_key(30, 1, 77)).1);
            finish(8, &recording(|| write_ext_entry(30, Some(5))).1);
            read()
        };
        assert_eq!(again(), again());
        clear_exts();
    }

    /// spec 031 FR91: added constants get fingerprints from their command.
    #[test]
    fn added_constants_get_fingerprints_from_their_command() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_locals();
        let command = |reads_seen: Fp| {
            recording(|| {
                record(Read::Option { name: 1 }, reads_seen);
                const_added(9);
            })
            .1
        };
        let rec = command(3);
        assert_eq!(rec.reads, vec![(Read::Option { name: 1 }, 3)]);
        assert_eq!(rec.added, vec![9]);
        assert_eq!(local(9), None);
        let input = finish(7, &rec);
        assert_eq!(input, input_fp(7, &rec));
        let fp = local(9).expect("set by finish");
        // Same inputs, same fingerprint; a different read, a different one.
        clear_locals();
        finish(7, &command(3));
        assert_eq!(local(9), Some(fp));
        clear_locals();
        finish(7, &command(4));
        assert_ne!(local(9), Some(fp));
        clear_locals();
    }

    /// spec 031 FR91: a command's input fingerprint covers the set of its reads, not their order
    /// (the tasks it spawns record into its frame concurrently, FR2).
    #[test]
    fn input_fingerprints_ignore_the_order_of_reads() {
        let rec = |reads: Vec<(Read, Fp)>| Recording {
            reads,
            ..Recording::default()
        };
        let a = (Read::Option { name: 1 }, 10);
        let b = (Read::Ext { ext: 2 }, 20);
        assert_eq!(input_fp(7, &rec(vec![a, b])), input_fp(7, &rec(vec![b, a])));
        assert_ne!(
            input_fp(7, &rec(vec![a, b])),
            input_fp(7, &rec(vec![a, (Read::Ext { ext: 2 }, 21)]))
        );
        assert_ne!(input_fp(7, &rec(vec![a, b])), input_fp(8, &rec(vec![a, b])));
    }

    /// spec 031 FR91: reads of local constants record their fingerprints.
    #[test]
    fn local_constants_are_read_with_their_fingerprints() {
        let _g = GLOBALS.lock().unwrap_or_else(|e| e.into_inner());
        clear_locals();
        set_local(7, 70);
        let ((), rec) = recording(|| {
            record_local(7, ConstPart::Body);
            record_local(8, ConstPart::Exists);
        });
        let part = |p| Read::Const { name: 7, part: p };
        assert_eq!(
            rec.reads,
            vec![
                (part(ConstPart::Body), 70),
                (
                    Read::Const {
                        name: 8,
                        part: ConstPart::Exists
                    },
                    0
                )
            ]
        );
        // Outside a frame nothing is recorded.
        record_local(7, ConstPart::Body);
        clear_locals();
        assert_eq!(local(7), None);
    }

    /// spec 031 FR88: recording happens only inside a frame.
    #[test]
    fn active_only_inside_a_frame() {
        assert!(!active());
        let ((), _) = recording(|| {
            assert!(active());
            let (inner, _) = recording(active);
            assert!(inner);
            assert!(active());
        });
        assert!(!active());
    }

    /// spec 031 FR88: each command's frame is a reader of its own, on every thread that records into
    /// it, so that what a memo computed for one command does not answer the next; what is read while
    /// recording is suppressed is no one's.
    #[test]
    fn each_frame_is_a_reader_of_its_own() {
        let ((), _) = recording(|| {
            let mine = reader();
            assert_ne!(mine, 0);
            assert_eq!(unrecorded(reader), 0);
            let frame = current_frame().expect("inside a frame");
            let (outside, inside) =
                slean_base::thread::spawn(move || (reader(), with_frame(frame, reader)))
                    .join()
                    .unwrap();
            assert_eq!(inside, mine);
            assert_ne!(outside, mine);
            let (nested, _) = recording(reader);
            assert_ne!(nested, mine);
            assert_eq!(reader(), mine);
        });
        let (one, _) = recording(reader);
        let (next, _) = recording(reader);
        assert_ne!(one, next);
    }

    /// spec 031 FR93: a trace stays valid when only unread state changed.
    #[test]
    fn verifying_traces_cut_off_on_unread_changes() {
        let env = Env::default();
        env.add(1, 10, 100);
        env.add(2, 20, 200);
        let mut cache: ActionCache<&str, Fp> = ActionCache::default();
        let mut runs = 0;
        let mut q = |env: &Env, cache: &mut ActionCache<&str, Fp>| {
            cache.query("decl", env, || {
                runs += 1;
                env.find(1, ConstPart::Interface).unwrap()
                    + env.find(5, ConstPart::Exists).unwrap_or(0)
            })
        };
        assert_eq!(q(&env, &mut cache), (10, Outcome::Miss));
        assert_eq!(q(&env, &mut cache), (10, Outcome::Hit));
        // A proof (body) edit of a read constant, and any edit of an unread one: still valid.
        env.add(1, 10, 101);
        env.add(2, 21, 201);
        assert_eq!(q(&env, &mut cache), (10, Outcome::Hit));
        // A negative lookup that now succeeds invalidates.
        env.add(5, 50, 500);
        assert_eq!(q(&env, &mut cache), (60, Outcome::Miss));
        // An interface edit invalidates; going back reuses the older entry.
        env.add(1, 11, 100);
        assert_eq!(q(&env, &mut cache), (61, Outcome::Miss));
        env.add(1, 10, 100);
        assert_eq!(q(&env, &mut cache), (60, Outcome::Hit));
        assert_eq!(runs, 3);
    }

    /// spec 031 FR92: a volatile read is never reused.
    #[test]
    fn volatile_results_are_not_cached() {
        let env = Env::default();
        let mut cache: ActionCache<u8, u8> = ActionCache::default();
        let (_, o) = cache.query(0, &env, || {
            record(Read::Volatile, 0);
            1
        });
        assert_eq!(o, Outcome::Miss);
        assert!(cache.is_empty());
    }

    /// spec 031 FR88: a spawned task records into the spawning command's frame.
    #[test]
    fn tasks_record_into_the_spawning_frame() {
        let ((), rec) = recording(|| {
            record(Read::Option { name: 1 }, 7);
            let frame = current_frame().expect("inside a frame");
            slean_base::thread::spawn(move || {
                with_frame(frame, || record(Read::Option { name: 2 }, 8))
            })
            .join()
            .unwrap();
        });
        assert_eq!(
            rec.reads,
            vec![(Read::Option { name: 1 }, 7), (Read::Option { name: 2 }, 8)]
        );
    }

    /// spec 031 FR88: nested frames record separately.
    #[test]
    fn nested_frames_record_separately() {
        let env = Env::default();
        env.add(1, 10, 100);
        env.add(2, 20, 200);
        let ((), outer) = recording(|| {
            env.find(1, ConstPart::Interface);
            let ((), inner) = recording(|| {
                env.find(2, ConstPart::Interface);
            });
            assert_eq!(inner.reads.len(), 1);
        });
        assert_eq!(outer.reads.len(), 1);
    }

    /// spec 031 FR88: through the runtime's task hooks, a task created in a frame records into it
    /// on the thread that runs it, every time it runs; a task created outside frames, or while
    /// recording is suppressed, carries nothing.
    #[test]
    fn task_hooks_carry_the_spawning_frame() {
        let TaskContextHooks {
            capture,
            enter,
            exit,
            release,
            ..
        } = task_context_hooks();
        assert_eq!(capture(false), 0);
        let ((), rec) = recording(|| {
            record(Read::Option { name: 1 }, 7);
            let token = capture(false);
            assert_ne!(token, 0);
            assert_eq!(unrecorded(|| capture(false)), 0);
            slean_base::thread::spawn(move || {
                for (name, fp) in [(2, 8), (3, 9)] {
                    enter(token);
                    record(Read::Option { name }, fp);
                    exit(token);
                    // Outside the task's run the thread has no frame.
                    assert!(current_frame().is_none());
                }
            })
            .join()
            .unwrap();
            release(token);
        });
        assert_eq!(
            rec.reads,
            vec![
                (Read::Option { name: 1 }, 7),
                (Read::Option { name: 2 }, 8),
                (Read::Option { name: 3 }, 9)
            ]
        );
    }

    /// spec 031 FR99: a collected command keeps its frame until its tasks are done: what a task
    /// records after the command ended is in the command's recording, and the command is settled
    /// only once every task released the frame.
    #[test]
    fn collected_commands_include_their_tasks_late_reads() {
        let _turn = collecting();
        let TaskContextHooks {
            capture,
            enter,
            exit,
            release,
            ..
        } = task_context_hooks();
        push_frame();
        record(Read::Option { name: 1 }, 7);
        let token = capture(false);
        let frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("pushed");
        collected(42, 9, frame, Default::default());
        let cmds = take_collected();
        assert_eq!(cmds.len(), 1);
        assert_eq!((cmds[0].pos, cmds[0].syntax), (42, 9));
        assert!(!cmds[0].settled(), "a task still holds the frame");
        slean_base::thread::spawn(move || {
            enter(token);
            record(Read::Option { name: 2 }, 8);
            exit(token);
            release(token);
        })
        .join()
        .unwrap();
        assert!(cmds[0].settled());
        assert_eq!(
            cmds[0].recording().reads,
            vec![(Read::Option { name: 1 }, 7), (Read::Option { name: 2 }, 8)]
        );
        assert!(take_collected().is_empty());
    }

    /// spec 043 FR19: where only a program's tasks still run of a command, nobody waits for it. Where one that slean's own code made does as well, somebody does, until that has ended. What a program's
    /// task has slean make tasks for is that task's; and a linter's counts for its command, also where each linter is recorded by itself.
    #[test]
    fn a_programs_task_is_nobodys_to_wait_for() {
        let _turn = collecting();
        let hooks = task_context_hooks();
        // (`more`: that task makes another one, not a program's)
        #[derive(Clone, Copy, Debug, PartialEq)]
        enum By {
            Command,
            Linters,
            OneLinter,
        }
        let command = |tasks: &[bool], by: By, more: bool| {
            let makes = || {
                let mut tokens: Vec<usize> = tasks.iter().map(|by| (hooks.capture)(*by)).collect();
                if more {
                    (hooks.enter)(tokens[0]);
                    tokens.push((hooks.capture)(false));
                    (hooks.exit)(tokens[0]);
                }
                tokens
            };
            push_frame();
            if by != By::Command {
                push_frame();
            }
            let tokens = match by {
                By::OneLinter => {
                    let all = current_frame().expect("pushed");
                    all.0.lock().unwrap().lints = Some([1].into());
                    one_linter(&Name::default(), makes).0
                }
                By::Command | By::Linters => makes(),
            };
            let mut frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("pushed");
            if by != By::Command {
                let linter = frame;
                frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("pushed");
                frame.0.lock().unwrap().linters = Some((linter, Arc::new(())));
            }
            collected(1, 1, frame, Default::default());
            (take_collected().pop().expect("collected"), tokens)
        };
        for by in [By::Command, By::Linters, By::OneLinter] {
            for (tasks, more, waits) in [
                (&[][..], false, &[false][..]),
                (&[false], false, &[false, false]),
                (&[true], false, &[true, false]),
                (&[true], true, &[true, true, false]),
                (&[false, true], false, &[false, true, false]),
                (&[true, false], false, &[false, false, false]),
            ] {
                let (c, tokens) = command(tasks, by, more);
                let mut said = vec![c.waits_for_a_program()];
                for token in tokens {
                    assert!(!c.settled());
                    // (while it runs, too)
                    (hooks.enter)(token);
                    assert_eq!(Some(&c.waits_for_a_program()), said.last());
                    (hooks.exit)(token);
                    (hooks.release)(token);
                    said.push(c.waits_for_a_program());
                }
                assert!(c.settled());
                assert_eq!(said, waits, "{tasks:?} {by:?} {more}");
            }
        }
    }

    /// spec 031 FR99, spec 043 FR12: a collected command answers for the very syntax object it was
    /// elaborated for, not an equal one parsed again (a later version's elaboration of the same
    /// text at the same position, or a cancelled version's), and is orphaned once nothing else
    /// holds that syntax (the snapshot that held it is gone).
    #[cfg(feature = "keyed")]
    #[test]
    fn a_collected_command_is_for_its_own_syntax_only() {
        use lean_obj::{LString, Value};
        let _turn = collecting();
        let stx = LString::new("theorem t : True := trivial").into_obj();
        let equal = LString::new("theorem t : True := trivial").into_obj();
        push_frame();
        let frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("pushed");
        collected(0, 1, frame, keep_syntax(&stx));
        let cmds = take_collected();
        assert_eq!(cmds.len(), 1);
        assert!(cmds[0].is_for(&stx));
        assert!(!cmds[0].is_for(&equal));
        assert!(!cmds[0].orphaned());
        drop(stx);
        assert!(cmds[0].orphaned());
    }

    /// spec 043 FR12: a command a splice gave back answers for its moved syntax with the recording
    /// of the command it was, settled from the start, and is orphaned as one elaborated is.
    #[cfg(feature = "keyed")]
    #[test]
    fn a_command_given_back_has_the_recording_of_the_one_it_was() {
        use lean_obj::{LString, Obj, Value};
        // `Syntax.atom .none "t"`
        let stx = Obj::new_ctor(2, [Obj::boxed(2), LString::new("t").into_obj()], 0).finish();
        let ((), rec) = recording(|| record(Read::Option { name: 1 }, 7));
        let given = CollectedCommand::given(42, &stx, Arc::new(rec.clone()));
        assert!(given.is_for(&stx) && given.settled() && !given.orphaned());
        assert_eq!(
            (given.pos, given.recording().reads.clone()),
            (42, rec.reads)
        );
        drop(stx);
        assert!(given.orphaned());
    }

    /// spec 043 FR21: what a command's linters do is a part of its own of the command's recording, in tasks of
    /// theirs too, and one that `#guard_msgs` elaborates has none; a cell the command made is theirs to see
    /// only with it; and a command given back keeps its own part, its number and what it was, with new linters.
    #[cfg(feature = "keyed")]
    #[test]
    fn a_commands_linters_are_a_part_of_its_own() {
        let _turn = collecting();
        use lean_obj::{LString, Obj, Value};
        let atom =
            |t: &str| Obj::new_ctor(2, [Obj::boxed(2), LString::new(t).into_obj()], 0).finish();
        let (stx, inner) = (atom("t"), atom("u"));
        let option = |name| Read::Option { name };
        let command = |stx: &Obj, f: &dyn Fn()| -> Arc<Recording> {
            COMMANDS.with(|c| c.borrow_mut().push((1, keep_syntax(stx))));
            push_frame();
            f();
            let frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("pushed");
            COMMANDS.with(|c| c.borrow_mut().pop());
            collected(0, 1, frame, keep_syntax(stx));
            let c = take_collected().pop().expect("collected");
            assert!(c.settled());
            c.recording()
        };
        assert!(!begin_linters(&stx, || Arc::new(())));
        collect_commands(true);
        let (mine, theirs) = (0x7000_usize, 0x8000_usize);
        let rec = command(&stx, &|| {
            record(option(1), 7);
            cells::shared(mine);
            assert!(!begin_linters(&inner, || Arc::new(())));
            assert!(begin_linters(&stx, || Arc::new(5_u8)));
            let lint = || {
                record(option(2), 8);
                let frame = current_frame().expect("the linters'");
                let task = move || with_frame(frame, || cells::written(theirs, false));
                slean_base::thread::spawn(task).join().unwrap();
            };
            in_linters(lint);
            record(option(3), 9);
        });
        assert_eq!(rec.reads, [(option(1), 7), (option(3), 9)]);
        let linted = rec.linters.as_ref().expect("a part of their own");
        assert_eq!(linted.rec.reads, [(option(2), 8)]);
        assert_eq!(linted.from.downcast_ref::<u8>(), Some(&5));
        assert!(linted.rec.wrote_a_cell() && !rec.wrote_a_cell() && !linted.in_its_cells);
        assert_eq!(Recording::of_all(rec.parts()).reads.len(), 3);

        let again = command(&stx, &|| {
            given_back(&rec);
            assert!(begin_linters(&stx, || Arc::new(6_u8)));
            in_linters(|| cells::read(mine, false));
        });
        assert_eq!((&again.reads, again.frame), (&rec.reads, rec.frame));
        let linted = again.linters.as_ref().expect("a part of their own");
        assert!(linted.rec.reads.is_empty() && linted.in_its_cells);
        assert_ne!(linted.rec.frame, rec.linters.as_ref().unwrap().rec.frame);
        let mut bytes = Vec::new();
        rec.encode(&mut bytes);
        let whole = Recording::decode(&mut bytes.as_slice()).expect("encoded");
        assert_eq!((whole.reads.len(), whole.linters), (3, None));
        collect_commands(false);
    }

    /// spec 043 FR43: a run of a command that goes on from an earlier one of it has read and written what that one did, and what those before that one did, with what they saw. One that gets no snapshot has its own alone. While
    /// somebody still records into the earlier run's frame nobody knows all of it, and of a run that nobody finds nothing is known.
    #[cfg(feature = "keyed")]
    #[test]
    fn a_run_that_goes_on_has_read_what_the_earlier_one_did() {
        let _turn = collecting();
        use lean_obj::{LString, Obj, Value};
        let atom =
            |t: &str| Obj::new_ctor(2, [Obj::boxed(2), LString::new(t).into_obj()], 0).finish();
        let option = |name| Read::Option { name };
        collect_commands(true);
        // (the command `stx` in the place of `old`, and whether its elaborator gets that one's snapshot)
        let run = |stx: &Obj,
                   old: Option<(&Obj, Option<&CollectedCommand>)>,
                   goes: bool,
                   f: &dyn Fn()| {
            begin_command(&keep_syntax(stx));
            let ended = || old?.1.map(CollectedCommand::past);
            begins(stx, old.map(|(old, _)| old), ended);
            if goes {
                goes_on();
            }
            f();
            let frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("begun");
            let of = frame.0.clone();
            collected(0, 1, frame, keep_syntax(stx));
            has_ended(&of);
            drop(of);
            take_collected().pop().expect("collected")
        };
        let [one, two, three, four] = ["1", "2", "3", "4"].map(atom);
        let theirs = 0x9100_usize;
        let first = run(&one, None, false, &|| {
            record(option(1), 7);
            cells::read(theirs, false);
        });
        cells::written(theirs, false);
        let second = run(&two, Some((&one, Some(&first))), true, &|| {
            record(option(2), 8);
            let all = frame_dependencies().expect("the first one is through");
            assert_eq!(all.len(), 3);
            record(option(1), 7);
            cells::read(theirs, false);
        });
        let (of_first, rec) = (first.recording(), second.recording());
        let cell = of_first.reads[1].0;
        // (each once, and of the cell what both saw)
        assert_eq!(
            rec.reads,
            [(option(1), 7), (cell, 0), (option(2), 8), (cell, 1)]
        );
        assert_eq!(rec.earlier, [of_first.frame]);
        assert!(second.is_known() && cells::moved(&rec, false).is_some());
        let alone = run(&two, Some((&one, Some(&first))), false, &|| {
            record(option(2), 8)
        });
        let alone = alone.recording();
        assert_eq!(alone.reads, [(option(2), 8)]);
        assert!(alone.earlier.is_empty());

        // that one goes on from the second, and by it from the first
        let third = run(&three, Some((&two, Some(&second))), true, &|| {
            record(option(3), 9)
        });
        let rec = third.recording();
        assert_eq!(rec.reads.len(), 5);
        assert_eq!(rec.earlier, [of_first.frame, second.recording().frame]);
        // (and one that's given back with new linters has all of that)
        let again = run(&four, None, false, &|| given_back(&rec));
        assert_eq!(again.recording().reads, rec.reads);
        assert_eq!(again.recording().earlier, rec.earlier);

        // nobody finds the run
        let lost = run(&four, Some((&three, None)), true, &|| {});
        assert!(lost.recording().is_volatile());

        // the earlier run is at work, and a task of it still is once its command has ended
        let (tell, told) = slean_base::sync::mpsc::channel::<()>();
        begin_command(&keep_syntax(&one));
        begins(&one, None, || None);
        record(option(4), 1);
        let frame = current_frame().expect("begun");
        let task = slean_base::thread::spawn(move || {
            with_frame(frame, || {
                let _ = told.recv();
                record(option(5), 2);
            });
        });
        let next = {
            let all = CURRENT.with(|c| std::mem::take(&mut *c.borrow_mut()));
            let next = run(&two, Some((&one, None)), true, &|| record(option(6), 3));
            CURRENT.with(|c| *c.borrow_mut() = all);
            next
        };
        record(option(7), 4);
        let frame = CURRENT.with(|c| c.borrow_mut().pop()).expect("begun");
        let of = frame.0.clone();
        collected(0, 1, frame, keep_syntax(&one));
        has_ended(&of);
        drop(of);
        assert!(next.settled() && !next.is_known());
        assert!(next.recording().is_volatile());
        tell.send(()).unwrap();
        task.join().unwrap();
        assert!(next.is_known());
        let rec = next.recording();
        let names = |rec: &Recording| -> Vec<Read> { rec.reads.iter().map(|(r, _)| *r).collect() };
        assert_eq!(names(&rec), [4, 7, 5, 6].map(option));
        assert!(!rec.is_volatile());

        // an error leaves one in the middle: it goes once the next one begins
        let running = || RUNNING.with(|all| all.len());
        begin_command(&keep_syntax(&one));
        begins(&one, None, || None);
        begin_command(&keep_syntax(&two));
        begins(&two, None, || None);
        assert_eq!(running(), 2);
        CURRENT.with(|c| c.borrow_mut().pop()).expect("begun");
        begin_command(&keep_syntax(&three));
        begins(&three, None, || None);
        assert_eq!(running(), 2);
        CURRENT.with(|c| c.borrow_mut().clear());
        run(&four, None, false, &|| {});
        assert_eq!(running(), 0);
        collect_commands(false);
        drop(take_collected());
    }

    /// spec 043 FR22: what a command's parse read is the command's, and no other's.
    #[cfg(feature = "keyed")]
    #[test]
    fn a_command_has_read_what_its_parse_read() {
        let _turn = collecting();
        use lean_obj::{LString, Obj, Value};
        let atom =
            |t: &str| Obj::new_ctor(2, [Obj::boxed(2), LString::new(t).into_obj()], 0).finish();
        let read = |name| record(Read::Option { name }, 7);
        assert!(parsing(|| read(1)).1.is_none());
        collect_commands(true);
        let (one, other) = (atom("t"), atom("t"));
        parsed(&one, parsing(|| read(1)).1);
        parsed(&other, parsing(|| read(2)).1);
        let reads = |stx: &Obj| {
            begin_command(&keep_syntax(stx));
            read(3);
            pop_frame().expect("begun").reads
        };
        let option = |name| (Read::Option { name }, 7);
        assert_eq!(reads(&other), [option(2), option(3)]);
        assert_eq!(reads(&one), [option(1), option(3)]);
        assert_eq!(reads(&one), [option(3)]);
        collect_commands(false);
    }

    /// spec 043 FR27: a value is made of all that its work read, what the command had read or written before too, and in
    /// the tasks it made. Who is given it has read that, and isn't done before the last of these tasks is; nor is who's
    /// given what was made with it meanwhile.
    #[test]
    fn who_is_given_a_value_has_read_what_it_was_made_of() {
        let of = |name, part| Read::Const { name, part };
        let (known, own) = (of(1, ConstPart::Body), of(2, ConstPart::Body));
        let (inner, late) = (of(3, ConstPart::Kind), of(4, ConstPart::Body));
        let read = |r: &Recording| r.reads.iter().map(|(r, _)| *r).collect::<Vec<_>>();
        let ((made, inner_made, task), maker) = recording(|| {
            record(known, 0);
            const_added(2);
            let command = reader();
            let ((inner_made, task), made) = noting(|| {
                assert!(!is_recorded(&known) && reader() != command);
                record(known, 0);
                let (_, inner_made) = noting(|| {
                    record(own, 0);
                    record(inner, 0);
                });
                (inner_made, task_capture(false))
            });
            (made.expect("recorded"), inner_made.expect("recorded"), task)
        });
        assert_eq!(read(&maker), [known, own, inner]);
        let ((), of_inner) = recording(|| given(&inner_made));
        assert_eq!(read(&of_inner), [own, inner]);
        assert!(!inner_made.is_volatile());
        // (one that's made of another is as that is)
        let made_of_it = recording(|| {
            let (_, volatile) = noting(|| record(Read::Volatile, 0));
            let volatile = volatile.expect("recorded");
            noting(|| given(&volatile)).1.expect("recorded")
        });
        assert!(made_of_it.0.is_volatile());

        let (user, next) = (Frame::new(), Frame::new());
        let (_, with_it) = with_frame(user.clone(), || noting(|| given(&made)));
        let with_it = with_it.expect("recorded");
        with_frame(next.clone(), || given(&with_it));
        // (each is made with the other, by a task that ran on: that doesn't keep them waiting)
        task_enter(task);
        given(&with_it);
        task_exit(task);
        assert!(
            !user.settled() && !next.settled(),
            "a task of the work's runs"
        );
        task_enter(task);
        record(late, 0);
        task_exit(task);
        task_release(task);
        for who in [user, next] {
            assert!(who.settled());
            assert_eq!(read(&who.into_recording()), [known, own, inner, late]);
        }

        assert!(noting(|| ()).1.is_none(), "nobody records");
    }
}
