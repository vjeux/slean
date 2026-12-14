//! The on-disk layout of a database file.
//!
//! ```text
//! header (4096 bytes)  magic "SLEANDB1", format version, Lean version and githash,
//!                      section table: (id u32, codec u32, offset u64, len u64) per section
//! sections             4096-byte aligned, little-endian, each stored under its codec
//! ```
//!
//! A section's codec ([`codec`]) says how its bytes are stored: [`codec::RAW`] sections are read
//! in place from the mapping; any other is decoded once when the database is opened, into an
//! owned 16-byte-aligned buffer that its records are read from (spec 018 FR10).
//!
//! A companion proofs file (spec 018 FR8, `slean-db build --proofs=companion`) has the same
//! layout and holds only the proof tier's sections, `PROOF_META` naming the database it belongs
//! to.

use crate::error::{Error, Result};

pub const MAGIC: &[u8; 8] = b"SLEANDB1";
/// 6 (Dec 12, 2026): coded sections (spec 018 FR10), the compact term store (FR11), no level or
/// expression fingerprint tables.
pub const VERSION: u32 = 6;
pub const HEADER_SIZE: usize = 4096;
pub const ALIGN: usize = 4096;
pub const NONE: u32 = u32::MAX;

/// Section ids.
pub mod sec {
    /// A frozen slean-term store (`Frozen::to_bytes`): every name, and the terms of every
    /// type and non-theorem value.
    pub const TERMS: u32 = 1;
    /// [`super::ModuleRec`] per module, in Lean's module order for the roots.
    pub const MODULES: u32 = 2;
    /// (module index, flags) per import, flags: 1 importAll, 2 isExported, 4 isMeta.
    pub const IMPORTS: u32 = 3;
    /// [`super::ConstRec`] per constant record.
    pub const CONSTS: u32 = 4;
    /// Variable-length constant data, `u32`s (see `ConstRec::extra`).
    pub const EXTRA: u32 = 5;
    /// Per `NameId`: first constant record with that name, plus one (0 = none).
    pub const NAME_FIRST: u32 = 6;
    /// `u64` byte offsets of the proof blobs, one more than the number of proofs.
    pub const PROOF_OFFSETS: u32 = 7;
    /// Proof blobs (see `crate::proof`), uncompressed.
    pub const PROOFS: u32 = 8;
    /// Root modules the database was built for (module indices, `u32`).
    pub const ROOTS: u32 = 9;
    /// The proof tier's descriptor ([`crate::proofs::ProofMetaRec`]): whether the proofs are in
    /// this file, in a companion file or left out (spec 018 FR8). A companion file has it too.
    pub const PROOF_META: u32 = 10;
    /// Compressed proof blocks: [`crate::proofs::BlockRec`] per block, and their bytes.
    pub const PROOF_BLOCKS: u32 = 11;
    pub const PROOFS_Z: u32 = 12;
    /// Instance index (`Lean.Meta.instanceExtension`): [`super::InstRec`] per entry, in
    /// module order then entry order.
    pub const INST_ENTRIES: u32 = 20;
    /// The keys of the entries ([`crate::dtree::KeyRec`]).
    pub const INST_KEYS: u32 = 21;
    /// `synthOrder` of the entries (`u32`).
    pub const INST_SYNTH: u32 = 22;
    /// The trie of the global entries ([`crate::dtree::NodeRec`]) and its arrays (`u32`).
    pub const INST_NODES: u32 = 23;
    pub const INST_CHILDREN: u32 = 24;
    pub const INST_VALUES: u32 = 25;
    pub const INST_MODS: u32 = 26;
    pub const INST_ROOTS: u32 = 27;
    /// Default instances (`Lean.Meta.defaultInstanceExtension`): [`super::DefaultRec`].
    pub const INST_DEFAULTS: u32 = 28;
    /// Simp sets: [`super::SimpSetRec`] per set (extensions whose entries are `SimpEntry`s).
    pub const SIMP_SETS: u32 = 30;
    /// [`super::SimpRec`] per entry, set by set, each in module order then entry order.
    pub const SIMP_ENTRIES: u32 = 31;
    pub const SIMP_KEYS: u32 = 32;
    /// Universe parameter names of theorems, theorem names of `toUnfoldThms` (`u32`).
    pub const SIMP_EXTRA: u32 = 33;
    /// The pre and post tries of every set, in shared arrays.
    pub const SIMP_NODES: u32 = 34;
    pub const SIMP_CHILDREN: u32 = 35;
    pub const SIMP_VALUES: u32 = 36;
    pub const SIMP_MODS: u32 = 37;
    pub const SIMP_ROOTS: u32 = 38;
    /// 128-bit fingerprints (`u128`, little-endian) of every name, level and expression of the
    /// term store, by id (0 for unused expression slots).
    pub const FP_NAMES: u32 = 40;
    pub const FP_LEVELS: u32 = 41;
    pub const FP_EXPRS: u32 = 42;
    /// Per constant record: interface fingerprint, then body fingerprint (`u128` each).
    pub const FP_CONSTS: u32 = 43;
    /// `u32`: the fingerprint serialization version (`fp::FP_VERSION`).
    pub const FP_META: u32 = 44;
    /// Extension names (`NameId`, `u32`), in order of first appearance.
    pub const EXT_NAMES: u32 = 45;
    /// Per module: first [`super::ExtArrayRec`] and count (`u32` pairs).
    pub const EXT_MODS: u32 = 46;
    /// [`super::ExtArrayRec`] per module and extension with entries (the module's private part).
    pub const EXT_ARRAYS: u32 = 47;
    /// Fingerprint of every entry (`u128`) of the arrays of the indexed extensions (instances, simp
    /// sets), array by array (an other extension's array has its `hash` only).
    pub const EXT_FPS: u32 = 48;
    /// The import tables ([`crate::imports`]): [`crate::imports::PartRec`] per module part, in
    /// module order (`ModuleRec::parts_off`), their paths, and the `Name.hash` of each data part's
    /// `constNames` (`u64`).
    pub const PARTS: u32 = 60;
    pub const PART_PATHS: u32 = 61;
    pub const PART_HASHES: u32 = 62;
    /// The modules' names, one per line (components joined with `.`), in module order.
    pub const MODULE_NAMES: u32 = 63;
    /// The value store (spec 018 FR12, FR13): its object count (`u32`) and module table, and its
    /// `lens`, `bodies` and `refs` columns (`refs` in [`crate::refcode`]'s coding, stored raw).
    pub const VALUES_MODULES: u32 = 70;
    pub const VALUES_LENS: u32 = 71;
    pub const VALUES_BODIES: u32 = 72;
    pub const VALUES_REFS: u32 = 73;
    /// A delta value store's base (spec 018 FR14): the base store's content id (16 bytes) and object
    /// count (`u32`); the store's objects are numbered after the base's, and its references reach
    /// them.
    pub const VALUES_BASE: u32 = 74;
    /// spec 038 FR6 tier 2: a module's stored proof-term cache entries (perf-meta's blobs, opaque
    /// here), a sorted table of (key, offset, length) then the blobs, stored raw so that a lookup
    /// binary-searches it in place ([`crate::values::ProofCache`]). Not part of the content id.
    pub const VALUES_PROOF_CACHE: u32 = 75;
    /// The Lake hash of each module's part files (`computeBinFileHash`: MurmurHash64A of the bytes,
    /// seed 11, mixed into 1723), per module of the module table: a part count, then each part's
    /// suffix (its index in `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`) and hash,
    /// so that Lake traces a module held natively without decoding it. Not part of the content id.
    pub const VALUES_PART_HASHES: u32 = 76;
}

/// The name of section `id` (as in [`sec`]), for statistics.
pub fn section_name(id: u32) -> &'static str {
    match id {
        sec::TERMS => "TERMS",
        sec::MODULES => "MODULES",
        sec::IMPORTS => "IMPORTS",
        sec::CONSTS => "CONSTS",
        sec::EXTRA => "EXTRA",
        sec::NAME_FIRST => "NAME_FIRST",
        sec::PROOF_OFFSETS => "PROOF_OFFSETS",
        sec::PROOFS => "PROOFS",
        sec::ROOTS => "ROOTS",
        sec::PROOF_META => "PROOF_META",
        sec::PROOF_BLOCKS => "PROOF_BLOCKS",
        sec::PROOFS_Z => "PROOFS_Z",
        sec::INST_ENTRIES => "INST_ENTRIES",
        sec::INST_KEYS => "INST_KEYS",
        sec::INST_SYNTH => "INST_SYNTH",
        sec::INST_NODES => "INST_NODES",
        sec::INST_CHILDREN => "INST_CHILDREN",
        sec::INST_VALUES => "INST_VALUES",
        sec::INST_MODS => "INST_MODS",
        sec::INST_ROOTS => "INST_ROOTS",
        sec::INST_DEFAULTS => "INST_DEFAULTS",
        sec::SIMP_SETS => "SIMP_SETS",
        sec::SIMP_ENTRIES => "SIMP_ENTRIES",
        sec::SIMP_KEYS => "SIMP_KEYS",
        sec::SIMP_EXTRA => "SIMP_EXTRA",
        sec::SIMP_NODES => "SIMP_NODES",
        sec::SIMP_CHILDREN => "SIMP_CHILDREN",
        sec::SIMP_VALUES => "SIMP_VALUES",
        sec::SIMP_MODS => "SIMP_MODS",
        sec::SIMP_ROOTS => "SIMP_ROOTS",
        sec::FP_NAMES => "FP_NAMES",
        sec::FP_LEVELS => "FP_LEVELS",
        sec::FP_EXPRS => "FP_EXPRS",
        sec::FP_CONSTS => "FP_CONSTS",
        sec::FP_META => "FP_META",
        sec::EXT_NAMES => "EXT_NAMES",
        sec::EXT_MODS => "EXT_MODS",
        sec::EXT_ARRAYS => "EXT_ARRAYS",
        sec::EXT_FPS => "EXT_FPS",
        sec::PARTS => "PARTS",
        sec::PART_PATHS => "PART_PATHS",
        sec::PART_HASHES => "PART_HASHES",
        sec::MODULE_NAMES => "MODULE_NAMES",
        sec::VALUES_MODULES => "VALUES_MODULES",
        sec::VALUES_LENS => "VALUES_LENS",
        sec::VALUES_BODIES => "VALUES_BODIES",
        sec::VALUES_REFS => "VALUES_REFS",
        sec::VALUES_BASE => "VALUES_BASE",
        sec::VALUES_PROOF_CACHE => "VALUES_PROOF_CACHE",
        sec::VALUES_PART_HASHES => "VALUES_PART_HASHES",
        _ => "?",
    }
}

/// A module.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ModuleRec {
    pub name: u32,
    pub imports_off: u32,
    pub imports_len: u32,
    pub consts_off: u32,
    pub consts_len: u32,
    /// Bit 0: `ModuleData.isModule`.
    pub flags: u32,
    /// The module's part files in `PARTS`: first, count.
    pub parts_off: u32,
    pub parts_len: u32,
}

/// Constant kinds (`ConstantInfo` constructor order).
pub mod kind {
    pub const AXIOM: u8 = 0;
    pub const DEFN: u8 = 1;
    pub const THM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const REC: u8 = 7;
}

/// `ConstRec::flags`.
pub mod flag {
    pub const UNSAFE: u8 = 1;
    pub const IS_REC: u8 = 2;
    pub const IS_REFLEXIVE: u8 = 4;
    pub const K: u8 = 8;
}

/// `ConstRec::vis`: which parts of its module hold this version of the constant.
pub mod vis {
    /// The private part (`.olean.private`, or the only part of a non-`module` file).
    pub const PRIVATE: u8 = 1;
    /// The exported part (`.olean` of a `module` file).
    pub const EXPORTED: u8 = 2;
}

/// A constant (one version of it: a module's exported and private parts can differ).
///
/// `extra` points into the `EXTRA` section: the universe parameter names
/// (`n, names...`), then per kind:
/// - definition, theorem, opaque: `n, all...`
/// - inductive: `numParams, numIndices, n, all..., n, ctors..., numNested`
/// - constructor: `induct, cidx, numParams, numFields`
/// - recursor: `n, all..., numParams, numIndices, numMotives, numMinors, n, (ctor, nfields, rhs)...`
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ConstRec {
    /// `NameId`.
    pub name: u32,
    pub module: u32,
    /// `ExprId` of the type.
    pub ty: u32,
    /// Definitions and opaques: `ExprId` of the value; theorems: proof index; else `NONE`.
    pub value: u32,
    pub extra: u32,
    /// Next record with the same name, or `NONE`.
    pub next: u32,
    /// `ReducibilityHints.regular` height.
    pub hints: u32,
    pub kind: u8,
    pub flags: u8,
    /// Definitions: safety (0 unsafe, 1 safe, 2 partial) | hints kind << 2 (0 opaque,
    /// 1 abbrev, 2 regular). Quotients: kind.
    pub misc: u8,
    pub vis: u8,
}

const _: () = assert!(std::mem::size_of::<ConstRec>() == 32);
const _: () = assert!(std::mem::size_of::<ModuleRec>() == 32);

pub fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Raw bytes of plain `#[repr(C)]` records.
pub fn records_bytes<T: Copy>(v: &[T]) -> Vec<u8> {
    let size = std::mem::size_of_val(v);
    // SAFETY: `T` is a padding-free `#[repr(C)]` record of integers (asserted sizes).
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, size) }.to_vec()
}

/// View `b` as records of `T`.
pub fn records<T: Copy>(b: &[u8]) -> Result<&[T]> {
    let size = std::mem::size_of::<T>();
    if b.len() % size != 0 || b.as_ptr() as usize % std::mem::align_of::<T>() != 0 {
        return Err(Error::Corrupt("misaligned record section".into()));
    }
    // SAFETY: aligned, in bounds, and every bit pattern is a valid `T` (integers only).
    Ok(unsafe { std::slice::from_raw_parts(b.as_ptr() as *const T, b.len() / size) })
}

/// Assemble a database file from its sections, every one [`codec::RAW`].
pub fn assemble(lean_version: &str, githash: &str, sections: &[(u32, Vec<u8>)]) -> Vec<u8> {
    let coded: Vec<(u32, u32, &[u8])> = sections
        .iter()
        .map(|(id, d)| (*id, codec::RAW, &d[..]))
        .collect();
    assemble_coded(lean_version, githash, &coded)
}

/// Assemble a database file from its sections: (id, codec, bytes stored under that codec).
pub fn assemble_coded(
    lean_version: &str,
    githash: &str,
    sections: &[(u32, u32, &[u8])],
) -> Vec<u8> {
    let mut out =
        Vec::with_capacity(HEADER_SIZE + sections.iter().map(|s| s.2.len() + ALIGN).sum::<usize>());
    out.extend_from_slice(MAGIC);
    put_u32(&mut out, VERSION);
    put_u32(&mut out, 0);
    let field = |s: &str, n: usize, out: &mut Vec<u8>| {
        let b = s.as_bytes();
        let k = b.len().min(n);
        out.extend_from_slice(&b[..k]);
        out.resize(out.len() + n - k, 0);
    };
    field(lean_version, 40, &mut out);
    field(githash, 40, &mut out);
    put_u32(&mut out, sections.len() as u32);
    let table = out.len();
    out.resize(table + 24 * sections.len(), 0);
    assert!(out.len() <= HEADER_SIZE, "too many sections");
    out.resize(HEADER_SIZE, 0);
    for (i, (id, codec, data)) in sections.iter().enumerate() {
        out.resize(out.len().next_multiple_of(ALIGN), 0);
        let off = out.len() as u64;
        let t = table + 24 * i;
        out[t..t + 4].copy_from_slice(&id.to_le_bytes());
        out[t + 4..t + 8].copy_from_slice(&codec.to_le_bytes());
        out[t + 8..t + 16].copy_from_slice(&off.to_le_bytes());
        out[t + 16..t + 24].copy_from_slice(&(data.len() as u64).to_le_bytes());
        out.extend_from_slice(data);
    }
    out
}

/// The header flag of a packed file ([`assemble_packed`]).
pub const FLAG_PACKED: u32 = 1;

/// spec 038 FR1: a file of `sections` as [`assemble_coded`] writes one, but packed: flagged, its
/// header only as long as its section table and its sections following it unaligned (a module's own
/// `.slean` under the local profile: a small module's file 7 times smaller than with each section on
/// its own page). It is read ([`crate::values::of_file`]), never mapped as a database.
pub fn assemble_packed(
    lean_version: &str,
    githash: &str,
    sections: &[(u32, u32, &[u8])],
) -> Vec<u8> {
    let mut out = assemble_coded(lean_version, githash, &[]);
    out.truncate(100);
    out[12..16].copy_from_slice(&FLAG_PACKED.to_le_bytes());
    out[96..100].copy_from_slice(&(sections.len() as u32).to_le_bytes());
    let table = out.len();
    out.resize(table + 24 * sections.len(), 0);
    for (i, (id, codec, data)) in sections.iter().enumerate() {
        let off = out.len() as u64;
        let t = table + 24 * i;
        out[t..t + 4].copy_from_slice(&id.to_le_bytes());
        out[t + 4..t + 8].copy_from_slice(&codec.to_le_bytes());
        out[t + 8..t + 16].copy_from_slice(&off.to_le_bytes());
        out[t + 16..t + 24].copy_from_slice(&(data.len() as u64).to_le_bytes());
        out.extend_from_slice(data);
    }
    out
}

/// The parsed header: Lean version, githash, and section ranges by id (with their codecs).
pub struct Header {
    pub lean_version: String,
    pub githash: String,
    pub sections: Vec<(u32, std::ops::Range<usize>)>,
    /// The codec of each section, in the order of `sections`.
    pub codecs: Vec<u32>,
    /// A packed file ([`assemble_packed`]): its sections follow its section table unaligned, to be
    /// read, not mapped.
    pub packed: bool,
}

pub fn parse_header(b: &[u8]) -> Result<Header> {
    if b.len() < 100 || &b[..8] != MAGIC {
        return Err(Error::Corrupt("not a slean database".into()));
    }
    let u32_at = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let u64_at = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
    if u32_at(8) != VERSION {
        return Err(Error::Corrupt(format!(
            "database format version {} (this build reads {VERSION})",
            u32_at(8)
        )));
    }
    let cstr = |s: &[u8]| {
        let end = s.iter().position(|&c| c == 0).unwrap_or(s.len());
        String::from_utf8_lossy(&s[..end]).into_owned()
    };
    let packed = u32_at(12) & FLAG_PACKED != 0;
    if !packed && b.len() < HEADER_SIZE {
        return Err(Error::Corrupt("not a slean database".into()));
    }
    let lean_version = cstr(&b[16..56]);
    let githash = cstr(&b[56..96]);
    let n = u32_at(96) as usize;
    let table = 100;
    if table + 24 * n > HEADER_SIZE || table + 24 * n > b.len() {
        return Err(Error::Corrupt("section table".into()));
    }
    let mut sections = Vec::with_capacity(n);
    let mut codecs = Vec::with_capacity(n);
    for i in 0..n {
        let t = table + 24 * i;
        let id = u32_at(t);
        codecs.push(u32_at(t + 4));
        let off = u64_at(t + 8) as usize;
        let len = u64_at(t + 16) as usize;
        if (!packed && off % ALIGN != 0) || off.checked_add(len).is_none_or(|e| e > b.len()) {
            return Err(Error::Corrupt(format!("section {id} out of bounds")));
        }
        sections.push((id, off..off + len));
    }
    Ok(Header {
        lean_version,
        githash,
        sections,
        codecs,
        packed,
    })
}

/// An instance entry (`InstanceEntry`, with its module and position).
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct InstRec {
    pub module: u32,
    /// Position among the module's entries of the extension.
    pub index: u32,
    /// `ExprId` of `val`.
    pub val: u32,
    pub priority: u32,
    /// `NameId` of `globalName?`, or `NONE`.
    pub global_name: u32,
    /// `NameId` of the namespace of a scoped entry, or `NONE` for a global one.
    pub scoped: u32,
    pub keys: u32,
    pub nkeys: u32,
    pub synth: u32,
    pub nsynth: u32,
    /// `AttributeKind`: 0 global, 1 local, 2 scoped.
    pub attr_kind: u8,
    /// [`vis`] bits: which parts of the module hold the entry.
    pub vis: u8,
    pub _pad: u16,
    pub _pad2: u32,
}

/// A default instance (`DefaultInstanceEntry`, with its module and position).
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct DefaultRec {
    pub module: u32,
    pub index: u32,
    pub class_name: u32,
    pub instance_name: u32,
    pub priority: u32,
    pub vis: u32,
}

const _: () = assert!(std::mem::size_of::<InstRec>() == 48);
const _: () = assert!(std::mem::size_of::<DefaultRec>() == 24);

/// A simp set: its extension's name, its entries, and the root ranges of its tries.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct SimpSetRec {
    pub name: u32,
    pub first: u32,
    pub count: u32,
    pub pre_roots: u32,
    pub npre: u32,
    pub post_roots: u32,
    pub npost: u32,
    pub _pad: u32,
}

/// `SimpRec::kind`.
pub mod simp_kind {
    pub const THM: u8 = 0;
    pub const TO_UNFOLD: u8 = 1;
    pub const TO_UNFOLD_THMS: u8 = 2;
}

/// `SimpRec::flags`.
pub mod simp_flag {
    pub const POST: u8 = 1;
    pub const PERM: u8 = 2;
    pub const RFL: u8 = 4;
    pub const BACKWARD_RFL: u8 = 8;
    /// `Origin.decl` fields.
    pub const ORIGIN_POST: u8 = 16;
    pub const ORIGIN_INV: u8 = 32;
}

/// A simp entry (`SimpEntry`). Theorems: proof, priority, flags, origin (kind 0 decl, 1 fvar,
/// 3 other; `name` is its name), keys, universe parameters in `extra`. `toUnfold`: `name`.
/// `toUnfoldThms`: `name` and the theorems in `extra`.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct SimpRec {
    pub set: u32,
    pub module: u32,
    pub index: u32,
    pub kind: u8,
    pub origin_kind: u8,
    pub flags: u8,
    pub _pad: u8,
    pub proof: u32,
    pub priority: u32,
    pub name: u32,
    pub scoped: u32,
    pub keys: u32,
    pub nkeys: u32,
    pub extra: u32,
    pub nextra: u32,
}

const _: () = assert!(std::mem::size_of::<SimpSetRec>() == 32);
const _: () = assert!(std::mem::size_of::<SimpRec>() == 48);

/// One module's entries of one extension (`count` of them): `hash` is `fp::ext_entries_fp` of
/// their fingerprints; for an indexed extension (instances, simp sets) they are
/// `EXT_FPS[first..first + count]`, for any other `first` is `NONE` (not stored).
#[derive(Clone, Copy, Debug, Default)]
#[repr(C)]
pub struct ExtArrayRec {
    pub module: u32,
    /// Index into `EXT_NAMES`.
    pub ext: u32,
    pub first: u32,
    pub count: u32,
    pub hash: u128,
}

const _: () = assert!(std::mem::size_of::<ExtArrayRec>() == 32);

/// Section codecs: the second field of a section's entry in the header's table (spec 018 FR10).
pub mod codec {
    /// The section's bytes as they are, read in place from the mapping.
    pub const RAW: u32 = 0;
    /// One zstd frame of the section's bytes (`ruzstd`), decoded when the database is opened.
    pub const ZSTD: u32 = 1;
    /// The term store's compact form (`slean_term::Frozen::to_compact`) in one zstd frame: `TERMS`
    /// only. A database with it is a compact database (spec 018 FR11), unpacked before use.
    pub const COMPACT_TERMS: u32 = 2;
    /// Brotli (the `brotli` crate, quality 11, window 2^24) in independent chunks of at most
    /// [`super::BROTLI_CHUNK`] bytes, encoded and decoded in parallel: `raw length: u64 | chunk
    /// size: u32 | chunk count: u32 | each chunk's stored length: u32 | the chunks`. The value
    /// store's lens, bodies and module table (spec 018 FR10), which it stores ~3.5x smaller than
    /// ruzstd's only encoder.
    pub const BROTLI: u32 = 3;
    /// The term store's compact form under [`BROTLI`]: `TERMS` only, as [`COMPACT_TERMS`] is (a
    /// compact database, spec 018 FR11), ~36% smaller on Mathlib (Dec 13).
    pub const COMPACT_TERMS_BROTLI: u32 = 4;
}

/// The most bytes one [`codec::BROTLI`] chunk holds.
pub const BROTLI_CHUNK: usize = 8 << 20;

/// [`codec::BROTLI`]'s encoding: chunks compressed in parallel at quality 11.
fn brotli_encode(raw: &[u8]) -> Vec<u8> {
    brotli_encode_in(raw, BROTLI_CHUNK)
}

fn brotli_encode_in(raw: &[u8], chunk: usize) -> Vec<u8> {
    use rayon::prelude::*;
    use std::io::Write;
    let chunks: Vec<&[u8]> = raw.chunks(chunk).collect();
    let coded: Vec<Vec<u8>> = chunks
        .par_iter()
        .map(|c| {
            let mut out = Vec::with_capacity(c.len() / 4);
            {
                let mut w = brotli::CompressorWriter::new(&mut out, 1 << 16, 11, 24);
                w.write_all(c).expect("writing to a Vec");
            }
            out
        })
        .collect();
    let mut out =
        Vec::with_capacity(16 + 4 * coded.len() + coded.iter().map(Vec::len).sum::<usize>());
    out.extend_from_slice(&(raw.len() as u64).to_le_bytes());
    out.extend_from_slice(&(chunk as u32).to_le_bytes());
    out.extend_from_slice(&(coded.len() as u32).to_le_bytes());
    for c in &coded {
        out.extend_from_slice(&(c.len() as u32).to_le_bytes());
    }
    for c in &coded {
        out.extend_from_slice(c);
    }
    out
}

/// [`codec::BROTLI`]'s decoding, chunks in parallel straight into the mapping.
fn brotli_decode(stored: &[u8]) -> std::result::Result<Decoded, String> {
    use rayon::prelude::*;
    use std::io::Read;
    let word = |at: usize, n: usize| -> std::result::Result<u64, String> {
        let b = stored.get(at..at + n).ok_or("shorter than its header")?;
        let mut x = [0u8; 8];
        x[..n].copy_from_slice(b);
        Ok(u64::from_le_bytes(x))
    };
    let len = usize::try_from(word(0, 8)?).map_err(|e| e.to_string())?;
    let chunk = word(8, 4)? as usize;
    let count = word(12, 4)? as usize;
    if chunk == 0 || count != len.div_ceil(chunk) {
        return Err(format!("{count} chunks of {chunk} bytes for {len} bytes"));
    }
    let mut at = 16 + 4 * count;
    let mut parts = Vec::with_capacity(count);
    for i in 0..count {
        let n = word(16 + 4 * i, 4)? as usize;
        parts.push(stored.get(at..at + n).ok_or("a chunk past the section")?);
        at += n;
    }
    if at != stored.len() {
        return Err("bytes after its last chunk".into());
    }
    if len == 0 {
        return Decoded::new(&[]).map_err(|e| e.to_string());
    }
    let mut m = memmap2::MmapMut::map_anon(len).map_err(|e| e.to_string())?;
    m[..]
        .par_chunks_mut(chunk)
        .zip(parts.par_iter())
        .try_for_each(|(dst, src)| -> std::result::Result<(), String> {
            let mut d = brotli::Decompressor::new(*src, 1 << 16);
            d.read_exact(dst).map_err(|e| e.to_string())?;
            if d.read(&mut [0u8; 1]).map_err(|e| e.to_string())? != 0 {
                return Err("a chunk longer than its share".into());
            }
            Ok(())
        })?;
    let map = m.make_read_only().map_err(|e| e.to_string())?;
    Ok(Decoded { map, len })
}

/// A decoded section: its bytes in a page-aligned anonymous mapping, so that its records (`u128`
/// fingerprints included) are read in place as a mapped section's are.
pub struct Decoded {
    map: memmap2::Mmap,
    len: usize,
}

impl Decoded {
    pub fn new(bytes: &[u8]) -> Result<Decoded> {
        let mut m = memmap2::MmapMut::map_anon(bytes.len().max(1))
            .map_err(|e| Error::Corrupt(format!("decoded section: {e}")))?;
        m[..bytes.len()].copy_from_slice(bytes);
        let map = m
            .make_read_only()
            .map_err(|e| Error::Corrupt(format!("decoded section: {e}")))?;
        Ok(Decoded {
            map,
            len: bytes.len(),
        })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.map[..self.len]
    }
}

/// A section's bytes stored under `codec`.
pub fn encode_section(codec: u32, raw: &[u8]) -> Vec<u8> {
    match codec {
        codec::ZSTD => {
            ruzstd::encoding::compress_to_vec(raw, ruzstd::encoding::CompressionLevel::Fastest)
        }
        codec::BROTLI => brotli_encode(raw),
        _ => raw.to_vec(),
    }
}

/// The bytes of section `id`, stored under `codec`.
pub fn decode_section(id: u32, codec: u32, stored: &[u8]) -> Result<Decoded> {
    use std::io::Read;
    let corrupt = |e: &dyn std::fmt::Display| Error::Corrupt(format!("section {id}: {e}"));
    match codec {
        codec::ZSTD => {
            // The frame's header gives its size: decode straight into the mapping.
            let mut probe: &[u8] = stored;
            let mut fd = ruzstd::decoding::FrameDecoder::new();
            fd.init(&mut probe).map_err(|e| corrupt(&e))?;
            let size = fd.content_size() as usize;
            let mut dec =
                ruzstd::decoding::StreamingDecoder::new(stored).map_err(|e| corrupt(&e))?;
            if size > 0 {
                let mut m = memmap2::MmapMut::map_anon(size).map_err(|e| corrupt(&e))?;
                dec.read_exact(&mut m[..]).map_err(|e| corrupt(&e))?;
                if dec.read(&mut [0u8; 1]).map_err(|e| corrupt(&e))? != 0 {
                    return Err(corrupt(&"longer than its frame header says"));
                }
                let map = m.make_read_only().map_err(|e| corrupt(&e))?;
                return Ok(Decoded { map, len: size });
            }
            let mut out = Vec::new();
            dec.read_to_end(&mut out).map_err(|e| corrupt(&e))?;
            Decoded::new(&out)
        }
        codec::BROTLI => brotli_decode(stored).map_err(|e| corrupt(&e)),
        codec::RAW => Err(corrupt(&"raw sections are read in place")),
        _ => Err(corrupt(&format!("unknown codec {codec}"))),
    }
}

#[cfg(test)]
mod codec_tests {
    use super::*;

    /// spec 018 FR10: a brotli section decodes to its bytes across its chunks (the last one short),
    /// an empty one too, and a truncated or padded one is refused.
    #[test]
    fn brotli_sections_round_trip_in_chunks() {
        let raw: Vec<u8> = (0..10_000u32)
            .flat_map(|i| (i % 251).to_le_bytes())
            .collect();
        let stored = brotli_encode_in(&raw, 4096);
        assert!(stored.len() < raw.len() / 4, "{} bytes", stored.len());
        let d = decode_section(72, codec::BROTLI, &stored).unwrap();
        assert_eq!(d.as_bytes(), &raw[..]);
        let empty = brotli_encode_in(&[], 4096);
        assert!(
            decode_section(72, codec::BROTLI, &empty)
                .unwrap()
                .as_bytes()
                .is_empty()
        );
        assert!(decode_section(72, codec::BROTLI, &stored[..stored.len() - 1]).is_err());
        let mut padded = stored.clone();
        padded.push(0);
        assert!(decode_section(72, codec::BROTLI, &padded).is_err());
        let mut wrong = stored.clone();
        wrong[8..12].fill(0);
        assert!(
            decode_section(72, codec::BROTLI, &wrong).is_err(),
            "a zero chunk size"
        );
    }

    /// spec 018 FR10: a zstd section decodes to its bytes, 16-byte aligned, and an unknown codec
    /// is refused.
    #[test]
    fn coded_sections_decode_aligned() {
        let raw: Vec<u8> = (0..10_000u32)
            .flat_map(|i| (i % 97).to_le_bytes())
            .collect();
        let stored = encode_section(codec::ZSTD, &raw);
        assert!(stored.len() < raw.len());
        let d = decode_section(7, codec::ZSTD, &stored).unwrap();
        assert_eq!(d.as_bytes(), &raw[..]);
        assert_eq!(d.as_bytes().as_ptr() as usize % 16, 0);
        assert!(records::<u128>(&d.as_bytes()[..9984]).is_ok());
        assert!(decode_section(7, 9, &stored).is_err());
    }
}
