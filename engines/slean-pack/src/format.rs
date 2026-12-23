//! The on-disk layout of a slean pack (spec 017 DEC-9): the header, the directory, the section
//! kinds and the row schemas every table follows.
//!
//! A pack is little-endian. Its first [`HEADER_LEN`] bytes are the header, then `bases` entries
//! of [`BASE_LEN`] bytes each, then `sections` directory entries of [`DIR_ENTRY_LEN`] bytes each,
//! then the sections, each starting on a [`SECTION_ALIGN`] boundary. A reference is a row index
//! of a table, checked against that table's row count where it is read; within a table a row
//! references only earlier rows (children first); a layered pack numbers its rows after its
//! bases' rows. Nothing on disk is an address.

/// The first 8 bytes of every pack.
pub const MAGIC: [u8; 8] = *b"SLEANPK\x01";
/// The format revision this crate reads and writes.
pub const REVISION: u32 = 2;
/// The header's length.
pub const HEADER_LEN: usize = 128;
/// Where in the header the number of the slean that made the pack is (spec 017 FR73, 16 bytes).
pub const MADE_AT: usize = 88;
/// One base entry's length: content id (32) and the base's row counts of the shared tables.
pub const BASE_LEN: usize = 64;
/// One directory entry's length.
pub const DIR_ENTRY_LEN: usize = 64;
/// Every section starts on this boundary (a cache line: the whole file is mapped once, and rows
/// are read in place).
pub const SECTION_ALIGN: usize = 64;

/// What a pack holds: its profile (spec 017 DEC-9).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Profile {
    /// One module, as `lean -o` writes it: its levels in exported, server, private order.
    Module = 0,
    /// A library merged and deduplicated, with name indexes, self-contained (DEC-9: no layering, no
    /// startup snapshots).
    Package = 1,
    /// The IR parts of one module: what `leanir` writes in the `.ir` of a module whose code is generated after its own
    /// pack is written, and, the first of them alone, in its `.ir.sig` (spec 017 FR46). No reader of modules takes one.
    Code = 2,
}

/// How a section's bytes are stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Codec {
    /// The rows as they are read: mapped in place.
    Raw = 0,
    /// Structural columns in zstd frames (perf-db's compact codec); unpacks to `Raw`.
    Compact = 1,
}

/// A module's level, as Lean's `OLeanLevel` plus the IR parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Level {
    /// `.olean`: the exported level.
    Exported = 0,
    /// `.olean.server`.
    Server = 1,
    /// `.olean.private`.
    Private = 2,
    /// `.ir.sig` and `.ir`.
    Ir = 3,
}

/// The kinds of sections. Each table kind's rows follow [`schema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u16)]
pub enum SectionKind {
    /// Names: slean-term's 24-byte `NameNode` rows.
    Name = 1,
    /// Generic closure-free values: [`ValueRow`]s.
    Value = 2,
    /// The values' field references: u64 [`Ref`]s.
    ValueRefs = 3,
    /// The values' scalar bytes.
    ValueScalars = 4,
    /// Id lists (names of `all`, `ctors`, level parameters): u32 offsets then u32 ids.
    List = 5,
    /// Typed constants: [`ConstRow`]s.
    Const = 6,
    /// Modules: [`ModuleRow`]s.
    Module = 7,
    /// The name index of the modules and the constants (package packs).
    Index = 8,
    /// The name index of the IR declarations.
    IrIndex = 9,
    /// Universe levels: slean-term's 24-byte `LevelNode` rows.
    Level = 12,
    /// Expressions: slean-term's 16-byte `ExprNode` rows, then their cold fields' table (spec 017
    /// DEC-11, `slean_term::rows`); the 24-byte rows of packs written before it, told apart by
    /// the section's length, are still read.
    Expr = 13,
    /// Strings: offsets, then UTF-8 bytes.
    Str = 14,
    /// Level lists: offsets, then u32 level ids.
    Levels = 15,
    /// Big naturals: offsets, then little-endian magnitudes.
    Nat = 16,
    /// Metadata maps: offsets, then one record per `KVMap`.
    MData = 17,
    /// Syntax trees inside metadata: offsets, then one record per node.
    Syntax = 18,
    /// The module files' part headers (the stock adapter writes them back as they were).
    Parts = 19,
    /// spec 017 FR48 tier 2: the proof-term cache entries a module's elaboration stored.
    ProofCache = 20,
    /// spec 017 FR50: Lake's hashes of a module pack's part files (`computeBinFileHash` of each
    /// `.olean`, `.olean.server`, `.olean.private`, `.ir.sig` and `.ir`), taken from the bytes
    /// `lean -o` saved: [`crate::records::part_hashes_record`]'s layout.
    PartHashes = 21,
    /// spec 017 DEC-10, FR60: Lake's records of the modules the pack holds (their build traces and
    /// artifacts' hashes: [`crate::lake_traces`]'s layout), always the pack's last section; a module
    /// pack's is empty as `lean -o` writes it, filled in place when Lake writes them.
    LakeTraces = 22,
    /// spec 017 DEC-10, FR62: the `.ilean` files of the modules the pack holds ([`crate::ilean`]'s
    /// layout), before `LakeTraces`.
    Ilean = 23,
    /// spec 017 FR69: the C of the module whose own pack this is ([`crate::c_text`]'s layout),
    /// between `Ilean` and `LakeTraces`.
    CText = 24,
}

impl SectionKind {
    /// spec 017 DEC-10 item 4: whether a pack's content id covers sections of this kind: its
    /// Lean-semantic ones, not Lake's records nor the proofs its elaboration cached.
    pub fn in_content_id(self) -> bool {
        !matches!(
            self,
            SectionKind::ProofCache
                | SectionKind::LakeTraces
                | SectionKind::Ilean
                | SectionKind::CText
        )
    }
}

/// A reference held in a value's field: its space in the top byte, its index below.
///
/// `Scalar` holds a boxed Lean scalar (the field was `lean_box(n)`); every other space is a row
/// index of that table, checked against the table's length where it is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ref {
    /// A boxed scalar: the unboxed value.
    Scalar(u64),
    /// A row of the value table.
    Value(u32),
    /// A name of the term store.
    Name(u32),
    /// A level of the term store.
    Level(u32),
    /// An expression of the term store.
    Expr(u32),
    /// A string of the term store.
    Str(u32),
    /// A big natural (a value row of kind `NAT`).
    Nat(u32),
}

impl Ref {
    const SCALAR: u64 = 0x7f;
    const VALUE: u64 = 1;
    const NAME: u64 = 2;
    const LEVEL: u64 = 3;
    const EXPR: u64 = 4;
    const STR: u64 = 5;
    const NAT: u64 = 6;

    /// The boxed scalar `v`, if it is one: a word keeps its low 63 bits (spec 017 FR71: a number
    /// of 2^63 or more would read as another).
    pub fn scalar(v: u64) -> Option<Ref> {
        (v < 1 << 63).then_some(Ref::Scalar(v))
    }

    /// The 64-bit encoding: a scalar is its 63-bit value with the top bit set (a boxed Lean
    /// scalar is below 2^63: [`Ref::scalar`]); any other space is in bits 56..63, the index below.
    pub fn encode(self) -> u64 {
        let (space, v) = match self {
            Ref::Scalar(v) => {
                debug_assert!(v < 1 << 63);
                return (1 << 63) | v;
            }
            Ref::Value(i) => (Self::VALUE, i as u64),
            Ref::Name(i) => (Self::NAME, i as u64),
            Ref::Level(i) => (Self::LEVEL, i as u64),
            Ref::Expr(i) => (Self::EXPR, i as u64),
            Ref::Str(i) => (Self::STR, i as u64),
            Ref::Nat(i) => (Self::NAT, i as u64),
        };
        debug_assert!(v < 1 << 56);
        (space << 56) | v
    }

    /// Decodes [`Ref::encode`]'s word; `None` for an unknown space or an index past 32 bits.
    pub fn decode(w: u64) -> Option<Ref> {
        if w >> 63 == 1 {
            return Some(Ref::Scalar(w & !(1 << 63)));
        }
        let v = w & ((1 << 56) - 1);
        let idx = || u32::try_from(v).ok();
        Some(match w >> 56 {
            Self::SCALAR => Ref::Scalar(v),
            Self::VALUE => Ref::Value(idx()?),
            Self::NAME => Ref::Name(idx()?),
            Self::LEVEL => Ref::Level(idx()?),
            Self::EXPR => Ref::Expr(idx()?),
            Self::STR => Ref::Str(idx()?),
            Self::NAT => Ref::Nat(idx()?),
            _ => return None,
        })
    }
}

/// A value row's kinds.
pub mod value_kind {
    /// A constructor object: `tag`, `nobjs` field references, `scalar_len` scalar bytes.
    pub const CTOR: u8 = 0;
    /// An `Array`: `nobjs` element references (`nobjs` is then the row's `count`).
    pub const ARRAY: u8 = 1;
    /// A scalar array (`ByteArray`, `FloatArray`, ...): `tag` is the element size, the bytes
    /// are the scalars.
    pub const SARRAY: u8 = 2;
    /// A thunk or task, stored as its value (one reference).
    pub const THUNK: u8 = 3;
    /// A natural of at least 64 bits: the scalars are its little-endian limbs.
    pub const NAT: u8 = 4;
    /// The last tag of a constructor object (Lean's `LeanMaxCtorTag`).
    pub const MAX_CTOR_TAG: u8 = 244;
}

/// One value row, 12 bytes on disk: `{kind u8, tag u8, 0 u16, refs_at u32, scalars_at u32}`. Its
/// references run from `refs_at` to the next row's `refs_at` (the section's reference count for
/// the last row) and its scalars from `scalars_at` to the next row's `scalars_at` likewise.
/// `count` is kept in memory only, by the builder.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ValueRow {
    pub kind: u8,
    pub tag: u8,
    pub count: u32,
    pub refs_at: u32,
    pub scalars_at: u32,
}

/// A value row's length on disk.
pub const VALUE_ROW_LEN: usize = 12;

/// A constant's kinds, in `Lean.ConstantInfo`'s constructor order.
pub mod const_kind {
    pub const AXIOM: u8 = 0;
    pub const DEFN: u8 = 1;
    pub const THM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const REC: u8 = 7;
}

/// One constant, 32 bytes: `{name u32, kind u8, flags u8, level u8, pad u8, level_params u32
/// (list), type u32 (expr), value u32 (expr or NONE), extra u32 (value or NONE), module u32,
/// pad u32}`. `extra` holds the kind's other fields (hints, safety, `all`, the inductive,
/// constructor and recursor data) as one value row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstRow {
    pub name: u32,
    pub kind: u8,
    pub flags: u8,
    pub level: u8,
    pub level_params: u32,
    pub ty: u32,
    pub value: u32,
    pub extra: u32,
    pub module: u32,
}

/// A constant row's length on disk.
pub const CONST_ROW_LEN: usize = 32;
/// The `value` or `extra` of a constant that has none.
pub const NONE: u32 = u32::MAX;

/// One module, 64 bytes: its name, flags, imports (a value), the constants of each level
/// (`[start, end)` of the constant table, one range per data level), its extra constant names
/// (a list), its entries per data level (values), its IR parts (values), and in the pack of an install the package that
/// it's of ([`crate::raw::Pack::package_of`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ModuleRow {
    pub name: u32,
    pub is_module: bool,
    pub imports: u32,
    pub consts: [(u32, u32); 3],
    pub extra_const_names: u32,
    pub entries: [u32; 3],
    pub ir: [u32; 2],
    /// A name of one component, that of the package's directory. The anonymous one (0) where the pack doesn't say.
    pub package: u32,
}

/// A module row's length on disk.
pub const MODULE_ROW_LEN: usize = 64;

/// A field of a fixed-size row, for codecs that split rows into columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Field {
    /// Byte offset in the row.
    pub offset: u16,
    /// Width in bytes.
    pub width: u8,
    /// What the field holds.
    pub kind: FieldKind,
}

/// What a row field holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// A row index of the given table (delta-codable: children first within one table).
    Id(SectionKind),
    /// A [`Ref`] word.
    Ref,
    /// Plain scalar data.
    Scalar,
    /// Derived from the row's structure (recomputed at unpack, zeroed for the content id).
    Derived,
}

/// A table's row schema: its row length and fields. Sections that are byte arrays (scalars,
/// lists' offsets and ids, slean-term's store) have none.
#[derive(Clone, Copy, Debug)]
pub struct Schema {
    pub row_len: usize,
    pub fields: &'static [Field],
}

const fn f(offset: u16, width: u8, kind: FieldKind) -> Field {
    Field {
        offset,
        width,
        kind,
    }
}

/// The schema of a table kind, `None` for byte-array sections.
pub fn schema(kind: SectionKind) -> Option<Schema> {
    use FieldKind::*;
    use SectionKind as K;
    static VALUE: [Field; 4] = [
        f(0, 1, Scalar),
        f(1, 1, Scalar),
        f(4, 4, Scalar),
        f(8, 4, Scalar),
    ];
    static CONST: [Field; 9] = [
        f(0, 4, Id(K::Name)),
        f(4, 1, Scalar),
        f(5, 1, Scalar),
        f(6, 1, Scalar),
        f(8, 4, Id(K::List)),
        f(12, 4, Id(K::Expr)),
        f(16, 4, Id(K::Expr)),
        f(20, 4, Id(K::Value)),
        f(24, 4, Id(K::Module)),
    ];
    match kind {
        K::Value => Some(Schema {
            row_len: VALUE_ROW_LEN,
            fields: &VALUE,
        }),
        K::Const => Some(Schema {
            row_len: CONST_ROW_LEN,
            fields: &CONST,
        }),
        _ => None,
    }
}

/// The 32-bit on-disk form of a [`Ref`]: the space in the top 3 bits, the payload in the low 29.
/// A boxed scalar that does not fit in 29 bits is space 7, an index into the section of wide
/// scalars ([`SectionKind::ValueRefs`]' trailer).
pub mod ref32 {
    use super::Ref;
    pub const PAYLOAD_BITS: u32 = 29;
    pub const MAX_INDEX: u32 = (1 << PAYLOAD_BITS) - 1;
    pub const WIDE: u32 = 7;

    /// The word for `r`, pushing a wide scalar to `wide` when it needs one; an error for an index
    /// not below `most` (spec 017 FR71; at most [`MAX_INDEX`]` + 1`), naming its table.
    pub fn encode(r: Ref, wide: &mut Vec<u64>, most: u32) -> Result<u32, crate::raw::Error> {
        use super::SectionKind as K;
        let (space, v, table) = match r {
            Ref::Scalar(v) if v <= MAX_INDEX as u64 => return Ok(v as u32),
            Ref::Scalar(v) => {
                wide.push(v);
                (WIDE, wide.len() - 1, K::ValueRefs)
            }
            Ref::Value(i) => (1, i as usize, K::Value),
            Ref::Name(i) => (2, i as usize, K::Name),
            Ref::Level(i) => (3, i as usize, K::Level),
            Ref::Expr(i) => (4, i as usize, K::Expr),
            Ref::Str(i) => (5, i as usize, K::Str),
            Ref::Nat(i) => (6, i as usize, K::Value),
        };
        let v = crate::tables::number(table, v, most.min(MAX_INDEX + 1))?;
        Ok((space << PAYLOAD_BITS) | v)
    }

    /// Decodes [`encode`]'s word; `None` for a wide index past `wide`.
    pub fn decode(w: u32, wide: &[u64]) -> Option<Ref> {
        let v = w & MAX_INDEX;
        Some(match w >> PAYLOAD_BITS {
            0 => Ref::Scalar(v as u64),
            1 => Ref::Value(v),
            2 => Ref::Name(v),
            3 => Ref::Level(v),
            4 => Ref::Expr(v),
            5 => Ref::Str(v),
            6 => Ref::Nat(v),
            _ => Ref::Scalar(*wide.get(v as usize)?),
        })
    }
}
