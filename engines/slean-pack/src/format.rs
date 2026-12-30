//! What the tables of a file of Lean's modules have ([`crate::form::layout`] says where and how): the rows of its values, constants and modules, and what a row
//! refers to. A reference is a row's number in a table, checked against that table's length where it's read; within a table a row refers only to earlier rows.
//! Nothing on disk is an address.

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

/// The kinds of tables that a file has, as an error names them, or somebody asks for one's rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SectionKind {
    /// Names.
    Name,
    /// Lean's data without closures.
    Value,
    /// What the values refer to.
    ValueRefs,
    /// The values' scalar bytes.
    ValueScalars,
    /// Lists of names (of `all`, `ctors`, level parameters).
    List,
    /// Constants: [`ConstRow`]s.
    Const,
    /// Modules: [`ModuleRow`]s.
    Module,
    /// The constants by their names.
    Index,
    /// The functions by their names.
    IrIndex,
    /// Universe levels.
    Level,
    /// Expressions.
    Expr,
    /// Strings.
    Str,
    /// Lists of levels.
    Levels,
    /// Naturals from 2^64 on.
    Nat,
    /// Metadata of expressions.
    MData,
    /// Syntax trees in metadata.
    Syntax,
    /// The heads of the modules' official files.
    Parts,
    /// spec 017 FR48 tier 2: the proofs that a module's elaboration keeps ([`crate::records`]).
    ProofCache,
    /// spec 017 FR62: the modules' `.ilean`s ([`crate::ilean`]).
    Ilean,
    /// spec 017 FR69: the C of the module whose own pack this is ([`crate::c_text`]).
    CText,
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

    /// The name's row, where it's a name: the anonymous one, `Name.anonymous`, is no object but a boxed 0, and has the row 0.
    pub fn name(self) -> Option<u32> {
        match self {
            Ref::Name(row) => Some(row),
            Ref::Scalar(0) => Some(0),
            _ => None,
        }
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
    /// A thunk or a finished task, by its `tag` as an object, stored as its value (one reference).
    pub const THUNK: u8 = 3;
    /// A natural of at least 64 bits: the scalars are its little-endian limbs.
    pub const NAT: u8 = 4;
    /// The last tag of a constructor object (Lean's `LeanMaxCtorTag`).
    pub const MAX_CTOR_TAG: u8 = 244;
}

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

/// One constant: its name, its kind ([`const_kind`]) and flags, the level that it's of, its level parameters (a list), its type, its value (or [`NONE`]), the
/// kind's other fields as one value (hints, safety, `all`, the inductive, constructor and recursor data; or [`NONE`]), and its module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

/// The `value` or `extra` of a constant that has none.
pub const NONE: u32 = u32::MAX;

/// One module: its name, flags, imports (a value), the constants of each level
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
    /// A name of one component, Lake's name of the package. The anonymous one (0) where the pack doesn't say, a module's own
    /// and that of Lean's library.
    pub package: u32,
}
