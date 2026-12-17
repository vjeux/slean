//! What Lean's types become in Rust, from the layouts Lean's compiler stores in the .olean files
//! (frontend track; PORT-DESIGN.md "Generated, checked in, one file per Lean module").
//!
//! Lean v4.36.0 persists, in each type's defining module:
//! - `Lean.Compiler.LCNF.ctorLayoutExt`: per constructor, its `CtorInfo` (index, object fields,
//!   `usize` fields, scalar bytes) and per field where it lives (`CtorFieldInfo`: erased, object
//!   slot, `usize` slot, scalar at a byte offset, void, or spilled past the constructor object);
//! - `Lean.Compiler.LCNF.impureTypeExt`: per inductive type, its IR representation (an enum as
//!   `UInt8`/`UInt16`/`UInt32`, `obj`, `tobj` for values that may be boxed scalars, `tagged`);
//! - `Lean.Compiler.LCNF.impureTrivialStructureInfoExt`: structures with a single relevant field,
//!   represented by that field (`MVarId` is its `Name`).
//!
//! [`TypeDb::load`] reads them with the declarations of the whole closure (`Init`, `Std`, `Lean`,
//! `Lake`), and [`TypeDb::rust_type`] maps a Lean type to its [`RustTy`], the one place both
//! halves of the generator learn what a type is in Rust.

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_db::Db;
use slean_db::format::kind;
use slean_olean::closure::mod_name;
use slean_olean::decode::ConstantInfo;
use slean_olean::image::{Image, Ptr};
use slean_olean::module::ModuleData;
use slean_term::{ExprId, ExprView, NameId, NameView, Terms};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// An IR type (`Lean.Compiler.LCNF.ImpureType`, `src/Lean/Compiler/LCNF/Types.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Impure {
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    USize,
    Float,
    Float32,
    /// `obj`: a pointer to an object.
    Object,
    /// `tobj`: an object or a boxed scalar (`Nat`, `Int`, ...).
    TObject,
    /// `tagged`: a boxed scalar.
    Tagged,
    /// `lcErased`: a type, a proof, ...
    Erased,
    /// `lcVoid`
    Void,
}

impl Impure {
    /// The `ImpureType` constant named `name`.
    pub fn from_const(name: &str) -> Option<Impure> {
        Some(match name {
            "UInt8" => Impure::UInt8,
            "UInt16" => Impure::UInt16,
            "UInt32" => Impure::UInt32,
            "UInt64" => Impure::UInt64,
            "USize" => Impure::USize,
            "Float" => Impure::Float,
            "Float32" => Impure::Float32,
            "obj" => Impure::Object,
            "tobj" => Impure::TObject,
            "tagged" => Impure::Tagged,
            "lcErased" => Impure::Erased,
            "lcVoid" => Impure::Void,
            _ => return None,
        })
    }

    /// The scalar a value of this IR type is passed as, unboxed, if it is one.
    pub fn scalar(self) -> Option<Scalar> {
        Some(match self {
            Impure::UInt8 => Scalar::U8,
            Impure::UInt16 => Scalar::U16,
            Impure::UInt32 => Scalar::U32,
            Impure::UInt64 => Scalar::U64,
            Impure::USize => Scalar::USize,
            Impure::Float => Scalar::F64,
            Impure::Float32 => Scalar::F32,
            _ => return None,
        })
    }
}

/// Where a constructor field lives (`Lean.Compiler.LCNF.CtorFieldInfo`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Field {
    /// Irrelevant: not stored.
    Erased,
    /// `lcVoid`: not stored.
    Void,
    /// Object slot `idx`.
    Object { idx: u32, ty: Impure },
    /// `usize` slot `idx` (counted after the object slots).
    USize { idx: u32 },
    /// A scalar of `size` bytes at byte `offset` of the scalar area (which the `usize` fields
    /// begin: `read_layout` adds them to the offset Lean stores).
    Scalar { size: u32, offset: u32, ty: Impure },
    /// Object slot `idx` of the spill object reached by following the last object slot `depth`
    /// times.
    Spilled { depth: u32, idx: u32, ty: Impure },
}

/// A constructor's runtime layout (`Lean.Compiler.LCNF.CtorLayout`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorLayout {
    pub name: String,
    /// The constructor's tag.
    pub cidx: u32,
    /// Object slots (`CtorInfo.size`).
    pub num_objs: u32,
    /// `usize` slots.
    pub num_usize: u32,
    /// Bytes of scalar fields.
    pub scalar_size: u32,
    /// Per field, in declaration order (parameters excluded).
    pub fields: Vec<Field>,
}

/// A structure represented by its only relevant field (`TrivialStructureInfo`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trivial {
    pub ctor: String,
    pub num_params: u32,
    pub field_idx: u32,
}

/// A scalar as compiled code passes it unboxed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    U8,
    U16,
    U32,
    U64,
    USize,
    F64,
    F32,
}

impl Scalar {
    /// The Rust (and C ABI) type.
    pub fn rust(self) -> &'static str {
        match self {
            Scalar::U8 => "u8",
            Scalar::U16 => "u16",
            Scalar::U32 => "u32",
            Scalar::U64 => "u64",
            Scalar::USize => "usize",
            Scalar::F64 => "f64",
            Scalar::F32 => "f32",
        }
    }
}

/// How a value crosses the C ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    /// Not passed at all (types, proofs, ...).
    Erased,
    /// A `lean_object*` that is always an object.
    Object,
    /// A `lean_object*` that may be a boxed scalar.
    TObject,
    /// An unboxed scalar.
    Unboxed(Scalar),
}

/// What a Lean type is in Rust.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RustTy {
    /// Irrelevant (a type, a proof, a type former): nothing at runtime.
    Erased,
    /// `Unit`, `PUnit`: `box(0)`.
    Unit,
    /// `Bool`: an unboxed `u8`.
    Bool,
    /// `UInt8` ... `Float32`: unboxed.
    Scalar(Scalar),
    /// `Char`: an unboxed `u32`.
    Char,
    /// `Nat`: a boxed scalar or a big number.
    Nat,
    /// `Int`: a boxed scalar or a big number.
    Int,
    /// `String`.
    Str,
    /// An inductive whose constructors have no fields, unboxed.
    Enum {
        path: String,
        repr: Scalar,
    },
    /// A generated view; `trivial` when the type is represented by its only relevant field.
    View {
        path: String,
        args: Vec<RustTy>,
        trivial: bool,
    },
    Array(Box<RustTy>),
    List(Box<RustTy>),
    Option(Box<RustTy>),
    Prod(Box<RustTy>, Box<RustTy>),
    /// A function value: a Lean closure.
    Closure {
        args: Vec<RustTy>,
        ret: Box<RustTy>,
    },
    /// The enclosing declaration's type parameter number `i`.
    Param(u32),
    /// Any other object, untyped.
    Obj,
}

impl RustTy {
    /// The Rust spelling, relative to the views' crate root.
    pub fn rust(&self) -> String {
        match self {
            RustTy::Erased => "()".into(),
            RustTy::Unit => "crate::Unit".into(),
            RustTy::Bool => "bool".into(),
            RustTy::Scalar(s) => s.rust().into(),
            RustTy::Char => "char".into(),
            RustTy::Nat => "crate::Nat".into(),
            RustTy::Int => "crate::Int".into(),
            RustTy::Str => "crate::Str".into(),
            RustTy::Enum { path, .. } => format!("crate::{path}"),
            RustTy::View { path, args, .. } => {
                if args.is_empty() {
                    format!("crate::{path}")
                } else {
                    format!(
                        "crate::{path}<{}>",
                        args.iter().map(|a| a.rust()).collect::<Vec<_>>().join(", ")
                    )
                }
            }
            RustTy::Array(t) => format!("crate::Array<{}>", t.rust()),
            RustTy::List(t) => format!("crate::List<{}>", t.rust()),
            RustTy::Option(t) => format!("crate::Option<{}>", t.rust()),
            RustTy::Prod(a, b) => format!("crate::Prod<{}, {}>", a.rust(), b.rust()),
            RustTy::Closure { .. } => "crate::Closure".into(),
            RustTy::Param(i) => format!("T{i}"),
            RustTy::Obj => "crate::Obj".into(),
        }
    }

    /// How the value crosses the C ABI.
    pub fn abi(&self) -> Abi {
        match self {
            RustTy::Erased => Abi::Erased,
            RustTy::Bool => Abi::Unboxed(Scalar::U8),
            RustTy::Scalar(s) => Abi::Unboxed(*s),
            RustTy::Char => Abi::Unboxed(Scalar::U32),
            RustTy::Enum { repr, .. } => Abi::Unboxed(*repr),
            RustTy::Nat | RustTy::Int | RustTy::Unit | RustTy::Param(_) | RustTy::Obj => {
                Abi::TObject
            }
            RustTy::Option(_) | RustTy::List(_) => Abi::TObject,
            RustTy::View { .. } => Abi::TObject,
            RustTy::Str | RustTy::Array(_) | RustTy::Prod(..) | RustTy::Closure { .. } => {
                Abi::Object
            }
        }
    }

    /// The C parameter type (`*mut lean_object` for objects; nothing for erased values).
    pub fn abi_param(&self) -> &'static str {
        match self.abi() {
            Abi::Erased => "()",
            Abi::Object | Abi::TObject => "*mut crate::lean_object",
            Abi::Unboxed(s) => s.rust(),
        }
    }

    /// Rust code turning the C-ABI value `x` (owned) into this type.
    pub fn from_abi(&self, x: &str) -> String {
        match self {
            RustTy::Erased => "()".into(),
            RustTy::Bool => format!("({x} != 0)"),
            RustTy::Char => format!("char::from_u32({x}).unwrap_or('\\0')"),
            RustTy::Scalar(_) => x.into(),
            RustTy::Enum { .. } => format!("{}::from_repr({x})", self.rust()),
            _ => format!(
                "unsafe {{ <{} as crate::Handle>::from_raw({x}) }}",
                self.rust()
            ),
        }
    }

    /// Rust code turning the value `x` of this type into its C-ABI value (owned).
    pub fn to_abi(&self, x: &str) -> String {
        match self {
            RustTy::Erased => "()".into(),
            RustTy::Bool => format!("{x} as u8"),
            RustTy::Char => format!("{x} as u32"),
            RustTy::Scalar(_) => x.into(),
            RustTy::Enum { .. } => format!("{x} as {}", self.abi_param()),
            _ => format!("crate::Handle::into_raw({x})"),
        }
    }
}

/// An inductive type of the closure.
#[derive(Clone, Debug)]
pub struct Inductive {
    pub name: String,
    pub module: String,
    pub num_params: u32,
    pub num_indices: u32,
    pub ctors: Vec<String>,
    pub is_rec: bool,
}

/// A derived instance function, for the instance object over it (spec 002 FR17).
#[derive(Clone, Debug, Default)]
pub struct DerivedFn {
    /// The C symbol a closure over the function names: its `___boxed` form when it has one.
    pub closure_sym: String,
    /// Its parameter count.
    pub arity: usize,
    /// Whether the instance declaration itself is a constant (an IR declaration without
    /// parameters).
    pub inst_const: bool,
}

/// The declarations and compiler layout data of `Init`, `Std`, `Lean` and `Lake`.
/// A module's structures (`structureExt`): structure name -> its fields in order, each with the
/// parent structure of a subobject field.
pub type StructFields = FxHashMap<String, Vec<(String, Option<String>)>>;

pub struct TypeDb {
    pub db: Db,
    pub modules: Vec<String>,
    /// Constructor name -> layout.
    pub layouts: FxHashMap<String, CtorLayout>,
    /// Inductive name -> IR type.
    pub impure: FxHashMap<String, Impure>,
    /// Inductive name -> its only relevant field.
    pub trivial: FxHashMap<String, Trivial>,
    /// The types that get views (set by [`TypeDb::emit_views`]); a reference to any other type is
    /// an untyped object.
    pub emitted: Option<rustc_hash::FxHashSet<String>>,
    /// Type name -> the classes whose instance Lean's deriving handler generated (set by
    /// [`TypeDb::find_derived`]; lean-derive implements them, spec 002 FR17).
    pub derived: FxHashMap<String, Vec<(&'static str, Vec<bool>)>>,
    /// The derives emitted: (Lean type, its view path, class, whether the instance function
    /// borrows each parameter), set by [`TypeDb::emit_safe_views`].
    pub derive_emitted: Vec<(String, String, &'static str, Vec<bool>)>,
    /// Instance function declaration -> what the instance object over it needs (set by
    /// [`TypeDb::find_derived`]).
    pub derived_fns: FxHashMap<String, DerivedFn>,
    /// Type -> its derived `RpcEncodable` instance's `enc` and `dec` (crate::derive_rpc).
    pub rpc_fns: FxHashMap<String, crate::derive_rpc::RpcFns>,
    /// (Type name, class) -> its derived instance's name, when not `<ns>.inst<Class><Last>` (a
    /// `deriving instance` command names it after its own namespace: `Lean.Syntax.instRepr`).
    pub derived_inst: FxHashMap<(String, &'static str), String>,
    /// (View path, class) of the types with more than one instance of the class (set by
    /// [`TypeDb::find_derived`]).
    pub ambiguous_inst: FxHashSet<(String, &'static str)>,
    /// (Type name, class) -> its derived function's declaration, when not `<instance>.<method>` (a
    /// private type's `.default` keeps the public name).
    pub derived_decl: FxHashMap<(String, &'static str), String>,
    /// `deriving TypeName` (Lean/Elab/Deriving/TypeName.lean): each compiled `instImpl` (`.mk _ `T`)
    /// and instance over it, with `T`: at runtime the instance is the `Name` itself.
    pub type_names: Vec<(String, String)>,
    /// The structures (`structureExt`'s entries in the .olean files, Lean's `isStructure`), set by
    /// [`TypeDb::find_derived`].
    pub structures: FxHashSet<String>,
    /// The .olean search path [`TypeDb::find_derived`] was given, for [`TypeDb::struct_fields`].
    pub struct_search: Vec<std::path::PathBuf>,
    /// Module -> its structures' fields, each with the parent structure it holds when it is a
    /// subobject field (`StructureFieldInfo.subobject?`), read from the .olean on first use.
    pub struct_fields: std::sync::Mutex<FxHashMap<String, StructFields>>,
    /// Type name -> the Rust expression of its derived `Inhabited` default (set by
    /// [`TypeDb::derivable`]).
    pub inhabited: std::sync::Mutex<FxHashMap<String, String>>,
    /// The derived `Inhabited` defaults left out, and why.
    pub inhabited_skipped: std::sync::Mutex<Vec<String>>,
    /// The other derived instances lean-derive cannot generate yet, and why (a field depending on
    /// another field, a field type without the class): `abi-gen --safe` lists them, so a port
    /// that needs one knows it stays compiled (spec 002 FR17).
    pub derive_skipped: std::sync::Mutex<Vec<String>>,
    /// spec 002 FR17: the structures whose derived `Repr` reaches fields with no Rust `Repr` of their
    /// type through the instance Lean's handler chose for them (`reprfield … inst = "D"`, a `def`
    /// type's: `Std.Time.Day.Ordinal`'s): view path -> (field's Lean name, instance).
    pub repr_via: std::sync::Mutex<FxHashMap<String, Vec<(String, String)>>>,
    /// spec 002 FR17: the declarations with a Rust value in the workspace (`TypeDb::rust_valued`).
    pub rust_valued: std::sync::OnceLock<FxHashSet<String>>,
    /// `<structure>.<field>`: the object fields whose safe views get an in-place update
    /// `update_<field>` (spec 016 FR49; `abi-gen --safe` reads them from
    /// crates/lean-abi-gen/updates.txt).
    pub updates: FxHashSet<String>,
    /// The ones [`TypeDb::emit_safe_views`] generated.
    pub updates_emitted: std::sync::Mutex<FxHashSet<String>>,
    /// spec 016 FR60: the types the workspace names (crates/lean-abi-gen/types-used.txt): when
    /// set, [`TypeDb::emit_safe_views`] emits only those and the types they reach.
    pub keep_types: Option<FxHashSet<String>>,
    /// spec 016 FR60: the functional updates (`with_<field>`) the workspace calls
    /// (crates/lean-abi-gen/with-used.txt): when set, the others are left out, but for the types
    /// lean-derive derives.
    pub keep_withs: Option<FxHashSet<String>>,
    /// The types whose updates stay whatever `keep_withs` says: lean-derive's expansions (a
    /// configuration's `LeanConfig`) call them, unseen in the sources.
    pub withs_needed: FxHashSet<String>,
    /// Rust names of types whose last component collides within their module.
    rust_names: FxHashMap<String, String>,
    names: FxHashMap<NameId, String>,
}

const CTOR_LAYOUT_EXT: &str =
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt";
const IMPURE_TYPE_EXT: &str =
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt";
const TRIVIAL_EXT: &str =
    "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt";

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}

/// Every module under `dir` (`.olean` or `.slean`), as dotted names starting with `prefix`.
fn modules_under(dir: &Path, prefix: &str, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let name = e.file_name().to_string_lossy().into_owned();
        if p.is_dir() {
            modules_under(&p, &format!("{prefix}.{name}"), out);
        } else if let Some(stem) = name.strip_suffix(".olean") {
            out.push(format!("{prefix}.{stem}"));
        } else if name != slean_db::native::STORE_FILE
            && let Some(stem) = name.strip_suffix(".slean")
        {
            out.push(format!("{prefix}.{stem}"));
        }
    }
}

/// The dotted name of an `Expr.const`'s constant (`ImpureType` values are constants).
fn const_name(img: &Image, e: Ptr) -> Result<String, String> {
    let o = img.ctor(e, "an Expr").map_err(err)?;
    if o.tag() != 4 {
        return Err(format!("expected Expr.const, found tag {}", o.tag()));
    }
    img.name_string(o.field(0).map_err(err)?).map_err(err)
}

fn impure(img: &Image, e: Ptr) -> Result<Impure, String> {
    let n = const_name(img, e)?;
    Impure::from_const(&n).ok_or_else(|| format!("unknown IR type {n}"))
}

fn small(img: &Image, p: Ptr) -> Result<u32, String> {
    img.small_nat(p).map(|n| n as u32).map_err(err)
}

fn read_layout(img: &Image, p: Ptr) -> Result<CtorLayout, String> {
    let o = img.ctor(p, "a CtorLayout").map_err(err)?;
    let info = img
        .ctor(o.field(0).map_err(err)?, "a CtorInfo")
        .map_err(err)?;
    let mut fields = Vec::new();
    for f in img.array(o.field(1).map_err(err)?).map_err(err)? {
        fields.push(match f.unbox() {
            Some(0) => Field::Erased,
            Some(4) => Field::Void,
            Some(k) => return Err(format!("unexpected CtorFieldInfo box({k})")),
            None => {
                let c = img.ctor(f, "a CtorFieldInfo").map_err(err)?;
                let fld = |i| c.field(i).map_err(err);
                match c.tag() {
                    1 => Field::Object {
                        idx: small(img, fld(0)?)?,
                        ty: impure(img, fld(1)?)?,
                    },
                    2 => Field::USize {
                        idx: small(img, fld(0)?)?,
                    },
                    3 => Field::Scalar {
                        size: small(img, fld(0)?)?,
                        offset: small(img, fld(1)?)?,
                        ty: impure(img, fld(2)?)?,
                    },
                    5 => Field::Spilled {
                        depth: small(img, fld(0)?)?,
                        idx: small(img, fld(1)?)?,
                        ty: impure(img, fld(2)?)?,
                    },
                    t => return Err(format!("unexpected CtorFieldInfo tag {t}")),
                }
            }
        });
    }
    let f = |i| info.field(i).map_err(err);
    let num_usize = small(img, f(3)?)?;
    // Lean stores a scalar field's offset past the `usize` fields (`sset x (objs + usizes)
    // offset`); `Field::Scalar` counts from the start of the scalar area, which they begin.
    for fld in &mut fields {
        if let Field::Scalar { offset, .. } = fld {
            *offset += 8 * num_usize;
        }
    }
    Ok(CtorLayout {
        name: img.name_string(f(0)?).map_err(err)?,
        cidx: small(img, f(1)?)?,
        num_objs: small(img, f(2)?)?,
        num_usize,
        scalar_size: small(img, f(4)?)?,
        fields,
    })
}

/// The layout data of one module.
#[derive(Default)]
struct ModuleLayouts {
    layouts: Vec<(String, CtorLayout)>,
    impure: Vec<(String, Impure)>,
    trivial: Vec<(String, Trivial)>,
}

fn read_module(olean: &Path) -> Result<ModuleLayouts, String> {
    let img = Image::open_module(olean).map_err(err)?;
    let md = ModuleData::read(&img, img.root()).map_err(err)?;
    let mut out = ModuleLayouts::default();
    for &(name, arr) in &md.entries {
        let ext = img.name_string(name).map_err(err)?;
        if ext != CTOR_LAYOUT_EXT && ext != IMPURE_TYPE_EXT && ext != TRIVIAL_EXT {
            continue;
        }
        for e in img.array(arr).map_err(err)? {
            let pair = img.ctor(e, "an entry").map_err(err)?;
            let key = img.name_string(pair.field(0).map_err(err)?).map_err(err)?;
            let v = pair.field(1).map_err(err)?;
            if ext == CTOR_LAYOUT_EXT {
                out.layouts.push((key, read_layout(&img, v)?));
            } else if ext == IMPURE_TYPE_EXT {
                out.impure.push((key, impure(&img, v)?));
            } else if !v.is_scalar() {
                // `some info`
                let some = img.ctor(v, "an Option").map_err(err)?;
                let info = img
                    .ctor(some.field(0).map_err(err)?, "a TrivialStructureInfo")
                    .map_err(err)?;
                let f = |i| info.field(i).map_err(err);
                out.trivial.push((
                    key,
                    Trivial {
                        ctor: img.name_string(f(0)?).map_err(err)?,
                        num_params: small(&img, f(1)?)?,
                        field_idx: small(&img, f(2)?)?,
                    },
                ));
            }
        }
    }
    Ok(out)
}

/// `Foo.BarBaz` -> `foo::bar_baz`; the root `Std` becomes `lean_std`, so that it never shadows
/// Rust's `std`.
pub fn module_path(module: &str) -> String {
    module
        .split('.')
        .enumerate()
        .map(|(i, c)| match snake(c) {
            _ if i == 0 && c == "Std" => "lean_std".to_string(),
            // A child module `mod` would be the file `mod.rs`.
            s if s == "r#mod" => "mod_".to_string(),
            s => s,
        })
        .collect::<Vec<_>>()
        .join("::")
}

/// `SynthInstance` -> `synth_instance`, `BVDecide` -> `bv_decide`, `AC` -> `ac`.
pub fn snake(s: &str) -> String {
    let cs: Vec<char> = s.chars().collect();
    let mut out = String::new();
    for (i, &c) in cs.iter().enumerate() {
        if c.is_uppercase() {
            let prev_lower = i > 0 && (cs[i - 1].is_lowercase() || cs[i - 1].is_ascii_digit());
            let next_lower = cs.get(i + 1).is_some_and(|n| n.is_lowercase());
            let prev_upper = i > 0 && cs[i - 1].is_uppercase();
            if i > 0 && (prev_lower || (prev_upper && next_lower)) {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else if c.is_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    rust_ident(&out)
}

/// `s` as a Rust identifier (keywords raw, invalid characters replaced).
pub fn rust_ident(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        match c {
            'a'..='z' | 'A'..='Z' | '0'..='9' | '_' => out.push(c),
            // Subscript digits (`it₁`).
            '\u{2080}'..='\u{2089}' => out.push((b'0' + (c as u32 - 0x2080) as u8) as char),
            c if c.is_alphanumeric() => {
                let _ = write!(out, "u{:x}", c as u32);
            }
            _ => out.push('_'),
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    const KW: [&str; 52] = [
        "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof",
        "unsized", "virtual", "yield", "try", "as", "break", "const", "continue", "crate", "else",
        "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod",
        "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super",
        "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "gen",
    ];
    if KW.contains(&out.as_str()) {
        if out == "self" || out == "Self" || out == "crate" || out == "super" {
            out.push('_');
        } else {
            out.insert_str(0, "r#");
        }
    }
    out
}

impl TypeDb {
    /// Loads the closure of `Init`, `Std`, `Lean` and `Lake` from a toolchain's `lib/lean`
    /// (supporting `.olean`, per-module `.slean`, and packed `.store.slean`, spec 038 FR3 /
    /// spec 036 FR2).
    pub fn load(lib: &Path) -> Result<TypeDb, String> {
        const ROOTS: &[&str] = &["Init", "Std", "Lean", "Lake", "LeanExport"];
        let mut modules: Vec<String> = Vec::new();
        for root in ROOTS {
            modules.push((*root).to_string());
            modules_under(&lib.join(root), root, &mut modules);
        }
        for m in slean_db::native::store_modules(&lib.to_string_lossy()) {
            if ROOTS
                .iter()
                .any(|r| m == *r || m.starts_with(&format!("{r}.")))
            {
                modules.push(m);
            }
        }
        modules.sort();
        modules.dedup();
        let search = slean_db::native::search_path(vec![lib.to_path_buf()]);
        let mut resolved: Vec<(String, PathBuf)> = Vec::with_capacity(modules.len());
        for m in modules {
            if let Some(p) = search.find_module(&mod_name(&m)).map_err(err)? {
                resolved.push((m, p));
            }
        }
        let modules: Vec<String> = resolved.iter().map(|(m, _)| m.clone()).collect();
        let roots: Vec<_> = modules.iter().map(|m| mod_name(m)).collect();
        let (bytes, _) = slean_db::build(&search, &roots).map_err(err)?;
        let db = Db::from_vec(bytes).map_err(err)?;
        let per_module: Vec<Result<ModuleLayouts, String>> = resolved
            .par_iter()
            .map(|(m, p)| read_module(p).map_err(|e| format!("{m}: {e}")))
            .collect();
        let mut layouts = FxHashMap::default();
        let mut impure = FxHashMap::default();
        let mut trivial = FxHashMap::default();
        for r in per_module {
            let r = r?;
            layouts.extend(r.layouts);
            impure.extend(r.impure);
            trivial.extend(r.trivial);
        }
        let mut names = FxHashMap::default();
        let t = db.terms();
        for c in db.consts() {
            let n = NameId(c.name);
            names.entry(n).or_insert_with(|| dotted(t, n));
        }
        Ok(TypeDb {
            db,
            modules,
            layouts,
            impure,
            trivial,
            emitted: None,
            derived: FxHashMap::default(),
            derived_fns: FxHashMap::default(),
            rpc_fns: FxHashMap::default(),
            derived_inst: FxHashMap::default(),
            ambiguous_inst: Default::default(),
            derived_decl: FxHashMap::default(),
            type_names: Vec::new(),
            structures: FxHashSet::default(),
            struct_search: Vec::new(),
            struct_fields: Default::default(),
            inhabited: Default::default(),
            inhabited_skipped: Default::default(),
            derive_skipped: Default::default(),
            repr_via: Default::default(),
            rust_valued: Default::default(),
            updates: Default::default(),
            updates_emitted: Default::default(),
            keep_types: None,
            keep_withs: None,
            withs_needed: FxHashSet::default(),
            derive_emitted: Vec::new(),
            rust_names: FxHashMap::default(),
            names,
        })
    }

    /// The dotted name of `n`.
    pub fn name(&self, n: NameId) -> String {
        self.names
            .get(&n)
            .cloned()
            .unwrap_or_else(|| dotted(self.db.terms(), n))
    }

    /// The constant record of `name` (its first copy in the closure).
    pub fn record(&self, name: &str) -> Option<u32> {
        let n = self.db.name_id(name)?;
        self.db.records_named(n).first().copied()
    }

    /// The inductive type `name`.
    pub fn inductive(&self, name: &str) -> Option<Inductive> {
        let i = self.record(name)?;
        let r = self.db.consts()[i as usize];
        if r.kind != kind::INDUCT {
            return None;
        }
        match self.db.constant(i).ok()? {
            ConstantInfo::Induct {
                num_params,
                num_indices,
                ctors,
                is_rec,
                ..
            } => Some(Inductive {
                name: name.to_string(),
                module: self.db.module_name(r.module),
                num_params: num_params as u32,
                num_indices: num_indices as u32,
                ctors: ctors.iter().map(|c| self.name(*c)).collect(),
                is_rec,
            }),
            _ => None,
        }
    }

    /// The module declaring constant `name`.
    pub fn module_of(&self, name: &str) -> Option<String> {
        let i = self.record(name)?;
        Some(self.db.module_name(self.db.consts()[i as usize].module))
    }

    /// The Rust path of the view of type `name` (relative to the views' crate): its defining module's
    /// path, then its last component.
    pub fn view_path(&self, name: &str) -> Option<String> {
        let i = self.record(name)?;
        let module = self.db.module_name(self.db.consts()[i as usize].module);
        let ident = match self.rust_names.get(name) {
            Some(n) => n.clone(),
            None => rust_ident(name.rsplit('.').next().unwrap_or(name)),
        };
        Some(format!("{}::{}", module_path(&module), ident))
    }

    /// Gives the types of each module distinct Rust names: the last component, or as many
    /// trailing components as it takes to tell colliding types apart (`String.Pos.Raw` and
    /// `Substring.Raw` of `Init.Prelude` are `PosRaw` and `SubstringRaw`).
    pub fn assign_rust_names(&mut self, types: &[(String, String)]) {
        let mut by_module: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
        for (name, module) in types {
            by_module
                .entry(module.as_str())
                .or_default()
                .push(name.as_str());
        }
        let mut out = FxHashMap::default();
        for names in by_module.values() {
            let mut k = 1usize;
            let mut pending: Vec<&str> = names.clone();
            while !pending.is_empty() {
                let ident = |n: &str| -> String {
                    let comps: Vec<&str> = n.split('.').collect();
                    let tail = &comps[comps.len().saturating_sub(k)..];
                    if tail.len() == 1 {
                        rust_ident(tail[0])
                    } else {
                        rust_ident(&tail.iter().map(|c| upper_first(c)).collect::<String>())
                    }
                };
                let mut count: FxHashMap<String, usize> = FxHashMap::default();
                for n in &pending {
                    *count.entry(ident(n)).or_default() += 1;
                }
                let mut next = Vec::new();
                for n in pending {
                    let id = ident(n);
                    if count[&id] == 1 || k > 8 {
                        out.insert(n.to_string(), id);
                    } else {
                        next.push(n);
                    }
                }
                pending = next;
                k += 1;
            }
        }
        self.rust_names = out;
    }

    /// What the Lean type `ty` is in Rust. `ty` sits under `depth` binders of a telescope whose
    /// first `num_params` binders are the enclosing declaration's parameters.
    pub fn rust_type(&self, ty: ExprId, depth: u32, num_params: u32) -> RustTy {
        self.rust_type_in(self.db.terms(), ty, depth, num_params)
    }

    /// [`Self::rust_type`] of a term of store `t` (an overlay on the declarations' store, such as
    /// the one the calls generator unfolds monads in).
    pub fn rust_type_in<T: Terms>(&self, t: &T, ty: ExprId, depth: u32, num_params: u32) -> RustTy {
        // Strip `optParam`/`autoParam`/`outParam` and metadata, collect the application spine.
        let mut e = ty;
        let mut args = Vec::new();
        loop {
            match t.expr_view(e) {
                ExprView::MData(_, b) => e = b,
                ExprView::App(f, a) => {
                    args.push(a);
                    e = f;
                }
                _ => break,
            }
        }
        args.reverse();
        match t.expr_view(e) {
            ExprView::Sort(_) => RustTy::Erased,
            ExprView::Pi(..) => {
                // A function value, unless it is a type former or a proposition (erased). `e`, not
                // `ty`: a borrowed closure parameter (`@& (α → β)`) is a Pi under metadata, and
                // `closure_type` reads binders from the Pi itself (spec 016 FR11).
                if self.is_type_former(t, e) {
                    RustTy::Erased
                } else {
                    self.closure_type(t, e, depth, num_params)
                }
            }
            ExprView::BVar(i) => {
                if i < depth && depth - 1 - i < num_params {
                    RustTy::Param(depth - 1 - i)
                } else {
                    RustTy::Obj
                }
            }
            ExprView::Const(c, _) => {
                let name = self.name(c);
                let arg = |k: usize| {
                    args.get(k)
                        .map_or(RustTy::Obj, |a| self.rust_type_in(t, *a, depth, num_params))
                };
                match name.as_str() {
                    "optParam" | "autoParam" | "outParam" | "semiOutParam" => arg(0),
                    "Unit" | "PUnit" => RustTy::Unit,
                    "Bool" => RustTy::Bool,
                    "UInt8" => RustTy::Scalar(Scalar::U8),
                    "UInt16" => RustTy::Scalar(Scalar::U16),
                    "UInt32" => RustTy::Scalar(Scalar::U32),
                    "UInt64" => RustTy::Scalar(Scalar::U64),
                    "USize" => RustTy::Scalar(Scalar::USize),
                    "Float" => RustTy::Scalar(Scalar::F64),
                    "Float32" => RustTy::Scalar(Scalar::F32),
                    "Char" => RustTy::Char,
                    "Nat" => RustTy::Nat,
                    "Int" => RustTy::Int,
                    "String" => RustTy::Str,
                    "Array" => RustTy::Array(Box::new(arg(0))),
                    "List" => RustTy::List(Box::new(arg(0))),
                    "Option" => RustTy::Option(Box::new(arg(0))),
                    "Prod" => RustTy::Prod(Box::new(arg(0)), Box::new(arg(1))),
                    // Runtime types with their own representation (the runtime's containers).
                    "ByteArray" | "FloatArray" => RustTy::View {
                        path: name.clone(),
                        args: Vec::new(),
                        trivial: false,
                    },
                    "Thunk" | "Task" => RustTy::View {
                        path: name.clone(),
                        args: vec![arg(0)],
                        trivial: false,
                    },
                    _ => match self.alias_value(&name, args.len()) {
                        // A type abbreviation without parameters (`SyntaxNodeKind := Name`): its value.
                        Some(v) => self.rust_type_in(t, v, 0, 0),
                        None => self.named_type(t, &name, &args, depth, num_params),
                    },
                }
            }
            _ => RustTy::Obj,
        }
    }

    /// The value of `name` when it is a definition of a type with no parameters, applied to no
    /// arguments (a type abbreviation).
    fn alias_value(&self, name: &str, nargs: usize) -> Option<ExprId> {
        if nargs != 0 {
            return None;
        }
        let i = self.record(name)?;
        let r = self.db.consts()[i as usize];
        if r.kind != kind::DEFN
            || !matches!(self.db.terms().expr_view(ExprId(r.ty)), ExprView::Sort(_))
        {
            return None;
        }
        self.db.constant(i).ok()?.value().copied()
    }

    fn named_type<T: Terms>(
        &self,
        t: &T,
        name: &str,
        args: &[ExprId],
        depth: u32,
        num_params: u32,
    ) -> RustTy {
        let Some(ind) = self.inductive(name) else {
            // A definition (an abbreviation such as `Lean.MacroM`, a `def` type): untyped for now.
            return RustTy::Obj;
        };
        if let Some(tr) = self.trivial.get(name) {
            // Represented by its field: a scalar field makes the type that scalar.
            if let Some(&(d, fty)) = self
                .ctor_field_types(&tr.ctor, ind.num_params)
                .get(tr.field_idx as usize)
                && let ty @ (RustTy::Bool | RustTy::Scalar(_) | RustTy::Char | RustTy::Enum { .. }) =
                    self.rust_type(fty, d, ind.num_params)
            {
                return ty;
            }
        }
        if self.emitted.as_ref().is_some_and(|e| !e.contains(name)) {
            return RustTy::Obj;
        }
        if let Some(ir) = self.impure.get(name) {
            if let Some(s) = ir.scalar() {
                return RustTy::Enum {
                    path: self.view_path(name).unwrap_or_default(),
                    repr: s,
                };
            }
            if *ir == Impure::Erased {
                return RustTy::Erased;
            }
        }
        // The type arguments of the view's generic parameters (its parameters that are types).
        let args = self
            .type_params(&ind)
            .into_iter()
            .map(|p| {
                args.get(p as usize)
                    .map_or(RustTy::Obj, |a| self.rust_type_in(t, *a, depth, num_params))
            })
            .map(|a| if a == RustTy::Erased { RustTy::Obj } else { a })
            .collect();
        RustTy::View {
            path: self.view_path(name).unwrap_or_default(),
            args,
            trivial: self.trivial.contains_key(name),
        }
    }

    /// The field binders of constructor `ctor` (after `num_params` parameters): (depth, type).
    pub(crate) fn ctor_field_types(&self, ctor: &str, num_params: u32) -> Vec<(u32, ExprId)> {
        let Some(rec) = self.record(ctor) else {
            return Vec::new();
        };
        let t = self.db.terms();
        let mut e = ExprId(self.db.consts()[rec as usize].ty);
        let mut k = 0u32;
        let mut out = Vec::new();
        while let ExprView::Pi(_, dom, body, _) = t.expr_view(e) {
            if k >= num_params {
                out.push((k, dom));
            }
            k += 1;
            e = body;
        }
        out
    }

    fn closure_type<T: Terms>(&self, t: &T, ty: ExprId, depth: u32, num_params: u32) -> RustTy {
        let mut e = ty;
        let mut d = depth;
        let mut args = Vec::new();
        while let ExprView::Pi(_, dom, body, _) = t.expr_view(e) {
            let a = self.rust_type_in(t, dom, d, num_params);
            if a != RustTy::Erased {
                args.push(a);
            }
            d += 1;
            e = body;
        }
        RustTy::Closure {
            args,
            ret: Box::new(self.rust_type_in(t, e, d, num_params)),
        }
    }

    /// Whether `ty` (a Pi type) ends in a sort: a type former, erased at runtime.
    fn is_type_former<T: Terms>(&self, t: &T, ty: ExprId) -> bool {
        let mut e = ty;
        while let ExprView::Pi(_, _, body, _) = t.expr_view(e) {
            e = body;
        }
        matches!(t.expr_view(e), ExprView::Sort(_))
    }
}

fn dotted(t: &impl Terms, mut n: NameId) -> String {
    let mut v = Vec::new();
    loop {
        match t.name_view(n) {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                v.push(t.str(s).to_string());
                n = p;
            }
            NameView::Num(p, k) => {
                v.push(k.to_string());
                n = p;
            }
        }
    }
    v.reverse();
    v.join(".")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snake_case() {
        assert_eq!(snake("SynthInstance"), "synth_instance");
        assert_eq!(snake("BVDecide"), "bv_decide");
        assert_eq!(snake("AC"), "ac");
        assert_eq!(snake("Basic"), "basic");
        assert_eq!(snake("DiscrTree"), "discr_tree");
        assert_eq!(snake("Type"), "r#type");
        assert_eq!(
            module_path("Lean.Meta.Tactic.Simp.Types"),
            "lean::meta::tactic::simp::types"
        );
        assert_eq!(
            module_path("Std.Data.HashMap.Basic"),
            "lean_std::data::hash_map::basic"
        );
    }

    #[test]
    fn abi_of_types() {
        assert_eq!(RustTy::Bool.abi_param(), "u8");
        assert_eq!(RustTy::Nat.abi(), Abi::TObject);
        assert_eq!(
            RustTy::Array(Box::new(RustTy::Nat)).rust(),
            "crate::Array<crate::Nat>"
        );
        assert_eq!(RustTy::Erased.abi(), Abi::Erased);
    }

    /// spec 036 FR2, spec 038 FR3: `TypeDb::load`, `calls::module_ir`, `calls::decl_ranges`, and
    /// `FileEnv::open_modules` read a `.store.slean` directory with zero `.olean` or `.ir` files
    /// on disk, matching direct `.olean` loading identically.
    #[test]
    fn type_db_and_calls_load_from_slean_store_without_oleans() {
        let Ok(sysroot) = slean_ir::abi::toolchain_dir() else {
            return;
        };
        let stock = sysroot.join("lib").join("lean");
        let tmp =
            std::env::temp_dir().join(format!("slean-abi-slean-store-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let search = slean_olean::closure::SearchPath::new(vec![stock.clone()]);
        let roots = [mod_name("Init.Prelude")];
        let closure = slean_olean::closure::open_closure(&search, &roots).unwrap();
        let enc = slean_db::values::encode(&closure).unwrap();
        let packed = slean_db::values::to_file(enc).unwrap();
        std::fs::write(tmp.join(slean_db::native::STORE_FILE), packed).unwrap();

        // Confirm zero .olean or .ir files exist in `tmp`.
        assert!(!tmp.join("Init/Prelude.olean").exists());
        assert!(!tmp.join("Init/Prelude.ir").exists());

        let tdb = TypeDb::load(&tmp).expect("TypeDb::load from .store.slean");
        assert!(tdb.modules.iter().any(|m| m == "Init.Prelude"));
        assert!(tdb.layouts.contains_key("Nat.succ"));
        let ir_store =
            crate::calls::module_ir(std::slice::from_ref(&tmp), "Init.Prelude").expect("module_ir");
        let ir_stock =
            crate::calls::module_ir(std::slice::from_ref(&stock), "Init.Prelude").unwrap();
        assert_eq!(ir_store.decls.len(), ir_stock.decls.len());
        let ranges_store = crate::calls::decl_ranges(std::slice::from_ref(&tmp), "Init.Prelude")
            .expect("decl_ranges");
        let ranges_stock =
            crate::calls::decl_ranges(std::slice::from_ref(&stock), "Init.Prelude").unwrap();
        assert_eq!(ranges_store.len(), ranges_stock.len());
        let env = slean_ir::fileenv::FileEnv::open_modules(
            &[slean_ir::name::Name::from_dotted("Init.Prelude")],
            std::slice::from_ref(&tmp),
        )
        .expect("FileEnv::open_modules from .store.slean");
        assert!(!env.module_infos().unwrap().is_empty());

        let _ = std::fs::remove_dir_all(&tmp);
    }
}

/// `s` with its first character upper-cased.
fn upper_first(s: &str) -> String {
    let mut c = s.chars();
    match c.next() {
        Some(f) => f.to_uppercase().chain(c).collect(),
        None => String::new(),
    }
}
