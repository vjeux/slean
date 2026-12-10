//! The descriptors `#[derive(LeanConfig)]` (lean-derive) emits for configuration structures and
//! their field types (spec 002 FR20, DEC-12): what the shared configuration elaborator
//! (slean-elab's `config_eval::engine`) needs to run the code `def_eval_config_item` generates
//! (Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean) without the structure being in the
//! elaborating file's environment: the flattened fields with their projections and setters, and
//! for each field type the `EvalTerm`/`EvalExpr` instances the generated handlers use (those of
//! Instances.lean, or the ones `ensureEvalTerm`/`ensureEvalExpr` derive for an inductive type).
//! The data is the types' declarations in the `.olean` files, as lean-abi-gen reads them.

#![forbid(unsafe_code)]

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};

/// How a field type is evaluated.
#[derive(Clone, Copy)]
pub enum ConfigTy {
    Bool,
    Nat,
    Int,
    String,
    Name,
    DataValue,
    Option(&'static ConfigTy),
    List(&'static ConfigTy),
    Array(&'static ConfigTy),
    /// `α × β`: an `EvalTerm` instance only.
    Prod(&'static ConfigTy, &'static ConfigTy),
    /// An inductive type whose instances `ensureEvalTerm`/`ensureEvalExpr` derive.
    Ind(fn() -> &'static ConfigInd),
    /// A type with neither instance (a function, or a type the derivation rejects).
    Unsupported,
}

/// An inductive type's derived evaluators: its usable constructors (`useCtor`).
pub struct ConfigInd {
    /// The type's name.
    pub name: &'static str,
    pub ctors: &'static [ConfigCtor],
    /// The structure's fields, when the type is a structure.
    pub structure: Option<fn() -> &'static ConfigDesc>,
}

/// A constructor: its name, its explicit fields' types, and the value it builds from their
/// values.
pub struct ConfigCtor {
    /// The full constructor name.
    pub name: &'static str,
    pub fields: &'static [ConfigTy],
    pub mk: fn(Vec<Obj>) -> Obj,
}

/// A configuration structure's fields as `getStructureFieldsFlattened` (subobjects expanded)
/// lists them.
pub struct ConfigDesc {
    /// The structure's name.
    pub name: &'static str,
    pub fields: &'static [ConfigField],
}

/// A flattened field.
pub struct ConfigField {
    /// The field name.
    pub name: &'static str,
    /// Its projection function (in the structure that declares the field).
    pub proj: &'static str,
    pub ty: ConfigTy,
    /// `{ config with field := value }`.
    pub set: fn(Obj, Obj) -> Obj,
}

/// A type the descriptors can name.
pub trait LeanConfigTy {
    const TY: ConfigTy;
}

/// A structure with a descriptor.
pub trait LeanConfig {
    fn config_desc() -> &'static ConfigDesc;
}

impl LeanConfigTy for bool {
    const TY: ConfigTy = ConfigTy::Bool;
}
impl LeanConfigTy for crate::Boxed<bool> {
    const TY: ConfigTy = ConfigTy::Bool;
}
impl LeanConfigTy for Nat {
    const TY: ConfigTy = ConfigTy::Nat;
}
impl LeanConfigTy for Int {
    const TY: ConfigTy = ConfigTy::Int;
}
impl LeanConfigTy for LString {
    const TY: ConfigTy = ConfigTy::String;
}
impl LeanConfigTy for crate::init::prelude::Name {
    const TY: ConfigTy = ConfigTy::Name;
}
impl LeanConfigTy for crate::lean::data::kv_map::DataValue {
    const TY: ConfigTy = ConfigTy::DataValue;
}
impl<T: LeanConfigTy + Value> LeanConfigTy for crate::Option<T> {
    const TY: ConfigTy = ConfigTy::Option(&T::TY);
}
impl<T: LeanConfigTy + Value> LeanConfigTy for crate::List<T> {
    const TY: ConfigTy = ConfigTy::List(&T::TY);
}
impl<T: LeanConfigTy + Value> LeanConfigTy for LArray<T> {
    const TY: ConfigTy = ConfigTy::Array(&T::TY);
}
impl<A: LeanConfigTy + Value, B: LeanConfigTy + Value> LeanConfigTy for crate::Prod<A, B> {
    const TY: ConfigTy = ConfigTy::Prod(&A::TY, &B::TY);
}
/// An untyped object (a function, or a type without a view): no instances.
impl LeanConfigTy for Obj {
    const TY: ConfigTy = ConfigTy::Unsupported;
}

/// A field value as its view's setter takes it.
pub trait FromConfigValue: Sized {
    fn from_config_value(v: Obj) -> Self;
}
impl<T: Value> FromConfigValue for T {
    fn from_config_value(v: Obj) -> Self {
        T::from_obj(v)
    }
}
