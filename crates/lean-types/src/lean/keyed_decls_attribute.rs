//! Lean module `Lean.KeyedDeclsAttribute`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.KeyedDeclsAttribute")]
pub struct KeyedDeclsAttribute<T0> {
    defn: Def<T0>,
    table_ref: lean_obj::Obj,
    ext: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.KeyedDeclsAttribute.AttributeEntry")]
pub struct AttributeEntry<T0> {
    to_o_lean_entry: OLeanEntry,
    is_builtin: bool,
    value: T0,
}

#[lean_obj::lean_struct("Lean.KeyedDeclsAttribute.Def")]
pub struct Def<T0> {
    builtin_name: crate::init::prelude::Name,
    name: crate::init::prelude::Name,
    descr: lean_obj::LString,
    value_type_name: crate::init::prelude::Name,
    eval_key: lean_obj::Obj,
    on_added: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.KeyedDeclsAttribute.ExtensionState")]
pub struct ExtensionState<T0> {
    new_entries: crate::List<OLeanEntry>,
    table: lean_obj::Obj,
    decl_names: lean_obj::Obj,
    erased: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.KeyedDeclsAttribute.OLeanEntry")]
#[derive(LeanInhabited)]
#[lean(default = <OLeanEntry as OLeanEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct OLeanEntry {
    key: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct KeyedDeclsAttribute<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct AttributeEntry<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Def<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ExtensionState<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct OLeanEntry;
}
