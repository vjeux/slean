//! Lean module `Lean.DeclKeyedMap`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.DeclKeyedMap")]
pub struct DeclKeyedMap<T0, T1> {
    imported: ImportedDeclKeyedMap<T0, T1>,
    removed: lean_obj::Obj,
    added: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.ImportedDeclKeyedMap")]
pub struct ImportedDeclKeyedMap<T0, T1> {
    consts: crate::lean::const_trie::ImportedConsts<crate::lean::declaration::ConstantInfo>,
    owned_keys: lean_obj::LArray<lean_obj::LArray<T0>>,
    owned_vals: lean_obj::LArray<lean_obj::LArray<T1>>,
    foreign: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DeclKeyedMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct ImportedDeclKeyedMap<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
