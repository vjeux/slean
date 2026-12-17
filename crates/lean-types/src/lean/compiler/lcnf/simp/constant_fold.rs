//! Lean module `Lean.Compiler.LCNF.Simp.ConstantFold`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.ConstantFold.FolderEntry")]
pub struct FolderEntry {
    to_folder_olean_entry: FolderOleanEntry,
    folder: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.ConstantFold.FolderOleanEntry")]
pub struct FolderOleanEntry {
    decl_name: crate::init::prelude::Name,
    folder_decl_name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.ConstantFold.Literal")]
pub struct Literal<T0> {
    get_lit: lean_obj::Obj,
    mk_lit: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FolderEntry;
    pub struct FolderOleanEntry;
    pub struct Literal<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
