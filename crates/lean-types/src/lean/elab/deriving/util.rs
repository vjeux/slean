//! Lean module `Lean.Elab.Deriving.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Deriving.Context")]
pub struct Context {
    inst_name: crate::init::prelude::Name,
    type_infos: lean_obj::LArray<crate::lean::declaration::InductiveVal>,
    aux_fun_names: lean_obj::LArray<crate::init::prelude::Name>,
    use_partial: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Deriving.Header")]
pub struct Header {
    binders: lean_obj::LArray<crate::init::prelude::TSyntax>,
    arg_names: lean_obj::LArray<crate::init::prelude::Name>,
    target_names: lean_obj::LArray<crate::init::prelude::Name>,
    target_type: crate::init::prelude::TSyntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Header;
}
