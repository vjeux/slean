//! Lean module `Lake.Config.ConfigDecl`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.ConfigDecl")]
pub struct ConfigDecl {
    pkg: crate::init::prelude::Name,
    name: crate::init::prelude::Name,
    kind: crate::init::prelude::Name,
    config: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lake.PConfigDecl", trivial)]
pub struct PConfigDecl {
    to_config_decl: ConfigDecl,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConfigDecl;
    pub struct PConfigDecl;
}
