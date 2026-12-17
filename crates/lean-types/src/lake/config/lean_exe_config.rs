//! Lean module `Lake.Config.LeanExeConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.LeanExeConfig")]
pub struct LeanExeConfig {
    to_lean_config: crate::lake::config::lean_config::LeanConfig,
    src_dir: crate::init::system::file_path::FilePath,
    root: crate::init::prelude::Name,
    exe_name: lean_obj::LString,
    needs: lean_obj::LArray<crate::lake::build::key::BuildKey>,
    extra_dep_targets: lean_obj::LArray<crate::init::prelude::Name>,
    support_interpreter: bool,
    native_facets: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LeanExeConfig;
}
