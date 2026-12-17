//! Lean module `Lean.Language.Lean`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Language.Lean.LeanProcessingContext")]
pub struct LeanProcessingContext {
    to_processing_context: crate::lean::language::basic::ProcessingContext,
    #[lean("firstDiffPos?")]
    first_diff_pos_q: crate::Option<crate::init::prelude::PosRaw>,
}

#[lean_obj::lean_struct("Lean.Language.Lean.SetupImportsResult")]
pub struct SetupImportsResult {
    main_module_name: crate::init::prelude::Name,
    #[lean("package?")]
    package_q: crate::Option<lean_obj::LString>,
    is_module: bool,
    imports: lean_obj::LArray<crate::lean::setup::Import>,
    opts: crate::lean::data::options::Options,
    trust_level: u32,
    import_arts: lean_obj::Obj,
    plugins: lean_obj::LArray<crate::lean::setup::Plugin>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LeanProcessingContext;
    pub struct SetupImportsResult;
}

pub mod types;
pub mod util;
