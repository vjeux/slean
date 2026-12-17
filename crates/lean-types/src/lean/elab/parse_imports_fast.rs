//! Lean module `Lean.Elab.ParseImportsFast`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ParseImports.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(lean_obj::LArray::from_vec(vec![]), <crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)), false, <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), false, false, false, false))]
pub struct State {
    imports: lean_obj::LArray<crate::lean::setup::Import>,
    pos: crate::init::prelude::PosRaw,
    bad_modifier: bool,
    #[lean("error?")]
    error_q: crate::Option<lean_obj::LString>,
    is_module: bool,
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

#[lean_obj::lean_struct("Lean.PrintImportResult")]
#[derive(LeanToJson)]
pub struct PrintImportResult {
    #[lean("result?")]
    result_q: crate::Option<crate::lean::setup::ModuleHeader>,
    errors: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.PrintImportsResult", trivial)]
#[derive(LeanToJson)]
pub struct PrintImportsResult {
    imports: lean_obj::LArray<PrintImportResult>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
    pub struct PrintImportResult;
    pub struct PrintImportsResult;
}
