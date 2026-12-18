//! Lean module `Lean.Parser.Module`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Parser.ModuleParserState")]
#[derive(LeanInhabited)]
#[lean(default = <ModuleParserState as ModuleParserStateApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)), false, <crate::Option<crate::init::prelude::PosRaw> as crate::OptionApi<_>>::some(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)))))]
pub struct ModuleParserState {
    pos: crate::init::prelude::PosRaw,
    recovering: bool,
    #[lean("leadingStartPos?")]
    leading_start_pos_q: crate::Option<crate::init::prelude::PosRaw>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ModuleParserState;
}

pub mod syntax;
