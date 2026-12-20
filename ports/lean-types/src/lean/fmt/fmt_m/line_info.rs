//! Lean module `Lean.Fmt.FmtM.LineInfo`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.LineInfo")]
pub struct LineInfo {
    length: lean_obj::Nat,
    indentation: lean_obj::Nat,
    range: crate::init::data::string::subslice::Subslice,
}

#[lean_obj::lean_struct("Lean.Fmt.SyntaxLineInfo")]
#[derive(LeanInhabited)]
#[lean(default =<SyntaxLineInfo as SyntaxLineInfoApi>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::Nat::from_u64 (0), lean_obj::LString::new ("") ,<lean_obj::LArray<crate::lean::syntax::Range>>:: new () ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0)) ,<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>:: mk (lean_obj::Nat::from_u64 (0))))]
pub struct SyntaxLineInfo {
    length: lean_obj::Nat,
    indentation: lean_obj::Nat,
    line: lean_obj::LString,
    token_ranges: lean_obj::LArray<crate::lean::syntax::Range>,
    start_pos: crate::init::prelude::PosRaw,
    end_pos: crate::init::prelude::PosRaw,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LineInfo;
    pub struct SyntaxLineInfo;
}
