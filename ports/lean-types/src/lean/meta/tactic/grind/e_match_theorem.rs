//! Lean module `Lean.Meta.Tactic.Grind.EMatchTheorem`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Grind.CheckCoverageResult")]
pub enum CheckCoverageResult {
    Ok,
    Missing { pos: crate::List<lean_obj::Nat> },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.GenPatternInfo")]
#[derive(LeanRepr)]
#[lean(borrowed(Repr))]
pub struct GenPatternInfo {
    heq: bool,
    h_idx: lean_obj::Nat,
    x_idx: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.MinIndexableMode")]
pub enum MinIndexableMode {
    Yes,
    No,
    Both,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.NormalizePattern.PatternArgKind")]
#[derive(LeanRepr)]
pub enum PatternArgKind {
    Relevant,
    InstImplicit,
    Proof,
    TypeFormer,
    OutParam,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SymbolPriorityEntry")]
#[derive(LeanInhabited)]
#[lean(default = <SymbolPriorityEntry as SymbolPriorityEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0)))]
pub struct SymbolPriorityEntry {
    decl_name: crate::init::prelude::Name,
    prio: lean_obj::Nat,
}

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.NormalizePattern.ParentKind"
)]
pub enum ParentKind {
    Regular,
    EqBwdPattern,
    GenPattern,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CheckCoverageResult;
    pub struct GenPatternInfo;
    pub struct SymbolPriorityEntry;
}
