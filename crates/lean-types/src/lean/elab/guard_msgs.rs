//! Lean module `Lean.Elab.GuardMsgs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.GuardMsgs.FilterSpec")]
pub enum FilterSpec {
    Check,
    Drop,
    Pass,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.GuardMsgs.GuardMsgsSpec")]
pub struct GuardMsgsSpec {
    filter_fn: lean_obj::Obj,
    #[lean(scalar = u8)]
    whitespace: WhitespaceMode,
    #[lean(scalar = u8)]
    ordering: MessageOrdering,
    report_positions: bool,
    substring: bool,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.GuardMsgs.MessageOrdering")]
pub enum MessageOrdering {
    Exact,
    Sorted,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.GuardMsgs.WhitespaceMode")]
pub enum WhitespaceMode {
    Exact,
    Normalized,
    Lax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GuardMsgsSpec;
}
