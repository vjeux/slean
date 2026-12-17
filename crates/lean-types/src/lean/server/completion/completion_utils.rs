//! Lean module `Lean.Server.Completion.CompletionUtils`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.Completion.ContextualizedCompletionInfo")]
pub struct ContextualizedCompletionInfo {
    hover_info: HoverInfo,
    ctx: crate::lean::elab::info_tree::types::ContextInfo,
    info: crate::lean::elab::info_tree::types::CompletionInfo,
}

#[lean_obj::lean_enum("Lean.Server.Completion.HoverInfo")]
pub enum HoverInfo {
    After,
    Inside { delta: lean_obj::Nat },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ContextualizedCompletionInfo;
    pub struct HoverInfo;
}
