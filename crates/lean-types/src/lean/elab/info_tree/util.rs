//! Lean module `Lean.Elab.InfoTree.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.GoalsAtResult")]
pub struct GoalsAtResult {
    ctx_info: crate::lean::elab::info_tree::types::ContextInfo,
    tactic_info: crate::lean::elab::info_tree::types::TacticInfo,
    use_after: bool,
    indented: bool,
    hanging_by: bool,
    priority: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.HoverableInfoPrio")]
#[derive(LeanBEq)]
pub struct HoverableInfoPrio {
    is_hover_pos_on_stop: bool,
    size: lean_obj::Nat,
    is_variable_info: bool,
    is_partial_term_info: bool,
}

#[lean_obj::lean_struct("Lean.Elab.InfoWithCtx")]
pub struct InfoWithCtx {
    ctx: crate::lean::elab::info_tree::types::ContextInfo,
    info: crate::lean::elab::info_tree::types::Info,
    children: crate::lean::data::persistent_array::PersistentArray<
        crate::lean::elab::info_tree::types::InfoTree,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct GoalsAtResult;
    pub struct HoverableInfoPrio;
    pub struct InfoWithCtx;
}
