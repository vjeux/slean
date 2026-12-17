//! Lean module `Lake.Config.TargetConfig`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.TargetConfig")]
pub struct TargetConfig {
    fetch_fn: lean_obj::Obj,
    format: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct TargetConfig;
}
