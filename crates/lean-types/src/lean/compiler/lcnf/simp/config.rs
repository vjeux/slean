//! Lean module `Lean.Compiler.LCNF.Simp.Config`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.Simp.Config")]
#[derive(LeanInhabited)]
#[lean(default = <Config as ConfigApi>::mk(false, false, false, true))]
pub struct Config {
    eta_poly: bool,
    inline_partial: bool,
    implemented_by: bool,
    inline_defs: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
}
