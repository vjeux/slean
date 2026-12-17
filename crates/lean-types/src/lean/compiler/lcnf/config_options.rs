//! Lean module `Lean.Compiler.LCNF.ConfigOptions`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Compiler.LCNF.ConfigOptions")]
#[derive(LeanInhabited)]
#[lean(default = <ConfigOptions as ConfigOptionsApi>::mk(lean_obj::Nat::from_u64(1), lean_obj::Nat::from_u64(1), lean_obj::Nat::from_u64(16), false, true, lean_obj::Nat::from_u64(64), true))]
pub struct ConfigOptions {
    small_threshold: lean_obj::Nat,
    max_rec_inline: lean_obj::Nat,
    max_rec_inline_if_reduce: lean_obj::Nat,
    check_types: bool,
    extract_closed: bool,
    max_rec_specialize: lean_obj::Nat,
    reset_reuse: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConfigOptions;
}
