//! Lean module `Lean.Meta.Tactic.Contradiction`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Contradiction.Config")]
pub struct Config {
    use_decide: bool,
    empty_type: bool,
    search_fuel: lean_obj::Nat,
    gen_diseq: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
}
