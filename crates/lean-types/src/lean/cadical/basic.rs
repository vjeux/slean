//! Lean module `Lean.Cadical.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.Cadical.Solver",
    ctor = "_private.Lean.Cadical.Basic.0.Lean.Cadical.Solver.ofNative"
)]
pub struct Solver {
    solver: lean_obj::Obj,
}

/// `Lean.Cadical.State`, represented by its field `bits`.
pub type State = u16;

#[lean_obj::lean_enum("Lean.Cadical.Status")]
#[derive(LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::cadical::basic::Status::Satisfiable)]
pub enum Status {
    Satisfiable,
    Unsatisfiable,
    Unknown,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Solver;
}
