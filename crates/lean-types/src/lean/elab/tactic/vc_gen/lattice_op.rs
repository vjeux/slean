//! Lean module `Lean.Elab.Tactic.VCGen.LatticeOp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.LatticeOp")]
pub struct LatticeOp {
    head: crate::init::prelude::Name,
    num_const: lean_obj::Nat,
    rewrites: lean_obj::LArray<crate::init::prelude::Name>,
    #[lean("terminal?")]
    terminal_q: crate::Option<crate::init::prelude::Name>,
    #[lean("applies?")]
    applies_q: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LatticeOp;
}
