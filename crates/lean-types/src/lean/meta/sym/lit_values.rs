//! Lean module `Lean.Meta.Sym.LitValues`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Sym.BitVecValue")]
pub struct BitVecValue {
    n: lean_obj::Nat,
    val: crate::init::prelude::BitVec,
}

#[lean_obj::lean_struct("Lean.Meta.Sym.FinValue")]
pub struct FinValue {
    n: lean_obj::Nat,
    val: crate::init::prelude::Fin,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BitVecValue;
    pub struct FinValue;
}
