//! Lean module `Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.BoolExpr")]
#[derive(LeanHashable)]
#[lean(skip(Hashable), skip(Elim))]
pub enum BoolExpr<T0> {
    Literal(T0),
    Const(bool),
    Not(BoolExpr<T0>),
    Gate(#[lean(scalar = u8)] Gate, BoolExpr<T0>, BoolExpr<T0>),
    Ite(BoolExpr<T0>, BoolExpr<T0>, BoolExpr<T0>),
}

#[lean_obj::lean_enum("Std.Tactic.BVDecide.Gate")]
#[derive(LeanHashable)]
#[lean(skip(Hashable), skip(Elim))]
pub enum Gate {
    And,
    Xor,
    Beq,
    Or,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BoolExpr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
