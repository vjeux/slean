//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.AC`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Lean.Meta.Tactic.BVDecide.Normalize.Op",
    ctor = "Lean.Meta.Tactic.BVDecide.Normalize.Op.mul",
    trivial,
    inductive
)]
#[derive(LeanBEq, LeanRepr)]
#[lean(no_red(Repr))]
pub struct Op {
    w: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.SharedCoefficients")]
pub struct SharedCoefficients {
    common: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Nat>,
    x: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Nat>,
    y: crate::lean_std::data::hash_map::basic::HashMap<lean_obj::Nat, lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.VarState")]
pub struct VarState {
    op: Op,
    expr_to_var_index:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::Expr, lean_obj::Nat>,
    var_to_expr: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Op;
    pub struct SharedCoefficients;
    pub struct VarState;
}
