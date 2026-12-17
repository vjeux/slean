//! Lean module `Init.Data.AC`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Data.AC.ContextInformation")]
pub struct ContextInformation<T0> {
    is_neutral: lean_obj::Obj,
    is_comm: lean_obj::Obj,
    is_idem: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Data.AC.EvalInformation")]
pub struct EvalInformation<T0, T1> {
    arbitrary: lean_obj::Obj,
    eval_op: lean_obj::Obj,
    eval_var: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Data.AC.Expr")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Expr as ExprApi>::var(lean_obj::Nat::from_u64(0)))]
pub enum Expr {
    Var { x: lean_obj::Nat },
    Op { lhs: Expr, rhs: Expr },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ContextInformation<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct EvalInformation<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Expr;
}
