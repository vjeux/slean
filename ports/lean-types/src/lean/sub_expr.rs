//! Lean module `Lean.SubExpr`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.SubExpr")]
#[derive(LeanInhabited)]
#[lean(default = <SubExpr as SubExprApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(1)))]
pub struct SubExpr {
    expr: crate::lean::expr::Expr,
    pos: lean_obj::Nat,
}

/// `Lean.SubExpr.Pos`, as derived instances read a field of that type (lean-derive's `cast`): a `Nat`,
/// which JSON has as the path it stands for (`"/1/0"`), by instances of its own.
pub type Pos = lean_obj::Lean<kinds::Pos>;

#[lean_obj::lean_enum("Lean.SubExpr.GoalLocation")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(ctor = "hyp", variant = Hyp, mk = <GoalLocation as GoalLocationApi>::hyp(a0), fields(a0: crate::lean::expr::FVarId = _))]
#[lean(ctor = "hypType", variant = HypType, mk = <GoalLocation as GoalLocationApi>::hyp_type(a0, a1), fields(a0: crate::lean::expr::FVarId = _, a1: lean_obj::Nat as crate::lean::sub_expr::Pos = _))]
#[lean(ctor = "hypValue", variant = HypValue, mk = <GoalLocation as GoalLocationApi>::hyp_value(a0, a1), fields(a0: crate::lean::expr::FVarId = _, a1: lean_obj::Nat as crate::lean::sub_expr::Pos = _))]
#[lean(ctor = "target", variant = Target, mk = <GoalLocation as GoalLocationApi>::target(a0), fields(a0: lean_obj::Nat as crate::lean::sub_expr::Pos = _))]
pub enum GoalLocation {
    Hyp(crate::lean::expr::FVarId),
    HypType(crate::lean::expr::FVarId, lean_obj::Nat),
    HypValue(crate::lean::expr::FVarId, lean_obj::Nat),
    Target(lean_obj::Nat),
}

#[lean_obj::lean_struct("Lean.SubExpr.GoalsLocation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct GoalsLocation {
    mvar_id: crate::lean::expr::MVarId,
    loc: GoalLocation,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SubExpr;
    pub struct GoalLocation;
    pub struct GoalsLocation;
    pub struct Pos;
}

impl lean_obj::Kind for kinds::Pos {
    type View<'a> = &'a lean_obj::Nat;
    fn view(o: &lean_obj::Obj) -> &lean_obj::Nat {
        <lean_obj::Nat as lean_obj::Value>::cast_ref(o)
    }
    fn matches(_: &lean_obj::Obj) -> bool {
        true
    }
}
