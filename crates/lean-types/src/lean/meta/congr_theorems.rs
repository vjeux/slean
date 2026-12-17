//! Lean module `Lean.Meta.CongrTheorems`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.CongrArgKind")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::congr_theorems::CongrArgKind::Fixed)]
pub enum CongrArgKind {
    Fixed,
    FixedNoParam,
    Eq,
    Cast,
    Heq,
    SubsingletonInst,
}

#[lean_obj::lean_struct("Lean.Meta.CongrTheorem")]
pub struct CongrTheorem {
    r#type: crate::lean::expr::Expr,
    proof: crate::lean::expr::Expr,
    arg_kinds: lean_obj::LArray<crate::Boxed<CongrArgKind>>,
}

#[lean_obj::lean_enum("_private.Lean.Meta.CongrTheorems.0.Lean.Meta.EqInfo")]
pub enum EqInfo {
    Hyp {
        fvar_id: crate::lean::expr::FVarId,
    },
    DecSubsingleton {
        lhs: crate::lean::expr::FVarId,
        rhs: crate::lean::expr::FVarId,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CongrTheorem;
    pub struct EqInfo;
}
