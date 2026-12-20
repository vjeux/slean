//! Lean module `Lean.Meta.Tactic.OneFieldStructure`: its structures as Rust items (spec 016).

#[lean_obj::lean_struct("Lean.Meta.OneFieldStructure.Bijection")]
pub struct Bijection {
    is_ctor: bool,
    ctor_val: crate::lean::declaration::ConstructorVal,
    us: crate::List<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.OneFieldStructure.BijectionWrappedFVar")]
pub struct BijectionWrappedFVar {
    fvar_id: crate::lean::expr::FVarId,
    bijections_inside_out: crate::List<Bijection>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Bijection;
    pub struct BijectionWrappedFVar;
}
