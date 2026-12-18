//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Hyp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.Hyp")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <Hyp as HypApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <HypSource as crate::derive::Inhabited>::default_value()))]
pub struct Hyp {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    source: HypSource,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.HypSource")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(skip(BEq), skip(Hashable), skip(Inhabited), skip(Elim))]
#[lean(default = <HypSource as HypSourceApi>::lctx(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub enum HypSource {
    Lctx { fvar: crate::lean::expr::FVarId },
    EnumDomain { n: crate::init::prelude::Name },
    StructureProjection { e: crate::lean::expr::Expr },
    AndFlattened { s: HypSource },
    Grind,
    Cegar,
    Epr,
}

/// `Hash`/`Eq` of [`Hyp`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::Hyp {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Tactic_BVDecide_Normalize_instHashableHyp___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Tactic_BVDecide_Normalize_instBEqHyp___lam__0(a, b)
    }
}

/// `Hash`/`Eq` of [`HypSource`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::HypSource {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<HypSource as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <HypSource as lean_obj::Value>::cast_ref(a),
            <HypSource as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Hyp;
    pub struct HypSource;
}
