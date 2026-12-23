//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.DSimpCacheId")]
pub enum DSimpCacheId {
    Rewrite,
    Reduction,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.Hyp")]
#[derive(LeanInhabited)]
#[lean(default = <Hyp as HypApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <HypSource as crate::derive::Inhabited>::default_value()))]
pub struct Hyp {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    source: HypSource,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.HypSource")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <HypSource as HypSourceApi>::lctx(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub enum HypSource {
    Lctx {
        fvar: crate::lean::expr::FVarId,
    },
    EnumDomain {
        n: crate::init::prelude::Name,
    },
    StructureProjection {
        e: crate::lean::expr::Expr,
    },
    AndFlattened {
        s: crate::lean::meta::tactic::bv_decide::normalize::basic::HypSource,
    },
    Grind,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.MatchKind")]
pub enum MatchKind {
    SimpleEnum {
        info: crate::lean::declaration::InductiveVal,
        ctors: lean_obj::LArray<crate::lean::declaration::ConstructorVal>,
    },
    EnumWithDefault {
        info: crate::lean::declaration::InductiveVal,
        ctors: lean_obj::LArray<crate::lean::declaration::ConstructorVal>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.Mode")]
pub enum Mode {
    Solve {
        restricted_types: crate::Option<lean_obj::LArray<crate::init::prelude::Name>>,
    },
    Push,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.Pass")]
pub struct Pass {
    name: crate::init::prelude::Name,
    #[lean("run'")]
    run_prime: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessContext",
    ctor = "_private.Lean.Meta.Tactic.BVDecide.Normalize.Basic.0.Lean.Meta.Tactic.BVDecide.Normalize.PreProcessContext.mk"
)]
pub struct PreProcessContext {
    config: crate::lean_std::tactic::bv_decide::syntax::BVDecideConfig,
    mode: Mode,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Tactic.BVDecide.Normalize.PreProcessState",
    state = 5,
    carries
)]
pub struct PreProcessState {
    caches: crate::lean::meta::tactic::grind::bv_decide::types::Caches,
    type_analysis: TypeAnalysis,
    target: Target,
    hypotheses: lean_obj::LArray<Hyp>,
    did_change: bool,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.SimpCacheId")]
pub enum SimpCacheId {
    Rewrite,
    Ac,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.Target", carries)]
#[derive(LeanInhabited)]
#[lean(default = <Target as TargetApi>::mvar_id_target(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value()))]
pub enum Target {
    MvarIdTarget {
        mvar: crate::lean::expr::MVarId,
    },
    GrindTarget {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.TypeAnalysis")]
pub struct TypeAnalysis {
    interesting_structures:
        crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
    interesting_enums: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
    interesting_matchers:
        crate::lean_std::data::hash_map::basic::HashMap<crate::init::prelude::Name, MatchKind>,
    uninteresting: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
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
    pub struct MatchKind;
    pub struct Mode;
    pub struct Pass;
    pub struct PreProcessContext;
    pub struct PreProcessState;
    pub struct Target;
    pub struct TypeAnalysis;
}
