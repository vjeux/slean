//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.DSimpCacheId")]
pub enum DSimpCacheId {
    Rewrite,
    Reduction,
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
    keep_caches: bool,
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
    hypotheses: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>,
    did_change: bool,
    epr_bv_problem: crate::lean::meta::tactic::bv_decide::epr::basic::EprBvProblem,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.SimpCacheId")]
pub enum SimpCacheId {
    Rewrite,
    Ac,
}

#[lean_obj::lean_enum("Lean.Meta.Tactic.BVDecide.Normalize.Target", carries)]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Target as TargetApi>::hyp_target(<crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>>::new()))]
pub enum Target {
    HypTarget {
        mvar: crate::lean::expr::MVarId,
        hyps: lean_obj::LArray<crate::lean::meta::tactic::bv_decide::normalize::hyp::Hyp>,
    },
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

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchKind;
    pub struct Mode;
    pub struct Pass;
    pub struct PreProcessContext;
    pub struct PreProcessState;
    pub struct Target;
    pub struct TypeAnalysis;
}
