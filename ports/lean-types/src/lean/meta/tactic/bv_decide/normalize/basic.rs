//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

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

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.Pass")]
pub struct Pass {
    name: crate::init::prelude::Name,
    #[lean("run'")]
    run_prime: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Tactic.BVDecide.Normalize.PreProcessState")]
pub struct PreProcessState {
    rewrite_cache: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    ac_nf_cache: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
    type_analysis: TypeAnalysis,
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
    pub struct Pass;
    pub struct PreProcessState;
    pub struct TypeAnalysis;
}
