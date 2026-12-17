//! Lean module `Lean.Meta.Tactic.Try.Collect`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Try.Collector.Context", trivial)]
pub struct Context {
    config: crate::init::r#try::Config,
}

#[lean_obj::lean_struct("Lean.Meta.Try.Collector.InductionCandidate")]
pub struct InductionCandidate {
    fvar_id: crate::lean::expr::FVarId,
    val: crate::lean::declaration::InductiveVal,
}

#[lean_obj::lean_struct("Lean.Meta.Try.Collector.OrdSet")]
pub struct OrdSet<T0> {
    elems: lean_obj::LArray<T0>,
    set: crate::lean_std::data::hash_set::basic::HashSet<T0>,
}

#[lean_obj::lean_struct("Lean.Meta.Try.Collector.Result")]
pub struct Result {
    all_consts: OrdSet<crate::init::prelude::Name>,
    unfold_candidates: OrdSet<crate::init::prelude::Name>,
    eqn_candidates: OrdSet<crate::init::prelude::Name>,
    fun_ind_candidates: crate::lean::meta::tactic::fun_ind_collect::SeenCalls,
    ind_candidates: lean_obj::LArray<InductionCandidate>,
    lib_search_results: OrdSet<
        crate::Prod<
            crate::init::prelude::Name,
            crate::lean::meta::tactic::grind::extension::EMatchTheoremKind,
        >,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct InductionCandidate;
    pub struct OrdSet<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Result;
}
