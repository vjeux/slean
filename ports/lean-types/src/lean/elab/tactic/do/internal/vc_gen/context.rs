//! Lean module `Lean.Elab.Tactic.Do.Internal.VCGen.Context`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.BackwardRules")]
pub struct BackwardRules {
    triple_intro: crate::lean::meta::sym::apply::BackwardRule,
    state_arg_intro: crate::lean::meta::sym::apply::BackwardRule,
    prop_pre_intro: crate::lean::meta::sym::apply::BackwardRule,
    of_prop_pre_intro: crate::lean::meta::sym::apply::BackwardRule,
    of_prop_meet_pre_intro: crate::lean::meta::sym::apply::BackwardRule,
    i_sup_pre_intro: crate::lean::meta::sym::apply::BackwardRule,
    true_pre_intro: crate::lean::meta::sym::apply::BackwardRule,
    elim_pre: crate::lean::meta::sym::apply::BackwardRule,
    and_intro: crate::lean::meta::sym::apply::BackwardRule,
    refl: crate::lean::meta::sym::apply::BackwardRule,
    meet_top: crate::lean::meta::sym::apply::BackwardRule,
    forall_intro: crate::lean::meta::sym::apply::BackwardRule,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.Context")]
pub struct Context {
    backward_rules: BackwardRules,
    frame_procs: crate::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcs,
    hyp_simp_methods: crate::Option<crate::lean::meta::sym::simp::simp_m::Methods>,
    trivial: bool,
    #[lean("useJP")]
    use_jp: bool,
    error_on_missing_spec: bool,
    debug: bool,
    internalize: bool,
    invariant_alts: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::init::prelude::Syntax,
    >,
    #[lean("untilPat?")]
    until_pat_q: crate::Option<crate::lean::meta::sym::pattern::Pattern>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.FrameDB")]
pub struct FrameDB {
    tree: crate::lean::meta::discr_tree::types::DiscrTree<lean_obj::Nat>,
    entries: lean_obj::LArray<FrameEntry>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.FrameEntry")]
#[derive(LeanInhabited)]
#[lean(default = <FrameEntry as FrameEntryApi>::mk(<crate::lean::meta::sym::pattern::Pattern as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::Option<crate::init::prelude::Name>>>::new(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::Nat::from_u64(0), false))]
pub struct FrameEntry {
    pat: crate::lean::meta::sym::pattern::Pattern,
    var_names: lean_obj::LArray<crate::Option<crate::init::prelude::Name>>,
    frame_stx: crate::init::prelude::Syntax,
    src_idx: lean_obj::Nat,
    retired: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.Scope")]
#[derive(LeanInhabited)]
#[lean(default = <Scope as ScopeApi>::mk(<crate::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorems as crate::derive::Inhabited>::default_value(), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()), <crate::Option<crate::lean::expr::FVarId> as crate::OptionApi<_>>::none(), lean_obj::Nat::from_u64(0)))]
pub struct Scope {
    specs: crate::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorems,
    jps: lean_obj::Obj,
    #[lean("lastLiftedPre?")]
    last_lifted_pre_q: crate::Option<crate::lean::expr::FVarId>,
    next_decl_idx: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Do.Internal.VCGen.State", state = 6, carries)]
pub struct State {
    spec_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    split_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    lattice_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    frame_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        crate::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameBackwardRule,
    >,
    #[lean("frameDB")]
    frame_db: FrameDB,
    invariants: lean_obj::LArray<crate::lean::expr::MVarId>,
    vcs: lean_obj::LArray<crate::lean::meta::tactic::grind::types::Goal>,
    simp_state: crate::lean::meta::sym::simp::simp_m::State,
    fuel: crate::lean::elab::tactic::r#do::vc_gen::basic::Fuel,
    inline_handled_invariants: crate::lean_std::data::hash_set::basic::HashSet<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BackwardRules;
    pub struct Context;
    pub struct FrameDB;
    pub struct FrameEntry;
    pub struct Scope;
    pub struct State;
}
