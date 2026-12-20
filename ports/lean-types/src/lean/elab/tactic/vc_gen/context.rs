//! Lean module `Lean.Elab.Tactic.VCGen.Context`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.BackwardRules")]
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

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.Context")]
pub struct Context {
    backward_rules: BackwardRules,
    frame_procs: crate::lean::elab::tactic::vc_gen::frame_proc::FrameProcs,
    rintros: crate::lean::meta::discr_tree::types::DiscrTree<
        crate::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntry,
    >,
    simp_methods: crate::Option<crate::lean::meta::sym::simp::simp_m::Methods>,
    simp_config: crate::lean::meta::sym::simp::simp_m::Config,
    #[lean("useJP")]
    use_jp: bool,
    error_on_missing_spec: bool,
    debug: bool,
    internalize: bool,
    invariant_alts: crate::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        crate::init::prelude::Syntax,
    >,
    term_ctx: crate::lean::elab::term::term_elab_m::Context,
    level_names: crate::List<crate::init::prelude::Name>,
    #[lean("untilPat?")]
    until_pat_q: crate::Option<crate::lean::meta::sym::pattern::Pattern>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameDB")]
pub struct FrameDB {
    tree: crate::lean::meta::discr_tree::types::DiscrTree<lean_obj::Nat>,
    entries: lean_obj::LArray<FrameEntry>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.FrameEntry")]
#[derive(LeanInhabited)]
#[lean(default = <FrameEntry as FrameEntryApi>::mk(<crate::lean::meta::sym::pattern::Pattern as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::Option<crate::init::prelude::Name>>>::new(), <crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), lean_obj::Nat::from_u64(0), false))]
pub struct FrameEntry {
    pat: crate::lean::meta::sym::pattern::Pattern,
    var_names: lean_obj::LArray<crate::Option<crate::init::prelude::Name>>,
    frame_stx: crate::init::prelude::Syntax,
    src_idx: lean_obj::Nat,
    retired: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.JoinPoint")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <JoinPoint as JoinPointApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), <crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0)))]
pub struct JoinPoint {
    spec: crate::lean::expr::Expr,
    top: crate::lean::expr::Expr,
    hyp: crate::lean::expr::MVarId,
    rhs_goal: crate::lean::expr::MVarId,
    num_states: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.Jump")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default =<Jump as JumpApi>:: mk (< crate::lean::expr::MVarId as crate::derive::Inhabited>:: default_value () ,<lean_obj::LArray<crate::lean::expr::Expr>>:: new () ,<Scope as crate::derive::Inhabited>:: default_value ()))]
pub struct Jump {
    proof: crate::lean::expr::MVarId,
    args: lean_obj::LArray<crate::lean::expr::Expr>,
    scope: Scope,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.Scope")]
#[derive(LeanInhabited)]
#[lean(default =<Scope as ScopeApi>:: mk (< crate::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems as crate::derive::Inhabited>:: default_value () ,<crate::Option<crate::lean::expr::FVarId> as crate::OptionApi<_>>:: none (), lean_obj::Nat::from_u64 (0), lean_obj::Value::into_obj (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>:: leaf ()), lean_obj::Value::into_obj (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>:: leaf ()), lean_obj::Value::into_obj (< crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>:: leaf ())))]
pub struct Scope {
    specs: crate::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems,
    #[lean("lastLiftedPre?")]
    last_lifted_pre_q: crate::Option<crate::lean::expr::FVarId>,
    next_decl_idx: lean_obj::Nat,
    join_points: lean_obj::Obj,
    eqs: lean_obj::Obj,
    substs: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.VCGen.State")]
pub struct State {
    spec_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    wp_split_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        >,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    assertion_split_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<
            crate::init::prelude::Name,
            crate::Prod<
                crate::Boxed<bool>,
                crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
            >,
        >,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    lattice_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    frame_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::meta::sym::expr_ptr::ExprPtr, lean_obj::Nat>,
        crate::lean::elab::tactic::vc_gen::frame_proc::FrameBackwardRule,
    >,
    rintro_backward_rule_cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::lean::meta::sym::apply::BackwardRule,
    >,
    #[lean("frameDB")]
    frame_db: FrameDB,
    invariants: lean_obj::LArray<crate::lean::expr::MVarId>,
    vcs: lean_obj::LArray<crate::lean::meta::tactic::grind::types::Goal>,
    simp_state: crate::lean::meta::sym::simp::simp_m::State,
    fuel: crate::lean::elab::tactic::r#do::vc_gen::basic::Fuel,
    pending_join_points: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::MVarId,
        crate::Prod<JoinPoint, lean_obj::LArray<Jump>>,
    >,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BackwardRules;
    pub struct Context;
    pub struct FrameDB;
    pub struct FrameEntry;
    pub struct JoinPoint;
    pub struct Jump;
    pub struct Scope;
    pub struct State;
}
