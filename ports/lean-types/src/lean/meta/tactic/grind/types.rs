//! Lean module `Lean.Meta.Tactic.Grind.Types`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Grind.ActionResult")]
#[derive(LeanInhabited)]
#[lean(default = <ActionResult as ActionResultApi>::closed(<crate::List<crate::init::prelude::TSyntax> as crate::ListApi<_>>::nil()))]
pub enum ActionResult {
    Closed {
        seq: crate::List<crate::init::prelude::TSyntax>,
    },
    Stuck {
        gs: crate::List<Goal>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.ActivateNextGuardResult")]
pub enum ActivateNextGuardResult {
    Ready,
    Next {
        guard: crate::lean::expr::Expr,
        pending: crate::List<TheoremGuard>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.AnchorRef")]
pub struct AnchorRef {
    num_digits: lean_obj::Nat,
    anchor_prefix: u64,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.CanonArgKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct CanonArgKey {
    f: crate::lean::expr::Expr,
    i: lean_obj::Nat,
    arg: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.CaseTrace")]
#[derive(LeanInhabited)]
#[lean(default = <CaseTrace as CaseTraceApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <SplitSource as crate::derive::Inhabited>::default_value()))]
pub struct CaseTrace {
    expr: crate::lean::expr::Expr,
    i: lean_obj::Nat,
    num: lean_obj::Nat,
    source: SplitSource,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Clean.State")]
#[derive(LeanInhabited)]
#[lean(default = <CleanState as CleanStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct CleanState {
    used: lean_obj::Obj,
    next: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.CongrTheoremCacheKey")]
pub struct CongrTheoremCacheKey {
    f: crate::lean::expr::Expr,
    num_args: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Context")]
pub struct Context {
    simp: crate::lean::meta::tactic::simp::types::Context,
    simp_methods: crate::lean::meta::tactic::simp::types::Methods,
    sym_simp_methods: crate::lean::meta::sym::simp::simp_m::Methods,
    sym_d_simp_methods: crate::lean::meta::sym::d_simp::d_simp_m::Methods,
    config: crate::init::grind::config::Config,
    identity: crate::init::prelude::Name,
    active_solvers: lean_obj::LArray<lean_obj::Nat>,
    filter_facts: bool,
    relevant_symbols: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    #[lean("anchorRefs?")]
    anchor_refs_q: crate::Option<lean_obj::LArray<AnchorRef>>,
    anchors: bool,
    cheap_cases: bool,
    report_m_var_issue: bool,
    split_source: SplitSource,
    ematch_diag_source: EMatchDiagSource,
    sym_prios: crate::lean::meta::tactic::grind::extension::SymbolPriorities,
    extensions: lean_obj::LArray<crate::lean::meta::tactic::grind::extension::ExtensionState>,
    debug: bool,
    ematch_diag: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Counters")]
#[derive(LeanInhabited)]
#[lean(default = <Counters as CountersApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Counters {
    thm: lean_obj::Obj,
    fvar_user_names: lean_obj::Obj,
    case: lean_obj::Obj,
    apps: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.DelayedTheoremInstance")]
#[derive(LeanInhabited)]
#[lean(default = <DelayedTheoremInstance as DelayedTheoremInstanceApi>::mk(<crate::lean::meta::tactic::grind::extension::EMatchTheorem as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), <crate::List<TheoremGuard> as crate::ListApi<_>>::nil(), <crate::List<EMatchDiagNode> as crate::ListApi<_>>::nil()))]
pub struct DelayedTheoremInstance {
    thm: crate::lean::meta::tactic::grind::extension::EMatchTheorem,
    proof: crate::lean::expr::Expr,
    prop: crate::lean::expr::Expr,
    generation: lean_obj::Nat,
    guards: crate::List<TheoremGuard>,
    sources: crate::List<EMatchDiagNode>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatch.State")]
#[derive(LeanInhabited)]
#[lean(default = <EMatchState as EMatchStateApi>::mk(lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj>>::new()), lean_obj::Nat::from_u64(0), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Value::into_obj(<crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>::new()), <lean_obj::LArray<lean_obj::Obj>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0))), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct EMatchState {
    thm_map: lean_obj::Obj,
    gmt: lean_obj::Nat,
    thms: lean_obj::Obj,
    new_thms: lean_obj::Obj,
    num_instances: lean_obj::Nat,
    num_delayed_instances: lean_obj::Nat,
    num: lean_obj::Nat,
    pre_instances: lean_obj::Obj,
    next_thm_idx: lean_obj::Nat,
    match_eq_names: lean_obj::Obj,
    delayed_thm_insts: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatchDiagInfo")]
#[derive(LeanInhabited)]
#[lean(default = <EMatchDiagInfo as EMatchDiagInfoApi>::mk(<crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::List<EMatchDiagNode> as crate::ListApi<_>>::nil(), <EMatchDiagNode as crate::derive::Inhabited>::default_value()))]
pub struct EMatchDiagInfo {
    lctx: crate::lean::local_context::LocalContext,
    sources: crate::List<EMatchDiagNode>,
    target: EMatchDiagNode,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.EMatchDiagNode")]
#[derive(LeanInhabited, LeanBEq, LeanHashable)]
#[lean(default = <EMatchDiagNode as EMatchDiagNodeApi>::mk(<crate::lean::meta::tactic::grind::theorems::Origin as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct EMatchDiagNode {
    origin: crate::lean::meta::tactic::grind::theorems::Origin,
    proof: crate::lean::expr::Expr,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.EMatchDiagSource")]
#[derive(LeanInhabited)]
#[lean(default = <EMatchDiagSource as EMatchDiagSourceApi>::ematch(<crate::lean::meta::tactic::grind::theorems::Origin as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub enum EMatchDiagSource {
    Ematch {
        origin: crate::lean::meta::tactic::grind::theorems::Origin,
        inst: crate::lean::expr::Expr,
    },
    Other,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.ENode")]
#[derive(LeanInhabited)]
#[lean(default = <ENode as ENodeApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::expr::Expr> as crate::OptionApi<_>>::none(), false, lean_obj::Nat::from_u64(1), false, false, false, false, lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <SolverTerms as SolverTermsApi>::nil(), true, <EMatchDiagSource as crate::derive::Inhabited>::default_value()))]
pub struct ENode {
    self_: crate::lean::expr::Expr,
    next: crate::lean::expr::Expr,
    root: crate::lean::expr::Expr,
    congr: crate::lean::expr::Expr,
    #[lean("target?")]
    target_q: crate::Option<crate::lean::expr::Expr>,
    #[lean("proof?")]
    proof_q: crate::Option<crate::lean::expr::Expr>,
    flipped: bool,
    size: lean_obj::Nat,
    interpreted: bool,
    ctor: bool,
    has_lambdas: bool,
    heq_proofs: bool,
    idx: lean_obj::Nat,
    generation: lean_obj::Nat,
    mt: lean_obj::Nat,
    s_terms: SolverTerms,
    #[lean("funCC")]
    fun_cc: bool,
    ematch_diag_source: EMatchDiagSource,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Goal")]
#[derive(LeanInhabited)]
#[lean(default = <Goal as GoalApi>::mk(<GoalState as crate::derive::Inhabited>::default_value(), <crate::lean::expr::MVarId as crate::derive::Inhabited>::default_value()))]
pub struct Goal {
    to_goal_state: GoalState,
    mvar_id: crate::lean::expr::MVarId,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.GoalState")]
#[derive(LeanInhabited)]
#[lean(default =<GoalState as GoalStateApi>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::Value::into_obj (< crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>:: mk (< crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>:: node (< lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>:: new ()) ,<lean_obj::LArray<lean_obj::Obj>>:: new (), lean_obj::Nat::from_u64 (0), 5usize, lean_obj::Nat::from_u64 (0))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::LArray::from_vec (vec ! []), lean_obj::LArray::from_vec (vec ! []), false, lean_obj::Nat::from_u64 (0) ,<crate::init::data::queue::Queue<NewRawFact> as crate::init::data::queue::QueueApi<NewRawFact>>:: mk (< crate::List<NewRawFact> as crate::ListApi<_>>:: nil () ,<crate::List<NewRawFact> as crate::ListApi<_>>:: nil ()), lean_obj::Value::into_obj (< crate::lean::data::persistent_array::PersistentArray<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayApi<lean_obj::Obj>>:: mk (< crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj> as crate::lean::data::persistent_array::PersistentArrayNodeApi<lean_obj::Obj>>:: node (< lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<lean_obj::Obj>>>:: new ()) ,<lean_obj::LArray<lean_obj::Obj>>:: new (), lean_obj::Nat::from_u64 (0), 5usize, lean_obj::Nat::from_u64 (0))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))) ,<EMatchState as crate::derive::Inhabited>:: default_value () ,<InjectiveState as crate::derive::Inhabited>:: default_value () ,<SplitState as SplitStateApi>:: mk (< crate::List<SplitInfo> as crate::ListApi<_>>:: nil () ,<crate::lean_std::data::hash_set::basic::HashSet<SplitInfo> as crate::lean_std::data::hash_set::basic::HashSetApi<SplitInfo>>:: mk (< crate::lean_std::data::hash_map::basic::HashMap<SplitInfo, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<SplitInfo, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<SplitInfo, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<SplitInfo, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<SplitInfo, lean_obj::Obj>>:: nil () ; 16]))))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))) ,<crate::List<CaseTrace> as crate::ListApi<_>>:: nil () ,<crate::List<SplitInfo> as crate::ListApi<_>>:: nil () ,<crate::lean_std::data::hash_map::basic::HashMap<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, crate::List<lean_obj::Nat>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, crate::List<lean_obj::Nat>>>:: mk (< crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>:: mk (< crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>:: mk (lean_obj::Nat::from_u64 (0), lean_obj::LArray::from_vec (vec ! [< crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>:: nil () ; 16])))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32])))) ,<CleanState as CleanStateApi>:: mk (lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))), lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32])))), lean_obj::LArray ::< lean_obj::Obj>:: from_vec (vec ! []), lean_obj::LArray::from_vec (vec ! []), 0u64, lean_obj::Nat::from_u64 (0) ,<RelevanceState as RelevanceStateApi>:: mk (lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))) ,<crate::List<SkippedFact> as crate::ListApi<_>>:: nil ())))]
pub struct GoalState {
    next_decl_idx: lean_obj::Nat,
    enode_map: lean_obj::Obj,
    exprs: lean_obj::Obj,
    parents: lean_obj::Obj,
    congr_table: lean_obj::Obj,
    app_map: lean_obj::Obj,
    indices_found: lean_obj::Obj,
    to_process: lean_obj::LArray<ToProcessElement>,
    internalizing: lean_obj::LArray<crate::lean::expr::Expr>,
    inconsistent: bool,
    next_idx: lean_obj::Nat,
    new_raw_facts: crate::init::data::queue::Queue<NewRawFact>,
    facts: lean_obj::Obj,
    ext_thms: lean_obj::Obj,
    ematch: EMatchState,
    inj: InjectiveState,
    split: SplitState,
    clean: CleanState,
    sstates: lean_obj::LArray<lean_obj::Obj>,
    goal_stack: lean_obj::LArray<crate::Prod<crate::lean::expr::MVarId, GoalState>>,
    intro_base: u64,
    num_intros: lean_obj::Nat,
    relevance: RelevanceState,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.HoistKey")]
#[lean(skip(Elim))]
pub enum HoistKey {
    Ptr {
        obj_: crate::lean::meta::sym::object_ptr::ObjectPtr,
    },
    Ctx {
        atoms: lean_obj::LArray<crate::lean::expr::Expr>,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.HoistedDecl")]
pub struct HoistedDecl {
    fvar_id: crate::lean::expr::FVarId,
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    #[lean("value?")]
    value_q: crate::Option<crate::lean::expr::Expr>,
    nondep: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.HoistedDecls")]
pub struct HoistedDecls {
    front: lean_obj::LArray<HoistedDecl>,
    decls: lean_obj::LArray<HoistedDecl>,
    keys: crate::lean_std::data::hash_map::basic::HashMap<HoistKey, crate::lean::expr::FVarId>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Injective.State")]
#[derive(LeanInhabited)]
#[lean(default = <InjectiveState as InjectiveStateApi>::mk(lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj>>::new()), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct InjectiveState {
    thms: lean_obj::Obj,
    fns: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.InjectiveInfo")]
#[derive(LeanInhabited)]
#[lean(default = <InjectiveInfo as InjectiveInfoApi>::mk(<crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>> as crate::OptionApi<_>>::none()))]
pub struct InjectiveInfo {
    us: crate::List<crate::lean::level::Level>,
    #[lean("α")]
    u3b1: crate::lean::expr::Expr,
    #[lean("β")]
    u3b2: crate::lean::expr::Expr,
    h: crate::lean::expr::Expr,
    #[lean("inv?")]
    inv_q: crate::Option<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Methods")]
pub struct Methods {
    propagate_up: lean_obj::Obj,
    propagate_down: lean_obj::Obj,
    eval_tactic: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.NewRawFact")]
#[derive(LeanInhabited)]
#[lean(default = <NewRawFact as NewRawFactApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), <SplitSource as crate::derive::Inhabited>::default_value(), <EMatchDiagSource as crate::derive::Inhabited>::default_value()))]
pub struct NewRawFact {
    proof: crate::lean::expr::Expr,
    prop: crate::lean::expr::Expr,
    generation: lean_obj::Nat,
    split_source: SplitSource,
    ematch_diag_source: EMatchDiagSource,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.ParentSet", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <ParentSet as ParentSetApi>::mk(<crate::List<crate::lean::expr::Expr> as crate::ListApi<_>>::nil()))]
pub struct ParentSet {
    parents: crate::List<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Grind.PendingSolverPropagations",
    ctor = "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.PendingSolverPropagations.mk",
    trivial
)]
pub struct PendingSolverPropagations {
    data: PendingSolverPropagationsData,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.PreInstance")]
pub struct PreInstance {
    proof: crate::lean::expr::Expr,
    assignment: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.ProofInfo")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <ProofInfo as ProofInfoApi>::mk(<crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), false, false))]
pub struct ProofInfo {
    fvars: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    has_sorry: bool,
    has_unassigned: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SavedState")]
pub struct SavedState {
    meta: crate::lean::meta::basic::SavedState,
    grind: GrindState,
}

#[lean_obj::lean_struct(
    "Lean.Meta.Grind.SolverExtension",
    ctor = "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.SolverExtension.mk"
)]
pub struct SolverExtension<T0> {
    id: lean_obj::Nat,
    mk_initial: lean_obj::Obj,
    enabled: lean_obj::Obj,
    internalize: lean_obj::Obj,
    new_eq: lean_obj::Obj,
    new_diseq: lean_obj::Obj,
    mbtc: lean_obj::Obj,
    action: lean_obj::Obj,
    check: lean_obj::Obj,
    check_inv: lean_obj::Obj,
    #[lean("isRelevantAtom?")]
    is_relevant_atom_q: crate::Option<lean_obj::Obj>,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.SolverTerms")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <SolverTerms as SolverTermsApi>::nil())]
pub enum SolverTerms {
    Nil,
    Next {
        solver_id: lean_obj::Nat,
        e: crate::lean::expr::Expr,
        rest: SolverTerms,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Split.State")]
#[derive(LeanInhabited)]
#[lean(default = <SplitState as SplitStateApi>::mk(<crate::List<SplitInfo> as crate::ListApi<_>>::nil(), <crate::lean_std::data::hash_set::basic::HashSet<SplitInfo> as crate::lean_std::data::hash_set::basic::HashSetApi<SplitInfo>>::mk(<crate::lean_std::data::hash_map::basic::HashMap<SplitInfo, lean_obj::Obj> as crate::lean_std::data::hash_map::basic::HashMapApi<SplitInfo, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<SplitInfo, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<SplitInfo, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<SplitInfo, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<SplitInfo, lean_obj::Obj>>::nil(); 16]))))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), <crate::List<CaseTrace> as crate::ListApi<_>>::nil(), <crate::List<SplitInfo> as crate::ListApi<_>>::nil(), <crate::lean_std::data::hash_map::basic::HashMap<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, crate::List<lean_obj::Nat>> as crate::lean_std::data::hash_map::basic::HashMapApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, crate::List<lean_obj::Nat>>>::mk(<crate::lean_std::data::d_hash_map::basic::DHashMap<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::basic::DHashMapApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>::mk(<crate::lean_std::data::d_hash_map::raw_def::Raw<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::raw_def::RawApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>::mk(lean_obj::Nat::from_u64(0), lean_obj::LArray::from_vec(vec![<crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocList<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj> as crate::lean_std::data::d_hash_map::internal::assoc_list::basic::AssocListApi<crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>, lean_obj::Obj>>::nil(); 16])))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct SplitState {
    candidates: crate::List<SplitInfo>,
    added: crate::lean_std::data::hash_set::basic::HashSet<SplitInfo>,
    resolved: lean_obj::Obj,
    trace: crate::List<CaseTrace>,
    lookaheads: crate::List<SplitInfo>,
    arg_pos_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::Prod<crate::lean::expr::Expr, crate::lean::expr::Expr>,
        crate::List<lean_obj::Nat>,
    >,
    args_at: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SplitArg")]
pub struct SplitArg {
    arg: crate::lean::expr::Expr,
    r#type: crate::lean::expr::Expr,
    app: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.SplitDiagInfo")]
pub struct SplitDiagInfo {
    lctx: crate::lean::local_context::LocalContext,
    c: crate::lean::expr::Expr,
    r#gen: lean_obj::Nat,
    num_cases: lean_obj::Nat,
    split_source: SplitSource,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.SplitInfo")]
#[derive(LeanInhabited)]
#[lean(default = <SplitInfo as SplitInfoApi>::default(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <SplitSource as crate::derive::Inhabited>::default_value()))]
pub enum SplitInfo {
    Default {
        e: crate::lean::expr::Expr,
        source: SplitSource,
    },
    Imp {
        e: crate::lean::expr::Expr,
        source: SplitSource,
    },
    Arg {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        i: lean_obj::Nat,
        eq: crate::lean::expr::Expr,
        source: SplitSource,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.SplitSource")]
#[derive(LeanInhabited)]
#[lean(default = <SplitSource as SplitSourceApi>::ematch(<crate::lean::meta::tactic::grind::theorems::Origin as crate::derive::Inhabited>::default_value()))]
pub enum SplitSource {
    Ematch {
        origin: crate::lean::meta::tactic::grind::theorems::Origin,
    },
    Ext {
        decl_name: crate::init::prelude::Name,
    },
    Mbtc {
        a: crate::lean::expr::Expr,
        b: crate::lean::expr::Expr,
        i: lean_obj::Nat,
    },
    Beta {
        e: crate::lean::expr::Expr,
    },
    ForallProp {
        e: crate::lean::expr::Expr,
    },
    ExistsProp {
        e: crate::lean::expr::Expr,
    },
    Input,
    Inj {
        origin: crate::lean::meta::tactic::grind::theorems::Origin,
    },
    Guard {
        origin: crate::lean::meta::tactic::grind::theorems::Origin,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.State")]
pub struct GrindState {
    congr_thms: lean_obj::Obj,
    simp: crate::lean::meta::tactic::simp::types::State,
    sym_simp: crate::lean::meta::sym::simp::simp_m::State,
    sym_d_simp: crate::lean::meta::sym::d_simp::d_simp_m::State,
    last_tag: crate::init::prelude::Name,
    counters: Counters,
    split_diags: lean_obj::Obj,
    ematch_diags: lean_obj::Obj,
    lawful_eq_cmp_map: lean_obj::Obj,
    refl_cmp_map: lean_obj::Obj,
    anchors: lean_obj::Obj,
    fvar_anchors: lean_obj::Obj,
    instance_map: crate::lean_std::data::hash_map::basic::HashMap<
        crate::init::prelude::Name,
        crate::lean::meta::tactic::grind::extension::EMatchTheorem,
    >,
    hoisted_decls:
        crate::lean_std::data::hash_map::basic::HashMap<crate::lean::expr::MVarId, HoistedDecls>,
    proof_infos: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::MVarId,
        crate::Prod<crate::lean::expr::Expr, ProofInfo>,
    >,
    num_branches: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.TheoremGuard")]
#[derive(LeanInhabited)]
#[lean(default = <TheoremGuard as TheoremGuardApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), false))]
pub struct TheoremGuard {
    e: crate::lean::expr::Expr,
    check: bool,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.ToProcessElement")]
#[lean(skip(Elim))]
pub enum ToProcessElement {
    Eq {
        lhs: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
        proof: crate::lean::expr::Expr,
        is_h_eq: bool,
    },
    Fact {
        prop: crate::lean::expr::Expr,
        proof: crate::lean::expr::Expr,
        generation: lean_obj::Nat,
    },
    PropagateUp {
        e: crate::lean::expr::Expr,
    },
    InternalizeRhsAddEq {
        lhs: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
        proof: crate::lean::expr::Expr,
        generation: lean_obj::Nat,
    },
    SolverEq {
        solver_id: lean_obj::Nat,
        lhs: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
    },
    SolverDiseq {
        solver_id: lean_obj::Nat,
        lhs: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
    },
}

#[lean_obj::lean_struct("Lean.Meta.Grind.UnitLike.State", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <UnitLikeState as UnitLikeStateApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct UnitLikeState {
    map: lean_obj::Obj,
}

#[lean_obj::lean_enum(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.PendingSolverPropagationsData"
)]
#[lean(skip(Elim))]
pub enum PendingSolverPropagationsData {
    Nil,
    Eq {
        solver_id: lean_obj::Nat,
        lhs: crate::lean::expr::Expr,
        rhs: crate::lean::expr::Expr,
        rest: PendingSolverPropagationsData,
    },
    Diseqs {
        solver_id: lean_obj::Nat,
        ps: ParentSet,
        rest: PendingSolverPropagationsData,
    },
    DiseqsOfType {
        solver_id: lean_obj::Nat,
        e: crate::lean::expr::Expr,
        ps: ParentSet,
        rest: PendingSolverPropagationsData,
    },
}

/// `Hash`/`Eq` of [`CanonArgKey`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::CanonArgKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<CanonArgKey as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <CanonArgKey as lean_obj::Value>::cast_ref(a),
            <CanonArgKey as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`CongrTheoremCacheKey`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::CongrTheoremCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Grind_instHashableCongrTheoremCacheKey___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Grind_instBEqCongrTheoremCacheKey___lam__0(a, b)
    }
}

/// `Hash`/`Eq` of [`EMatchDiagNode`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::EMatchDiagNode {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<EMatchDiagNode as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <EMatchDiagNode as lean_obj::Value>::cast_ref(a),
            <EMatchDiagNode as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`SplitInfo`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::SplitInfo {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_Grind_SplitInfo_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_Grind_SplitInfo_beq(a, b)
    }
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Relevance.SkippedFact")]
#[derive(LeanInhabited)]
#[lean(default =<SkippedFact as SkippedFactApi>:: mk (< crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()) ,<crate::lean::expr::Expr as crate::lean::expr::ExprApi>:: r#const (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: str (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous (), lean_obj::LString::new ("_inhabitedExprDummy")) ,<crate::List<crate::lean::level::Level> as crate::ListApi<_>>:: nil ()), lean_obj::Nat::from_u64 (0) ,<lean_obj::LArray<crate::lean::expr::Expr>>:: new () ,<lean_obj::LArray<crate::lean::expr::Expr>>:: new ()))]
pub struct SkippedFact {
    proof: crate::lean::expr::Expr,
    prop: crate::lean::expr::Expr,
    generation: lean_obj::Nat,
    atoms: lean_obj::LArray<crate::lean::expr::Expr>,
    keys: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.Relevance.State")]
#[derive(LeanInhabited)]
#[lean(default =<RelevanceState as RelevanceStateApi>:: mk (lean_obj::Value::into_obj (< crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>:: entries (lean_obj::LArray::from_vec (vec ! [< crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>:: null () ; 32]))) ,<crate::List<SkippedFact> as crate::ListApi<_>>:: nil ()))]
pub struct RelevanceState {
    keys: lean_obj::Obj,
    skipped: crate::List<SkippedFact>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ActionResult;
    pub struct ActivateNextGuardResult;
    pub struct AnchorRef;
    pub struct CanonArgKey;
    pub struct CaseTrace;
    pub struct CleanState;
    pub struct CongrTheoremCacheKey;
    pub struct Context;
    pub struct Counters;
    pub struct DelayedTheoremInstance;
    pub struct EMatchState;
    pub struct EMatchDiagInfo;
    pub struct EMatchDiagNode;
    pub struct EMatchDiagSource;
    pub struct ENode;
    pub struct Goal;
    pub struct GoalState;
    pub struct HoistKey;
    pub struct HoistedDecl;
    pub struct HoistedDecls;
    pub struct InjectiveState;
    pub struct InjectiveInfo;
    pub struct Methods;
    pub struct NewRawFact;
    pub struct ParentSet;
    pub struct PendingSolverPropagations;
    pub struct PreInstance;
    pub struct ProofInfo;
    pub struct SavedState;
    pub struct SolverExtension<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SolverTerms;
    pub struct SplitState;
    pub struct SplitArg;
    pub struct SplitDiagInfo;
    pub struct SplitInfo;
    pub struct SplitSource;
    pub struct GrindState;
    pub struct TheoremGuard;
    pub struct ToProcessElement;
    pub struct UnitLikeState;
    pub struct PendingSolverPropagationsData;
    pub struct SkippedFact;
    pub struct RelevanceState;
}
