//! Lean module `Lean.Meta.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Meta.AbstractMVarsResult")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <AbstractMVarsResult as AbstractMVarsResultApi>::mk(<lean_obj::LArray<crate::init::prelude::Name>>::new(), <lean_obj::LArray<crate::lean::expr::Expr>>::new(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct AbstractMVarsResult {
    param_names: lean_obj::LArray<crate::init::prelude::Name>,
    mvars: lean_obj::LArray<crate::lean::expr::Expr>,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.Meta.Cache")]
#[derive(LeanInhabited)]
#[lean(default = <Cache as CacheApi>::mk(<crate::lean::data::budgeted_cache::BudgetedCache<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::budgeted_cache::BudgetedCacheApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>>>::null(); 32])))), <crate::lean::data::persistent_hash_map::PersistentHashMap<InfoCacheKey, FunInfo> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<InfoCacheKey, FunInfo>>::mk(<crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo> as crate::lean::data::persistent_hash_map::NodeApi<InfoCacheKey, FunInfo>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<InfoCacheKey, FunInfo, crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo>> as crate::lean::data::persistent_hash_map::EntryApi<InfoCacheKey, FunInfo, crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo>>>::null(); 32]))), <SynthInstanceCache as SynthInstanceCacheApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>>::null(); 32])))), <crate::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<DefEqCacheKey, crate::Boxed<bool>>>::mk(<crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::NodeApi<DefEqCacheKey, crate::Boxed<bool>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>> as crate::lean::data::persistent_hash_map::EntryApi<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<DefEqCacheKey, crate::Boxed<bool>>>::mk(<crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::NodeApi<DefEqCacheKey, crate::Boxed<bool>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>> as crate::lean::data::persistent_hash_map::EntryApi<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>>>::null(); 32]))), <UnfoldCache as UnfoldCacheApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0))))]
pub struct Cache {
    infer_type: crate::lean::data::budgeted_cache::BudgetedCache<
        ExprConfigCacheKey,
        crate::lean::expr::Expr,
    >,
    fun_info: crate::lean::data::persistent_hash_map::PersistentHashMap<InfoCacheKey, FunInfo>,
    synth_instance: SynthInstanceCache,
    whnf: crate::lean::data::persistent_hash_map::PersistentHashMap<
        ExprConfigCacheKey,
        crate::lean::expr::Expr,
    >,
    def_eq_trans: crate::lean::data::persistent_hash_map::PersistentHashMap<
        DefEqCacheKey,
        crate::Boxed<bool>,
    >,
    def_eq_perm: crate::lean::data::persistent_hash_map::PersistentHashMap<
        DefEqCacheKey,
        crate::Boxed<bool>,
    >,
    unfold: UnfoldCache,
}

/// `Lean.Meta.CanUnfoldPredicateConfig`, represented by its field `toBool`.
pub type CanUnfoldPredicateConfig = bool;

#[lean_obj::lean_struct("Lean.Meta.Config")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(inst(Repr = "Lean.Meta.instReprConfig_2"), borrowed(Repr))]
#[lean(default = <Config as ConfigApi>::mk(false, false, false, false, false, true, true, false, true, crate::init::meta_types::TransparencyMode::Default, crate::init::meta_types::EtaStructMode::All, true, true, true, crate::lean::meta::basic::ProjReductionKind::YesWithDelta, true, true, true, true, false, true))]
#[lean(reprfield = "foApprox", get = fo_approx)]
#[lean(reprfield = "ctxApprox", get = ctx_approx)]
#[lean(reprfield = "quasiPatternApprox", get = quasi_pattern_approx)]
#[lean(reprfield = "constApprox", get = const_approx)]
#[lean(reprfield = "isDefEqStuckEx", get = is_def_eq_stuck_ex)]
#[lean(reprfield = "unificationHints", get = unification_hints)]
#[lean(reprfield = "proofIrrelevance", get = proof_irrelevance)]
#[lean(reprfield = "assignSyntheticOpaque", get = assign_synthetic_opaque)]
#[lean(reprfield = "offsetCnstrs", get = offset_cnstrs)]
#[lean(reprfield = "transparency", get = transparency)]
#[lean(reprfield = "etaStruct", get = eta_struct)]
#[lean(reprfield = "univApprox", get = univ_approx)]
#[lean(reprfield = "iota", get = iota)]
#[lean(reprfield = "beta", get = beta)]
#[lean(reprfield = "proj", get = proj)]
#[lean(reprfield = "zeta", get = zeta)]
#[lean(reprfield = "zetaDelta", get = zeta_delta)]
#[lean(reprfield = "zetaUnused", get = zeta_unused)]
#[lean(reprfield = "zetaHave", get = zeta_have)]
#[lean(reprfield = "canUnfoldPredicateConfig", get = can_unfold_predicate_config, via = crate::lean::meta::basic::CanUnfoldPredicateConfigRepr)]
#[lean(reprfield = "stringLitToCtor", get = string_lit_to_ctor)]
pub struct Config {
    fo_approx: bool,
    ctx_approx: bool,
    quasi_pattern_approx: bool,
    const_approx: bool,
    is_def_eq_stuck_ex: bool,
    unification_hints: bool,
    proof_irrelevance: bool,
    assign_synthetic_opaque: bool,
    offset_cnstrs: bool,
    #[lean(scalar = u8)]
    transparency: crate::init::meta_types::TransparencyMode,
    #[lean(scalar = u8)]
    eta_struct: crate::init::meta_types::EtaStructMode,
    univ_approx: bool,
    iota: bool,
    beta: bool,
    #[lean(scalar = u8)]
    proj: ProjReductionKind,
    zeta: bool,
    zeta_delta: bool,
    zeta_unused: bool,
    zeta_have: bool,
    can_unfold_predicate_config: bool,
    string_lit_to_ctor: bool,
}

#[lean_obj::lean_struct(
    "Lean.Meta.ConfigWithKey",
    ctor = "_private.Lean.Meta.Basic.0.Lean.Meta.ConfigWithKey.mk"
)]
pub struct ConfigWithKey {
    config: Config,
    key: u64,
}

#[lean_obj::lean_struct("Lean.Meta.Context")]
#[derive(LeanInhabited)]
#[lean(default = <Context as ContextApi>::mk(<ConfigWithKey as ConfigWithKeyApi>::mk(<Config as ConfigApi>::mk(false, false, false, false, false, true, true, false, true, crate::init::meta_types::TransparencyMode::Default, crate::init::meta_types::EtaStructMode::All, true, true, true, crate::lean::meta::basic::ProjReductionKind::YesWithDelta, true, true, true, true, false, true), 24247041u64), false, <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), <crate::lean::local_context::LocalContext as crate::lean::local_context::LocalContextApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::FVarId, crate::lean::local_context::LocalDecl>>>::null(); 32]))), <crate::lean::data::persistent_array::PersistentArray<crate::Option<crate::lean::local_context::LocalDecl>> as crate::lean::data::persistent_array::PersistentArrayApi<crate::Option<crate::lean::local_context::LocalDecl>>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<crate::Option<crate::lean::local_context::LocalDecl>> as crate::lean::data::persistent_array::PersistentArrayNodeApi<crate::Option<crate::lean::local_context::LocalDecl>>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<crate::Option<crate::lean::local_context::LocalDecl>>>>::new()), <lean_obj::LArray<crate::Option<crate::lean::local_context::LocalDecl>>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())), lean_obj::LArray::from_vec(vec![]), <crate::Option<DefEqContext> as crate::OptionApi<_>>::none(), lean_obj::Nat::from_u64(0), <crate::Option<lean_obj::Obj> as crate::OptionApi<_>>::none(), false, false, true))]
pub struct Context {
    keyed_config: ConfigWithKey,
    track_zeta_delta: bool,
    zeta_delta_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    lctx: crate::lean::local_context::LocalContext,
    local_instances: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    #[lean("defEqCtx?")]
    def_eq_ctx_q: crate::Option<DefEqContext>,
    synth_pending_depth: lean_obj::Nat,
    #[lean("customCanUnfoldPredicate?")]
    custom_can_unfold_predicate_q: crate::Option<lean_obj::Obj>,
    univ_approx: bool,
    in_type_class_resolution: bool,
    cache_infer_type: bool,
}

#[lean_obj::lean_struct(
    "Lean.Meta.DefEqCacheKey",
    ctor = "_private.Lean.Meta.Basic.0.Lean.Meta.DefEqCacheKey.mk"
)]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <DefEqCacheKey as DefEqCacheKeyApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), 0u64))]
pub struct DefEqCacheKey {
    lhs: crate::lean::expr::Expr,
    rhs: crate::lean::expr::Expr,
    config_key: u64,
}

#[lean_obj::lean_struct("Lean.Meta.DefEqContext")]
pub struct DefEqContext {
    lhs: crate::lean::expr::Expr,
    rhs: crate::lean::expr::Expr,
    lctx: crate::lean::local_context::LocalContext,
    local_instances: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
}

#[lean_obj::lean_struct("Lean.Meta.Diagnostics")]
#[derive(LeanInhabited)]
#[lean(default = <Diagnostics as DiagnosticsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32])))))]
pub struct Diagnostics {
    unfold_counter: lean_obj::Obj,
    unfold_axiom_counter: lean_obj::Obj,
    heuristic_counter: lean_obj::Obj,
    instance_counter: lean_obj::Obj,
    synth_pending_failures: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.Meta.ExprConfigCacheKey",
    ctor = "_private.Lean.Meta.Basic.0.Lean.Meta.ExprConfigCacheKey.mk"
)]
#[derive(LeanInhabited)]
#[lean(default = <ExprConfigCacheKey as ExprConfigCacheKeyApi>::mk(<crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), 0u64))]
pub struct ExprConfigCacheKey {
    expr: crate::lean::expr::Expr,
    config_key: u64,
}

#[lean_obj::lean_struct("Lean.Meta.ExprParamInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ExprParamInfo as ExprParamInfoApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), crate::lean::expr::BinderInfo::Default))]
pub struct ExprParamInfo {
    name: crate::init::prelude::Name,
    r#type: crate::lean::expr::Expr,
    #[lean(scalar = u8)]
    binder_info: crate::lean::expr::BinderInfo,
}

#[lean_obj::lean_struct("Lean.Meta.FunInfo")]
pub struct FunInfo {
    param_info: lean_obj::LArray<ParamInfo>,
    result_deps: lean_obj::LArray<lean_obj::Nat>,
}

#[lean_obj::lean_struct(
    "Lean.Meta.InfoCacheKey",
    ctor = "_private.Lean.Meta.Basic.0.Lean.Meta.InfoCacheKey.mk"
)]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = <InfoCacheKey as InfoCacheKeyApi>::mk(0u64, <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none()))]
pub struct InfoCacheKey {
    config_key: u64,
    expr: crate::lean::expr::Expr,
    #[lean("nargs?")]
    nargs_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Meta.ParamInfo")]
#[derive(LeanInhabited)]
#[lean(default = <ParamInfo as ParamInfoApi>::mk(crate::lean::expr::BinderInfo::Default, false, lean_obj::LArray::from_vec(vec![]), false, false, false, false, false))]
pub struct ParamInfo {
    #[lean(scalar = u8)]
    binder_info: crate::lean::expr::BinderInfo,
    has_fwd_deps: bool,
    back_deps: lean_obj::LArray<lean_obj::Nat>,
    is_prop: bool,
    is_dec_inst: bool,
    is_instance: bool,
    higher_order_out_param: bool,
    depends_on_higher_order_out_param: bool,
}

#[lean_obj::lean_struct("Lean.Meta.PostponedEntry")]
#[derive(LeanInhabited)]
#[lean(default = <PostponedEntry as PostponedEntryApi>::mk(<crate::init::prelude::Syntax as crate::init::prelude::SyntaxApi>::missing(), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::lean::level::Level as crate::derive::Inhabited>::default_value(), <crate::Option<DefEqContext> as crate::OptionApi<_>>::none()))]
pub struct PostponedEntry {
    r#ref: crate::init::prelude::Syntax,
    lhs: crate::lean::level::Level,
    rhs: crate::lean::level::Level,
    #[lean("ctx?")]
    ctx_q: crate::Option<DefEqContext>,
}

#[lean_obj::lean_enum("Lean.Meta.ProjReductionKind")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::meta::basic::ProjReductionKind::No)]
pub enum ProjReductionKind {
    No,
    Yes,
    YesWithDelta,
    YesWithDeltaI,
}

#[lean_obj::lean_struct("Lean.Meta.SavedState")]
pub struct SavedState {
    core: crate::lean::core_m::SavedState,
    meta: State,
}

#[lean_obj::lean_struct("Lean.Meta.State")]
#[derive(LeanInhabited)]
#[lean(default = <State as StateApi>::mk(<crate::lean::metavar_context::MetavarContext as crate::lean::metavar_context::MetavarContextApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::metavar_context::LevelMetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::MetavarDecl>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId> as crate::lean::data::persistent_hash_map::NodeApi<crate::init::prelude::Name, crate::lean::expr::MVarId>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>> as crate::lean::data::persistent_hash_map::EntryApi<crate::init::prelude::Name, crate::lean::expr::MVarId, crate::lean::data::persistent_hash_map::Node<crate::init::prelude::Name, crate::lean::expr::MVarId>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::level::LevelMVarId, crate::lean::level::Level>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::level::LevelMVarId, crate::lean::level::Level, crate::lean::data::persistent_hash_map::Node<crate::lean::level::LevelMVarId, crate::lean::level::Level>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::expr::Expr>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, crate::lean::metavar_context::DelayedMetavarAssignment>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<crate::lean::expr::MVarId, lean_obj::Obj>>::mk(<crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<crate::lean::expr::MVarId, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<crate::lean::expr::MVarId, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<crate::lean::expr::MVarId, lean_obj::Obj>>>::null(); 32])))), <Cache as CacheApi>::mk(<crate::lean::data::budgeted_cache::BudgetedCache<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::budgeted_cache::BudgetedCacheApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>>>::null(); 32])))), <crate::lean::data::persistent_hash_map::PersistentHashMap<InfoCacheKey, FunInfo> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<InfoCacheKey, FunInfo>>::mk(<crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo> as crate::lean::data::persistent_hash_map::NodeApi<InfoCacheKey, FunInfo>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<InfoCacheKey, FunInfo, crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo>> as crate::lean::data::persistent_hash_map::EntryApi<InfoCacheKey, FunInfo, crate::lean::data::persistent_hash_map::Node<InfoCacheKey, FunInfo>>>::null(); 32]))), <SynthInstanceCache as SynthInstanceCacheApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>>::null(); 32])))), <crate::lean::data::persistent_hash_map::PersistentHashMap<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::mk(<crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr> as crate::lean::data::persistent_hash_map::NodeApi<ExprConfigCacheKey, crate::lean::expr::Expr>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>> as crate::lean::data::persistent_hash_map::EntryApi<ExprConfigCacheKey, crate::lean::expr::Expr, crate::lean::data::persistent_hash_map::Node<ExprConfigCacheKey, crate::lean::expr::Expr>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<DefEqCacheKey, crate::Boxed<bool>>>::mk(<crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::NodeApi<DefEqCacheKey, crate::Boxed<bool>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>> as crate::lean::data::persistent_hash_map::EntryApi<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<DefEqCacheKey, crate::Boxed<bool>>>::mk(<crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>> as crate::lean::data::persistent_hash_map::NodeApi<DefEqCacheKey, crate::Boxed<bool>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>> as crate::lean::data::persistent_hash_map::EntryApi<DefEqCacheKey, crate::Boxed<bool>, crate::lean::data::persistent_hash_map::Node<DefEqCacheKey, crate::Boxed<bool>>>>::null(); 32]))), <UnfoldCache as UnfoldCacheApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0))), <crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId> as crate::lean_std::data::tree_set::basic::TreeSetApi<crate::lean::expr::FVarId>>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::expr::FVarId, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::expr::FVarId, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::expr::FVarId, lean_obj::Obj>>::leaf()))), <crate::lean::data::persistent_array::PersistentArray<PostponedEntry> as crate::lean::data::persistent_array::PersistentArrayApi<PostponedEntry>>::mk(<crate::lean::data::persistent_array::PersistentArrayNode<PostponedEntry> as crate::lean::data::persistent_array::PersistentArrayNodeApi<PostponedEntry>>::node(<lean_obj::LArray<crate::lean::data::persistent_array::PersistentArrayNode<PostponedEntry>>>::new()), <lean_obj::LArray<PostponedEntry>>::new(), lean_obj::Nat::from_u64(0), 5usize, lean_obj::Nat::from_u64(0)), <Diagnostics as DiagnosticsApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))))))]
pub struct State {
    mctx: crate::lean::metavar_context::MetavarContext,
    cache: Cache,
    zeta_delta_f_var_ids:
        crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    postponed: crate::lean::data::persistent_array::PersistentArray<PostponedEntry>,
    diag: Diagnostics,
}

#[lean_obj::lean_struct("Lean.Meta.SynthInstanceCache")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <SynthInstanceCache as SynthInstanceCacheApi>::mk(<crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceCacheEntry>>>>::null(); 32]))), <crate::lean::data::persistent_hash_map::PersistentHashMap<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::PersistentHashMapApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::mk(<crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>> as crate::lean::data::persistent_hash_map::NodeApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>> as crate::lean::data::persistent_hash_map::EntryApi<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>, crate::lean::data::persistent_hash_map::Node<SynthInstanceCacheKey, crate::List<SynthInstanceSharedEntry>>>>::null(); 32])))))]
pub struct SynthInstanceCache {
    raw: crate::lean::data::persistent_hash_map::PersistentHashMap<
        SynthInstanceCacheKey,
        crate::List<SynthInstanceCacheEntry>,
    >,
    shared: crate::lean::data::persistent_hash_map::PersistentHashMap<
        SynthInstanceCacheKey,
        crate::List<SynthInstanceSharedEntry>,
    >,
}

#[lean_obj::lean_struct("Lean.Meta.SynthInstanceCacheEntry")]
pub struct SynthInstanceCacheEntry {
    deps: crate::lean::core_m::RecordedDeps,
    #[lean("result?")]
    result_q: crate::Option<AbstractMVarsResult>,
}

#[lean_obj::lean_struct("Lean.Meta.SynthInstanceCacheKey")]
pub struct SynthInstanceCacheKey {
    local_insts: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    r#type: crate::lean::expr::Expr,
    synth_pending_depth: lean_obj::Nat,
    max_result_size: lean_obj::Nat,
    option_flags: u16,
    tracing: bool,
    is_exporting: bool,
    norm_f_var_types: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.SynthInstanceRelevantLocalInsts")]
#[derive(LeanBEq)]
#[lean(skip(BEq))]
pub struct SynthInstanceRelevantLocalInsts {
    classes: lean_obj::LArray<crate::init::prelude::Name>,
    canon_local_insts: lean_obj::LArray<crate::lean::metavar_context::LocalInstance>,
    fvar_types: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.SynthInstanceSharedEntry")]
pub struct SynthInstanceSharedEntry {
    to_synth_instance_cache_entry: SynthInstanceCacheEntry,
    relevant: SynthInstanceRelevantLocalInsts,
}

#[lean_obj::lean_struct("Lean.Meta.UnfoldCache")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <UnfoldCache as UnfoldCacheApi>::mk(lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Value::into_obj(<crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj> as crate::lean::data::persistent_hash_map::NodeApi<lean_obj::Obj, lean_obj::Obj>>::entries(lean_obj::LArray::from_vec(vec![<crate::lean::data::persistent_hash_map::Entry<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>> as crate::lean::data::persistent_hash_map::EntryApi<lean_obj::Obj, lean_obj::Obj, crate::lean::data::persistent_hash_map::Node<lean_obj::Obj, lean_obj::Obj>>>::null(); 32]))), lean_obj::Nat::from_u64(0)))]
pub struct UnfoldCache {
    new: lean_obj::Obj,
    old: lean_obj::Obj,
    new_size: lean_obj::Nat,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Basic.0.Lean.Meta.RealizeConstantResult")]
pub struct RealizeConstantResult {
    #[lean("snap?")]
    snap_q: crate::Option<crate::lean::language::basic::SnapshotTree>,
    #[lean("error?")]
    error_q: crate::Option<crate::lean::exception::Exception>,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Basic.0.Lean.Meta.RealizeValueResult")]
pub struct RealizeValueResult {
    #[lean("res?")]
    res_q: crate::init::prelude::Except<crate::lean::exception::Exception, lean_obj::Obj>,
    #[lean("snap?")]
    snap_q: crate::Option<crate::lean::language::basic::SnapshotTree>,
}

/// `Hash`/`Eq` of [`SynthInstanceCacheKey`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::SynthInstanceCacheKey {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Meta_instHashableSynthInstanceCacheKey_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Meta_instBEqSynthInstanceCacheKey_beq(a, b)
    }
}

/// `Lean.Meta.CanUnfoldPredicateConfig`'s derived `Repr` (Lean/Meta/Basic.lean: `{ toBool := b }`),
/// its own rather than its `Bool` field's: other types' fields reach it through this wrapper
/// (lean-derive's `via`).
pub struct CanUnfoldPredicateConfigRepr(pub bool);

impl crate::derive::Repr for CanUnfoldPredicateConfigRepr {
    fn repr_prec<R: crate::derive::ReprRt>(
        &self,
        _: u64,
    ) -> crate::init::data::format::basic::Format {
        crate::derive::repr_field1::<R, _>("toBool", &self.0)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AbstractMVarsResult;
    pub struct Cache;
    pub struct Config;
    pub struct ConfigWithKey;
    pub struct Context;
    pub struct DefEqCacheKey;
    pub struct DefEqContext;
    pub struct Diagnostics;
    pub struct ExprConfigCacheKey;
    pub struct ExprParamInfo;
    pub struct FunInfo;
    pub struct InfoCacheKey;
    pub struct ParamInfo;
    pub struct PostponedEntry;
    pub struct SavedState;
    pub struct State;
    pub struct SynthInstanceCache;
    pub struct SynthInstanceCacheEntry;
    pub struct SynthInstanceCacheKey;
    pub struct SynthInstanceRelevantLocalInsts;
    pub struct SynthInstanceSharedEntry;
    pub struct UnfoldCache;
    pub struct RealizeConstantResult;
    pub struct RealizeValueResult;
}
