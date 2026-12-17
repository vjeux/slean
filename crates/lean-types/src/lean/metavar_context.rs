//! Lean module `Lean.MetavarContext`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.DelayedMetavarAssignment")]
pub struct DelayedMetavarAssignment {
    fvars: lean_obj::LArray<crate::lean::expr::Expr>,
    mvar_id_pending: crate::lean::expr::MVarId,
}

#[lean_obj::lean_struct("Lean.DependsOn.State")]
pub struct DependsOnState {
    visited: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    mctx: MetavarContext,
}

#[lean_obj::lean_struct("Lean.LevelMetavarDecl")]
#[derive(LeanInhabited)]
#[lean(default = <LevelMetavarDecl as LevelMetavarDeclApi>::mk(lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct LevelMetavarDecl {
    depth: lean_obj::Nat,
    index: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.LocalInstance")]
#[derive(LeanInhabited)]
#[lean(default = <LocalInstance as LocalInstanceApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil())))]
pub struct LocalInstance {
    class_name: crate::init::prelude::Name,
    fvar: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.MetavarContext")]
pub struct MetavarContext {
    depth: lean_obj::Nat,
    level_assign_depth: lean_obj::Nat,
    lmvar_counter: lean_obj::Nat,
    mvar_counter: lean_obj::Nat,
    l_decls: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::level::LevelMVarId,
        LevelMetavarDecl,
    >,
    decls: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        MetavarDecl,
    >,
    user_names: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::init::prelude::Name,
        crate::lean::expr::MVarId,
    >,
    l_assignment: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::level::LevelMVarId,
        crate::lean::level::Level,
    >,
    e_assignment: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        crate::lean::expr::Expr,
    >,
    d_assignment: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        DelayedMetavarAssignment,
    >,
    instance_typed_m_vars: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::lean::expr::MVarId,
        lean_obj::Obj,
    >,
    synth_norm_memo: SynthNormMemoSlot,
}

#[lean_obj::lean_struct("Lean.MetavarContext.MkBinding.Context")]
pub struct MkBindingContext {
    quot_context: crate::init::prelude::Name,
    preserve_order: bool,
    #[lean(scalar = u8)]
    binder_info_for_m_vars: crate::lean::expr::BinderInfo,
    mvar_ids_to_abstract:
        crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::MVarId>,
}

#[lean_obj::lean_struct(
    "Lean.MetavarContext.MkBinding.Exception",
    ctor = "Lean.MetavarContext.MkBinding.Exception.revertFailure"
)]
pub struct Exception {
    mctx: MetavarContext,
    lctx: crate::lean::local_context::LocalContext,
    to_revert: lean_obj::LArray<crate::lean::expr::Expr>,
    var_name: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.MetavarContext.MkBinding.State")]
pub struct MkBindingState {
    mctx: MetavarContext,
    next_macro_scope: lean_obj::Nat,
    ngen: crate::init::meta_types::NameGenerator,
    cache: crate::lean_std::data::hash_map::basic::HashMap<
        crate::lean::expr::ExprStructEq,
        crate::lean::expr::Expr,
    >,
}

#[lean_obj::lean_struct("Lean.MetavarContext.MkBindingM.Context")]
pub struct MkBindingMContext {
    quot_context: crate::init::prelude::Name,
    lctx: crate::lean::local_context::LocalContext,
}

#[lean_obj::lean_struct("Lean.MetavarContext.UnivMVarParamResult")]
pub struct UnivMVarParamResult {
    mctx: MetavarContext,
    new_param_names: lean_obj::LArray<crate::init::prelude::Name>,
    next_param_idx: lean_obj::Nat,
    expr: crate::lean::expr::Expr,
}

#[lean_obj::lean_struct("Lean.MetavarDecl")]
#[derive(LeanInhabited)]
#[lean(default = <MetavarDecl as MetavarDeclApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), <crate::lean::local_context::LocalContext as crate::derive::Inhabited>::default_value(), <crate::lean::expr::Expr as crate::lean::expr::ExprApi>::r#const(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_inhabitedExprDummy")), <crate::List<crate::lean::level::Level> as crate::ListApi<_>>::nil()), lean_obj::Nat::from_u64(0), <lean_obj::LArray<LocalInstance>>::new(), <MetavarKind as crate::derive::Inhabited>::default_value(), lean_obj::Nat::from_u64(0), lean_obj::Nat::from_u64(0)))]
pub struct MetavarDecl {
    user_name: crate::init::prelude::Name,
    lctx: crate::lean::local_context::LocalContext,
    r#type: crate::lean::expr::Expr,
    depth: lean_obj::Nat,
    local_instances: lean_obj::LArray<LocalInstance>,
    #[lean(scalar = u8)]
    kind: MetavarKind,
    num_scope_args: lean_obj::Nat,
    index: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.MetavarKind")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::metavar_context::MetavarKind::Natural)]
pub enum MetavarKind {
    Natural,
    Synthetic,
    SyntheticOpaque,
}

#[lean_obj::lean_struct("Lean.MonadMCtx")]
pub struct MonadMCtx<T0> {
    get_m_ctx: T0,
    modify_m_ctx: lean_obj::Obj,
}

#[lean_obj::lean_struct(
    "Lean.SynthNormMemoSlot",
    ctor = "_private.Lean.MetavarContext.0.Lean.SynthNormMemoSlot.mk",
    trivial
)]
#[derive(LeanInhabited)]
#[lean(default = <SynthNormMemoSlot as SynthNormMemoSlotApi>::mk(<crate::Option<crate::init::core::NonScalar> as crate::OptionApi<_>>::none()))]
pub struct SynthNormMemoSlot {
    #[lean("raw?")]
    raw_q: crate::Option<crate::init::core::NonScalar>,
}

/// `Hash`/`Eq` of [`LocalInstance`] from Lean's instances (spec 026 FR8).
impl lean_obj::HashEq for kinds::LocalInstance {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_instHashableLocalInstance___lam__0(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_instBEqLocalInstance___lam__0(a, b)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DelayedMetavarAssignment;
    pub struct DependsOnState;
    pub struct LevelMetavarDecl;
    pub struct LocalInstance;
    pub struct MetavarContext;
    pub struct MkBindingContext;
    pub struct Exception;
    pub struct MkBindingState;
    pub struct MkBindingMContext;
    pub struct UnivMVarParamResult;
    pub struct MetavarDecl;
    pub struct MonadMCtx<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SynthNormMemoSlot;
}
