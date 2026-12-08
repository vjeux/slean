//! The calls `Lean.Meta.Basic`'s runtime and the type class port make into compiled Lean, typed
//! over lean-types and lean-obj's handles. They forward to IR's generated `import!` glue
//! (`lean-calls`, SAFETY.md tier 2) as it lands; until then a call without glue stops with
//! `todo!`. Each is named after the Lean declaration it calls.

use lean_types::monad::{MetaM, TermM};
use slean_core::rt::views::*;

pub type MetaResult<T> = Result<T, Exception>;

/// `Lean.Meta.whnf e` (`@[extern "lean_whnf"]`).
pub fn whnf(_m: &mut MetaM<'_>, _e: Expr) -> MetaResult<Expr> {
    todo!("import!: Lean.Meta.whnf")
}

/// `Lean.Meta.whnfR e`.
pub fn whnf_r(_m: &mut MetaM<'_>, _e: Expr) -> MetaResult<Expr> {
    todo!("import!: Lean.Meta.whnfR")
}

/// `Lean.Meta.whnfD e`.
pub fn whnf_d(_m: &mut MetaM<'_>, _e: Expr) -> MetaResult<Expr> {
    todo!("import!: Lean.Meta.whnfD")
}

/// `Lean.Meta.inferType e` (`@[extern "lean_infer_type"]`).
pub fn infer_type(_m: &mut MetaM<'_>, _e: Expr) -> MetaResult<Expr> {
    todo!("import!: Lean.Meta.inferType")
}

/// `Lean.Meta.isExprDefEq a b`.
pub fn is_expr_def_eq(_m: &mut MetaM<'_>, _a: Expr, _b: Expr) -> MetaResult<bool> {
    todo!("import!: Lean.Meta.isExprDefEq")
}

/// `Lean.Meta.mkFreshLevelMVar`.
pub fn mk_fresh_level_mvar(_m: &mut MetaM<'_>) -> MetaResult<Level> {
    todo!("import!: Lean.Meta.mkFreshLevelMVar")
}

/// `Lean.Meta.saveState`.
pub fn save_state(_m: &mut MetaM<'_>) -> MetaResult<MetaSavedState> {
    todo!("import!: Lean.Meta.saveState")
}

/// `Lean.Meta.SavedState.restore s`.
pub fn saved_state_restore(_m: &mut MetaM<'_>, _s: MetaSavedState) -> MetaResult<()> {
    todo!("import!: Lean.Meta.SavedState.restore")
}

/// `Lean.FVarId.getDecl id`.
pub fn fvar_id_get_decl(_m: &mut MetaM<'_>, _id: FVarId) -> MetaResult<LocalDecl> {
    todo!("import!: Lean.FVarId.getDecl")
}

/// `Lean.MVarId.getDecl id`.
pub fn mvar_id_get_decl(_m: &mut MetaM<'_>, _id: MVarId) -> MetaResult<MetavarDecl> {
    todo!("import!: Lean.MVarId.getDecl")
}

/// `isClassQuickConst? n` (private in Lean/Meta/Basic.lean): `LOption Name`.
pub fn is_class_quick_const_q(_m: &mut MetaM<'_>, _n: Name) -> MetaResult<Obj> {
    todo!("import!: Lean.Meta.isClassQuickConst?")
}

/// `Lean.instantiateMVarsCore mctx e`: the instantiated expression and the updated context.
pub fn instantiate_mvars_core(_mctx: MetavarContext, _e: Expr) -> Prod<Expr, MetavarContext> {
    todo!("import!: Lean.instantiateMVarsCore")
}

/// `Lean.MetavarContext.getExprAssignmentCore? mctx id`.
pub fn metavar_context_get_expr_assignment_core_q(
    _mctx: &MetavarContext,
    _id: &MVarId,
) -> lean_types::Option<Expr> {
    todo!("import!: Lean.MetavarContext.getExprAssignmentCore?")
}

/// `Lean.MetavarContext.incDepth mctx allowLevelAssignments`.
pub fn metavar_context_inc_depth(_mctx: MetavarContext, _allow: bool) -> MetavarContext {
    todo!("import!: Lean.MetavarContext.incDepth")
}

/// `Lean.LocalDecl.isImplementationDetail d`.
pub fn local_decl_is_implementation_detail(_d: &LocalDecl) -> bool {
    todo!("import!: Lean.LocalDecl.isImplementationDetail")
}

/// `Lean.LocalContext.mkLocalDecl lctx fvarId userName type bi kind`.
pub fn local_context_mk_local_decl(
    _lctx: LocalContext,
    _id: FVarId,
    _user_name: Name,
    _ty: Expr,
    _bi: BinderInfo,
    _kind: u8,
) -> LocalContext {
    todo!("import!: Lean.LocalContext.mkLocalDecl")
}

/// `Lean.LocalContext.mkLetDecl lctx fvarId userName type value nondep kind`.
pub fn local_context_mk_let_decl(
    _lctx: LocalContext,
    _id: FVarId,
    _user_name: Name,
    _ty: Expr,
    _val: Expr,
    _nondep: bool,
    _kind: u8,
) -> LocalContext {
    todo!("import!: Lean.LocalContext.mkLetDecl")
}

/// `Lean.LocalContext.addDecl lctx decl`.
pub fn local_context_add_decl(_lctx: LocalContext, _d: LocalDecl) -> LocalContext {
    todo!("import!: Lean.LocalContext.addDecl")
}

/// `Lean.isClass env n`.
pub fn is_class(_env: &Environment, _n: &Name) -> bool {
    todo!("import!: Lean.isClass")
}

/// `Lean.Meta.ConfigWithKey.setTransparency mode cfg` (`mode` a `TransparencyMode`).
pub fn config_with_key_set_transparency(_mode: u8, _cfg: ConfigWithKey) -> ConfigWithKey {
    todo!("import!: Lean.Meta.ConfigWithKey.setTransparency")
}

/// `Lean.Meta.Context.config ctx`.
pub fn context_config(_ctx: &MetaContext) -> MetaConfig {
    todo!("import!: Lean.Meta.Context.config")
}

/// `Lean.Expr.instantiateRevRange e beginIdx endIdx subst`.
pub fn expr_instantiate_rev_range(
    _e: &Expr,
    _begin: usize,
    _end: usize,
    _subst: &LArray<Expr>,
) -> Expr {
    todo!("import!: Lean.Expr.instantiateRevRange")
}

/// `Lean.Expr.cleanupAnnotations e`.
pub fn expr_cleanup_annotations(_e: Expr) -> Expr {
    todo!("import!: Lean.Expr.cleanupAnnotations")
}

/// `Lean.Elab.Term.saveState`.
pub fn term_save_state(_m: &mut TermM<'_>) -> MetaResult<TermSavedState> {
    todo!("import!: Lean.Elab.Term.saveState")
}

/// `Lean.Elab.Term.SavedState.restore s restoreInfo`.
pub fn term_saved_state_restore(
    _m: &mut TermM<'_>,
    _s: TermSavedState,
    _restore_info: bool,
) -> MetaResult<()> {
    todo!("import!: Lean.Elab.Term.SavedState.restore")
}

pub use lean_types::lean::elab::term::term_elab_m::TermSavedState;
pub use lean_types::lean::meta::basic::{
    Config as MetaConfig, ConfigWithKey, Context as MetaContext, SavedState as MetaSavedState,
};

/// A placeholder metavariable context (the shared `default`), put in the state while its own
/// context is taken out for an in-place update.
pub use slean_core::rt::imports::metavar_context_default as metavar_context_placeholder;
