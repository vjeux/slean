//! `MetaM` (`src/Lean/Meta/Basic.lean`): the runtime operations of lean-types' `MetaM` handle, a
//! `ReaderT Meta.Context (StateRefT Meta.State CoreM)` layer (spec 023), and Lean.Meta.Basic's
//! local-context combinators: telescopes, local instances and `isClass?`. Handles are passed
//! `&mut`; a context change runs its body on a reborrowed handle; state changes go through a
//! guard. No `unsafe`: calls into compiled Lean go through [`crate::meta::imports`].

use crate::core::rt::core_m::{CoreM, CoreOps};
use crate::core::rt::views::*;
use crate::meta::imports::{self as lean, MetaConfig, MetaContext, MetaResult, MetaSavedState};
use lean_obj::except::try_catch;
use lean_obj::monad::MonadHandle;
use lean_types::lean::data::l_option::LOptionView as LeanLOptionView;
use slean_base::number::Cut;

pub use lean_types::init::meta_types::TransparencyMode;
pub use lean_types::lean::meta::basic::State as MetaState;
pub use lean_types::monad::MetaM;

/// `LOption α`: `none`, `undef`, or `some a`.
pub enum LOption<T> {
    None,
    Undef,
    Some(T),
}

/// What the runtime reads from a `LocalDecl`.
pub trait LocalDeclExt {
    fn type_(&self) -> &Expr;
    /// `decl.binderInfo` (`default` for a let).
    fn binder_info(&self) -> BinderInfo;
    fn fvar_id(&self) -> &FVarId;
    fn is_implementation_detail(&self) -> bool;
}

impl LocalDeclExt for LocalDecl {
    fn type_(&self) -> &Expr {
        match self.view() {
            LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type,
            _ => unreachable!("LocalDecl: cdecl or ldecl"),
        }
    }
    fn binder_info(&self) -> BinderInfo {
        match self.view() {
            LocalDeclView::Cdecl { bi, .. } => bi,
            LocalDeclView::Ldecl { .. } => BinderInfo::Default,
            _ => unreachable!("LocalDecl: cdecl or ldecl"),
        }
    }
    fn fvar_id(&self) -> &FVarId {
        match self.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => fvar_id,
            _ => unreachable!("LocalDecl: cdecl or ldecl"),
        }
    }
    fn is_implementation_detail(&self) -> bool {
        lean::local_decl_is_implementation_detail(self)
    }
}

/// `TransparencyMode.reducible`.
pub const TRANSPARENCY_REDUCIBLE: TransparencyMode = TransparencyMode::Reducible;

/// `MetaM`'s runtime operations.
pub trait MetaOps<'a> {
    /// The context, borrowed for the handle's lifetime.
    fn context(&self) -> &'a MetaContext;
    /// The `CoreM` layer.
    fn core(&self) -> &CoreM<'a>;
    fn core_mut(&mut self) -> &mut CoreM<'a>;
    fn env(&self) -> Environment;
    /// Reads the environment borrowed (no new reference: lookups are hot).
    fn with_env_ref<R>(&self, f: impl FnOnce(&Environment) -> R) -> R;
    fn options(&self) -> &'a Options;
    fn lctx(&self) -> &'a LocalContext;
    /// `getLocalInstances`.
    fn local_instances(&self) -> &'a LArray<LocalInstance>;
    /// `(← getConfig)`.
    fn config(&self) -> MetaConfig;
    /// `getConfig`, borrowed from the context (no new reference: the hot paths read flags).
    fn config_ref(&self) -> &'a MetaConfig;
    /// `(← getConfig).transparency`.
    fn transparency(&self) -> TransparencyMode;
    /// `getMCtx` (a new reference: prefer [`MetaOps::with_mctx_ref`] to read).
    fn mctx(&self) -> MetavarContext;
    /// Reads the metavariable context borrowed.
    fn with_mctx_ref<R>(&self, f: impl FnOnce(&MetavarContext) -> R) -> R;
    /// `setMCtx mctx`.
    fn set_mctx(&mut self, mctx: MetavarContext);
    /// `modifyMCtx f`: the context taken out of the state (exclusive when nothing else holds
    /// it, so `f` updates it in place).
    fn modify_mctx(&mut self, f: impl FnOnce(MetavarContext) -> MetavarContext);
    /// Runs `f` with the context `ctx` (`withReader`).
    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R;
    /// `withReader (fun ctx => { ctx with lctx })`.
    fn with_lctx<R>(&mut self, lctx: LocalContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R;
    /// `withLocalContextImp lctx localInsts x`.
    fn with_local_context<R>(
        &mut self,
        lctx: LocalContext,
        local_insts: LArray<LocalInstance>,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R;
    /// `withTransparency mode x` (a new context unless the mode is already `mode`).
    fn with_transparency<R>(
        &mut self,
        mode: TransparencyMode,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R;
    /// `withReducible x`.
    fn with_reducible<R>(&mut self, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R;
    /// `withIncRecDepth x`.
    fn with_inc_rec_depth<R>(
        &mut self,
        f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `checkSystem module`.
    fn check_system(&mut self, module: &str) -> MetaResult<()>;
    /// `withMCtx mctx x`: `x` on `mctx`, the metavariable context put back whatever happens.
    fn with_mctx<R>(&mut self, mctx: MetavarContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R;
    /// `withNewMCtxDepth (allowLevelAssignments) x`.
    fn with_new_mctx_depth<R>(
        &mut self,
        allow_level_assignments: bool,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R;
    /// `saveState`.
    fn save_state(&mut self) -> MetaResult<MetaSavedState>;
    /// `s.restore` (Lean's own rules: caches kept, the type class cache rolled back with the
    /// environment).
    fn restore(&mut self, s: &MetaSavedState) -> MetaResult<()>;
    /// `mkFreshId` (from `Core.State.ngen`).
    fn mk_fresh_id(&mut self) -> Name;
    /// `mkFreshFVarId`.
    fn mk_fresh_fvar_id(&mut self) -> FVarId;
    fn whnf(&mut self, e: Expr) -> MetaResult<Expr>;
    fn whnf_r(&mut self, e: Expr) -> MetaResult<Expr>;
    fn whnf_d(&mut self, e: Expr) -> MetaResult<Expr>;
    fn infer_type(&mut self, e: Expr) -> MetaResult<Expr>;
    fn is_def_eq(&mut self, a: Expr, b: Expr) -> MetaResult<bool>;
    fn mk_fresh_level_mvar(&mut self) -> MetaResult<Level>;
    /// `instantiateMVars e` (the metavariable context taken out and put back updated).
    fn instantiate_mvars(&mut self, e: Expr) -> Expr;
    /// `getExprMVarAssignment? id`.
    fn get_expr_mvar_assignment(&self, id: &MVarId) -> Option<Expr>;
    /// `fvarId.getDecl`.
    fn get_fvar_decl(&mut self, fvar_id: &FVarId) -> MetaResult<LocalDecl>;
    /// `getFVarLocalDecl fvar`.
    fn get_fvar_local_decl(&mut self, fvar: &Expr) -> MetaResult<LocalDecl>;
    /// `mvarId.getDecl`.
    fn get_mvar_decl(&mut self, id: &MVarId) -> MetaResult<MetavarDecl>;
    /// `mvarId.withContext x` (`withMVarContextImp`).
    fn with_mvar_context<R>(
        &mut self,
        id: &MVarId,
        f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `isClass (← getEnv) n`.
    fn is_class_name(&self, n: &Name) -> bool;
    /// `isClassQuickConst? n`.
    fn is_class_quick_const(&mut self, n: &Name) -> MetaResult<LOption<Name>>;
    /// `isClassQuick? type`.
    fn is_class_quick(&mut self, ty: &Expr) -> MetaResult<LOption<Name>>;
    /// `withNewLocalInstance className fvar k`.
    fn with_new_local_instance<R>(
        &mut self,
        class_name: Name,
        fvar: &Expr,
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `withNewLocalInstancesImp fvars i k`.
    fn with_new_local_instances<R>(
        &mut self,
        fvars: &[Expr],
        i: usize,
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `forallTelescopeReducingAuxAux reducing maxFVars? type k cleanupAnnotations
    /// whnfTypeIfReducing`.
    fn forall_telescope_aux_aux<R>(
        &mut self,
        reducing: bool,
        max_fvars: Option<impl Into<Cut>>,
        ty: Expr,
        cleanup: bool,
        whnf_type_if_reducing: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `forallTelescopeReducingAux type maxFVars? k cleanupAnnotations whnfType`.
    fn forall_telescope_reducing_aux<R>(
        &mut self,
        ty: Expr,
        max_fvars: Option<impl Into<Cut>>,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `forallTelescopeReducing type k (cleanupAnnotations) (whnfType)`.
    fn forall_telescope_reducing<R>(
        &mut self,
        ty: Expr,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `forallTelescope type k (cleanupAnnotations)`.
    fn forall_telescope<R>(
        &mut self,
        ty: Expr,
        cleanup: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `isClassApp? type` (`type` in weak head normal form).
    fn is_class_app(&self, ty: &Expr) -> Option<Name>;
    /// `isClassExpensive? type`.
    fn is_class_expensive(&mut self, ty: Expr) -> MetaResult<Option<Name>>;
    /// `isClassImp? type`.
    fn is_class_imp(&mut self, ty: Expr) -> MetaResult<Option<Name>>;
    /// `isClass? type`: `none` also when the check throws an ordinary exception.
    fn is_class(&mut self, ty: Expr) -> MetaResult<Option<Name>>;
    /// `withLocalDecl n bi type k`.
    fn with_local_decl<R>(
        &mut self,
        n: Name,
        bi: BinderInfo,
        ty: Expr,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `withLetDecl n type val k nondep kind` (`withLetDeclImp`).
    fn with_let_decl<R>(
        &mut self,
        n: Name,
        ty: Expr,
        val: Expr,
        nondep: bool,
        kind: u8,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `withLocalInstances decls k` (`withLocalInstancesImp`).
    fn with_local_instances<R>(
        &mut self,
        decls: &[LocalDecl],
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
    /// `withExistingLocalDecls decls k` (`withExistingLocalDeclsImp`).
    fn with_existing_local_decls<R>(
        &mut self,
        decls: &[LocalDecl],
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R>;
}

impl<'a> MetaOps<'a> for MetaM<'a> {
    fn context(&self) -> &'a MetaContext {
        self.ctx()
    }
    fn core(&self) -> &CoreM<'a> {
        self.inner()
    }
    fn core_mut(&mut self) -> &mut CoreM<'a> {
        self.inner_mut()
    }
    fn env(&self) -> Environment {
        self.inner().env()
    }
    #[inline]
    fn with_env_ref<R>(&self, f: impl FnOnce(&Environment) -> R) -> R {
        use crate::core::rt::core_m::CoreOps;
        self.inner().with_env_ref(f)
    }
    fn options(&self) -> &'a Options {
        self.inner().options()
    }
    fn lctx(&self) -> &'a LocalContext {
        self.ctx().lctx()
    }
    fn local_instances(&self) -> &'a LArray<LocalInstance> {
        self.ctx().local_instances()
    }
    fn config(&self) -> MetaConfig {
        lean::context_config(self.ctx())
    }
    fn config_ref(&self) -> &'a MetaConfig {
        self.ctx().keyed_config().config()
    }
    fn transparency(&self) -> TransparencyMode {
        self.config_ref().transparency()
    }
    fn mctx(&self) -> MetavarContext {
        self.with_state(|s| s.mctx().clone())
    }
    #[inline]
    fn with_mctx_ref<R>(&self, f: impl FnOnce(&MetavarContext) -> R) -> R {
        self.with_state(|s| f(s.mctx()))
    }
    fn set_mctx(&mut self, mctx: MetavarContext) {
        self.state().update(|s| s.with_mctx(mctx));
    }
    #[inline]
    fn modify_mctx(&mut self, f: impl FnOnce(MetavarContext) -> MetavarContext) {
        // `modify fun s => { s with mctx := f s.mctx }`: the context moved out of the state (field
        // 0), so that `f` updates it in place when nothing else holds it (spec 023 FR20).
        self.state().update(|s| {
            let mut o = s.into_obj();
            {
                let mut sm = o.make_mut().expect("Meta.State: a constructor");
                let mctx = MetavarContext::from_obj(sm.take(0));
                sm.set(0, f(mctx).into_obj());
            }
            lean_types::lean::meta::basic::State::from_obj(o)
        });
    }
    #[inline]
    fn with_meta_ctx<R>(&mut self, ctx: &MetaContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        self.with_ctx(ctx, f)
    }
    #[inline]
    fn with_lctx<R>(&mut self, lctx: LocalContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        let ctx = crate::core::rt::core_m::copy_of(self.ctx()).with_lctx(lctx);
        self.with_ctx(&ctx, f)
    }
    #[inline]
    fn with_local_context<R>(
        &mut self,
        lctx: LocalContext,
        local_insts: LArray<LocalInstance>,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R {
        let ctx = crate::core::rt::core_m::copy_of(self.ctx())
            .with_lctx(lctx)
            .with_local_instances(local_insts);
        self.with_ctx(&ctx, f)
    }
    #[inline]
    fn with_transparency<R>(
        &mut self,
        mode: TransparencyMode,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R {
        if self.transparency() == mode {
            return f(&mut self.reborrow());
        }
        // The derived context, memoized by the context's identity (crate::meta::derived_ctx).
        crate::meta::derived_ctx::with_derived_ctx_key(
            &mut self.reborrow(),
            crate::meta::derived_ctx::transparency_key(mode),
            |ctx| {
                let keyed = crate::meta::basic_state::config_with_key_set_transparency(
                    mode,
                    ctx.keyed_config(),
                );
                crate::core::rt::core_m::copy_of(ctx).with_keyed_config(keyed)
            },
            f,
        )
    }
    #[inline]
    fn with_reducible<R>(&mut self, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        self.with_transparency(TRANSPARENCY_REDUCIBLE, f)
    }
    #[inline]
    fn with_inc_rec_depth<R>(
        &mut self,
        f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let ctx = self.inner().ctx();
        crate::core::rt::core_m::check_rec_depth(ctx)?;
        // The derived Core context, memoized by the context's identity (crate::meta::derived_ctx): the
        // same `currRecDepth + 1`, and the cold part shared as before.
        let inner_ctx = crate::meta::derived_ctx::derived_core_ctx(
            ctx,
            crate::meta::derived_ctx::Site::IncRecDepth,
            crate::core::rt::core_m::deeper,
        );
        self.with_inner(|c| c.rebind(&inner_ctx), f)
    }
    fn check_system(&mut self, module: &str) -> MetaResult<()> {
        self.inner_mut().check_system(module)
    }
    #[inline]
    fn with_mctx<R>(&mut self, mctx: MetavarContext, f: impl FnOnce(&mut MetaM<'_>) -> R) -> R {
        let saved = self.mctx();
        self.set_mctx(mctx);
        let r = f(&mut self.reborrow());
        self.set_mctx(saved);
        r
    }
    #[inline]
    fn with_new_mctx_depth<R>(
        &mut self,
        allow_level_assignments: bool,
        f: impl FnOnce(&mut MetaM<'_>) -> R,
    ) -> R {
        let (saved_mctx, saved_postponed) =
            self.with_state(|s| (s.mctx().clone(), s.postponed().clone()));
        self.state().update(|s| {
            let m = s.mctx().clone();
            s.with_mctx(lean::metavar_context_inc_depth(m, allow_level_assignments))
                .with_postponed(crate::core::rt::imports::persistent_array_empty())
        });
        let r = f(&mut self.reborrow());
        self.state()
            .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
        r
    }
    fn save_state(&mut self) -> MetaResult<MetaSavedState> {
        crate::meta::basic_state::save_state(self)
    }
    fn restore(&mut self, s: &MetaSavedState) -> MetaResult<()> {
        crate::meta::basic_state::saved_state_restore(self, s)
    }
    fn mk_fresh_id(&mut self) -> Name {
        // `modifyGet fun s => (s.ngen.curr, { s with ngen := s.ngen.next })`: the generator moved
        // out of the state (field 2), so that `next` updates it in place when nothing else holds
        // it (spec 023 FR20).
        let mut out = None;
        self.inner_mut().state().update(|s| {
            let mut o = s.into_obj();
            {
                let mut sm = o.make_mut().expect("Core.State: a constructor");
                let g = lean_types::init::meta_types::NameGenerator::from_obj(sm.take(2));
                let idx = g.idx().clone();
                out = Some(Name::num(g.name_prefix().clone(), idx.clone()));
                // A small index steps in place; one past a machine word (a memo's replayed counts,
                // spec 027 FR12) steps as stock's `Nat.succ` does.
                let next = match idx.to_small() {
                    Some(i) => Nat::from_u64(i as u64 + 1),
                    None => idx.add(&Nat::small(1)),
                };
                sm.set(2, g.with_idx(next).into_obj());
            }
            lean_types::lean::core_m::State::from_obj(o)
        });
        out.expect("set by the update")
    }
    fn mk_fresh_fvar_id(&mut self) -> FVarId {
        FVarId::mk(self.mk_fresh_id())
    }
    fn whnf(&mut self, e: Expr) -> MetaResult<Expr> {
        // The port directly (no round trip through the exported C entry and its owned
        // arguments).
        crate::meta::whnf::whnf_imp(&mut self.reborrow(), e)
    }
    fn whnf_r(&mut self, e: Expr) -> MetaResult<Expr> {
        self.with_transparency(TRANSPARENCY_REDUCIBLE, |m| m.whnf(e))
    }
    fn whnf_d(&mut self, e: Expr) -> MetaResult<Expr> {
        self.with_transparency(TransparencyMode::Default, |m| m.whnf(e))
    }
    fn infer_type(&mut self, e: Expr) -> MetaResult<Expr> {
        crate::meta::infer_type::infer_type_imp(&mut self.reborrow(), e)
    }
    fn is_def_eq(&mut self, a: Expr, b: Expr) -> MetaResult<bool> {
        crate::meta::meta_basic::is_expr_def_eq(&mut self.reborrow(), a, b)
    }
    fn mk_fresh_level_mvar(&mut self) -> MetaResult<Level> {
        Ok(crate::meta::meta_basic::mk_fresh_level_mvar(
            &mut self.reborrow(),
        ))
    }
    fn instantiate_mvars(&mut self, e: Expr) -> Expr {
        if !e.has_mvar() {
            return e;
        }
        let mut out = None;
        self.state().update(|s| {
            // `instantiateMVarsCore (← getMCtx) e`, then `modifyMCtx fun _ => mctx`: the context
            // taken out of the state, so its assignments are updated in place.
            s.update_mctx(|mctx| {
                let r = lean::instantiate_mvars_core(mctx, e);
                let (e, mctx) = (r.fst().clone(), r.snd().clone());
                out = Some(e);
                mctx
            })
        });
        out.expect("set by the update")
    }
    fn get_expr_mvar_assignment(&self, id: &MVarId) -> Option<Expr> {
        self.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_expr_assignment(mctx, id).cloned())
    }
    fn get_fvar_decl(&mut self, fvar_id: &FVarId) -> MetaResult<LocalDecl> {
        crate::meta::meta_basic::fvar_id_get_decl(&mut self.reborrow(), fvar_id)
    }
    fn get_fvar_local_decl(&mut self, fvar: &Expr) -> MetaResult<LocalDecl> {
        let id = fvar.fvar_id().clone();
        self.get_fvar_decl(&id)
    }
    fn get_mvar_decl(&mut self, id: &MVarId) -> MetaResult<MetavarDecl> {
        crate::meta::meta_basic::mvar_id_get_decl(&mut self.reborrow(), id)
    }
    #[inline]
    fn with_mvar_context<R>(
        &mut self,
        id: &MVarId,
        f: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let d = self.get_mvar_decl(id)?;
        self.with_local_context(d.lctx().clone(), d.local_instances().clone(), f)
    }
    fn is_class_name(&self, n: &Name) -> bool {
        lean::is_class(&self.env(), n)
    }
    fn is_class_quick_const(&mut self, n: &Name) -> MetaResult<LOption<Name>> {
        let r = lean::is_class_quick_const_q(self, n.clone())?;
        Ok(match r.view() {
            LeanLOptionView::None => LOption::None,
            LeanLOptionView::Undef => LOption::Undef,
            LeanLOptionView::Some { a0 } => LOption::Some(a0.clone()),
            _ => unreachable!("LOption: none, some or undef"),
        })
    }
    fn is_class_quick(&mut self, ty: &Expr) -> MetaResult<LOption<Name>> {
        match ty.view() {
            ExprView::Bvar { .. }
            | ExprView::Lit { .. }
            | ExprView::Fvar { .. }
            | ExprView::Sort { .. }
            | ExprView::Lam { .. } => Ok(LOption::None),
            ExprView::LetE { .. } | ExprView::Proj { .. } => Ok(LOption::Undef),
            ExprView::ForallE { body, .. } => self.is_class_quick(body),
            ExprView::Mdata { expr, .. } => self.is_class_quick(expr),
            ExprView::Const { decl_name, .. } => self.is_class_quick_const(decl_name),
            ExprView::Mvar { mvar_id } => match self.get_expr_mvar_assignment(mvar_id) {
                None => Ok(LOption::None),
                Some(v) => self.is_class_quick(&v),
            },
            ExprView::App { .. } => {
                let f = ty.get_app_fn();
                match f.view() {
                    ExprView::Const { decl_name, .. } => self.is_class_quick_const(decl_name),
                    ExprView::Lam { .. } => Ok(LOption::Undef),
                    ExprView::Mvar { mvar_id } => match self.get_expr_mvar_assignment(mvar_id) {
                        None => Ok(LOption::None),
                        Some(v) => match v.get_app_fn().view() {
                            ExprView::Const { decl_name, .. } => {
                                self.is_class_quick_const(decl_name)
                            }
                            _ => Ok(LOption::Undef),
                        },
                    },
                    _ => Ok(LOption::None),
                }
            }
            _ => Ok(LOption::None),
        }
    }
    #[inline]
    fn with_new_local_instance<R>(
        &mut self,
        class_name: Name,
        fvar: &Expr,
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let decl = self.get_fvar_local_decl(fvar)?;
        if decl.is_implementation_detail() {
            return k(&mut self.reborrow());
        }
        let insts = self
            .local_instances()
            .clone()
            .push(LocalInstance::mk(class_name, fvar.clone()));
        let ctx = crate::core::rt::core_m::copy_of(self.ctx()).with_local_instances(insts);
        self.with_ctx(&ctx, k)
    }
    #[inline]
    fn with_new_local_instances<R>(
        &mut self,
        fvars: &[Expr],
        i: usize,
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        if i >= fvars.len() {
            return k(&mut self.reborrow());
        }
        let fvar = &fvars[i];
        let decl = self.get_fvar_local_decl(fvar)?;
        let class = match self.is_class_quick(decl.type_())? {
            LOption::None => None,
            LOption::Undef => self.is_class_expensive(decl.type_().clone())?,
            LOption::Some(c) => Some(c),
        };
        match class {
            None => self.with_new_local_instances(fvars, i + 1, k),
            Some(c) => self
                .with_new_local_instance(c, fvar, |m| m.with_new_local_instances(fvars, i + 1, k)),
        }
    }
    #[inline]
    fn forall_telescope_aux_aux<R>(
        &mut self,
        reducing: bool,
        max_fvars: Option<impl Into<Cut>>,
        ty: Expr,
        cleanup: bool,
        whnf_type_if_reducing: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let t = Telescope {
            reducing,
            max_fvars: max_fvars.map(Into::into),
            cleanup,
            whnf_type_if_reducing,
        };
        let lctx = self.lctx().clone();
        t.process(&mut self.reborrow(), lctx, Vec::new(), 0, ty, Box::new(k))
    }
    #[inline]
    fn forall_telescope_reducing_aux<R>(
        &mut self,
        ty: Expr,
        max_fvars: Option<impl Into<Cut>>,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let max_fvars = max_fvars.map(Into::into);
        if max_fvars.is_some_and(|n| n == 0) {
            let t = if whnf_type { self.whnf(ty)? } else { ty };
            return k(&mut self.reborrow(), &[], t);
        }
        let new_ty = self.whnf(ty.clone())?;
        if new_ty.is_forall() {
            self.forall_telescope_aux_aux(true, max_fvars, new_ty, cleanup, whnf_type, k)
        } else if whnf_type {
            k(&mut self.reborrow(), &[], new_ty)
        } else {
            k(&mut self.reborrow(), &[], ty)
        }
    }
    #[inline]
    fn forall_telescope_reducing<R>(
        &mut self,
        ty: Expr,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        self.forall_telescope_reducing_aux(ty, None::<Cut>, cleanup, whnf_type, k)
    }
    #[inline]
    fn forall_telescope<R>(
        &mut self,
        ty: Expr,
        cleanup: bool,
        k: impl FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        self.forall_telescope_aux_aux(false, None::<Cut>, ty, cleanup, false, k)
    }
    fn is_class_app(&self, ty: &Expr) -> Option<Name> {
        match ty.get_app_fn().view() {
            ExprView::Const { decl_name, .. } if self.is_class_name(decl_name) => {
                Some(decl_name.clone())
            }
            _ => None,
        }
    }
    fn is_class_expensive(&mut self, ty: Expr) -> MetaResult<Option<Name>> {
        self.with_reducible(|m| {
            m.forall_telescope_reducing(ty, false, true, |m, _, t| Ok(m.is_class_app(&t)))
        })
    }
    fn is_class_imp(&mut self, ty: Expr) -> MetaResult<Option<Name>> {
        match self.is_class_quick(&ty)? {
            LOption::None => Ok(None),
            LOption::Some(c) => Ok(Some(c)),
            LOption::Undef => self.is_class_expensive(ty),
        }
    }
    fn is_class(&mut self, ty: Expr) -> MetaResult<Option<Name>> {
        try_catch(self, |m| m.is_class_imp(ty), |_, _| Ok(None))
    }
    #[inline]
    fn with_local_decl<R>(
        &mut self,
        n: Name,
        bi: BinderInfo,
        ty: Expr,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let fvar_id = self.mk_fresh_fvar_id();
        let lctx = lean::local_context_mk_local_decl(
            self.lctx().clone(),
            fvar_id.clone(),
            n,
            ty.clone(),
            bi,
            0,
        );
        let fvar = Expr::fvar(fvar_id);
        self.with_lctx(lctx, |m| match m.is_class(ty)? {
            Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone())),
            None => k(m, fvar),
        })
    }
    #[inline]
    fn with_let_decl<R>(
        &mut self,
        n: Name,
        ty: Expr,
        val: Expr,
        nondep: bool,
        kind: u8,
        k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let fvar_id = self.mk_fresh_fvar_id();
        let lctx = lean::local_context_mk_let_decl(
            self.lctx().clone(),
            fvar_id.clone(),
            n,
            ty.clone(),
            val,
            nondep,
            kind,
        );
        let fvar = Expr::fvar(fvar_id);
        self.with_lctx(lctx, |m| match m.is_class(ty)? {
            Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone())),
            None => k(m, fvar),
        })
    }
    #[inline]
    fn with_local_instances<R>(
        &mut self,
        decls: &[LocalDecl],
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let mut insts = self.local_instances().clone();
        let size = insts.len();
        for decl in decls {
            if decl.is_implementation_detail() {
                continue;
            }
            if let Some(class_name) = self.is_class(decl.type_().clone())? {
                let id = decl.fvar_id();
                // `localInsts.any (·.fvar.isFVarOf decl.fvarId)`.
                let present = insts
                    .iter()
                    .any(|li| crate::data::vocab::expr::is_fvar_of(li.fvar(), id));
                if !present {
                    insts = insts.push(LocalInstance::mk(class_name, Expr::fvar(id.clone())));
                }
            }
        }
        if insts.len() == size {
            return k(&mut self.reborrow());
        }
        let ctx = crate::core::rt::core_m::copy_of(self.ctx()).with_local_instances(insts);
        self.with_ctx(&ctx, k)
    }
    #[inline]
    fn with_existing_local_decls<R>(
        &mut self,
        decls: &[LocalDecl],
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let mut lctx = self.lctx().clone();
        for decl in decls {
            lctx = lean::local_context_add_decl(lctx, decl.clone());
        }
        self.with_lctx(lctx, |m| m.with_local_instances(decls, k))
    }
}

/// `e.instantiateRevRange begin end subst`.
pub fn instantiate_rev_range(e: &Expr, begin: usize, end: usize, subst: &LArray<Expr>) -> Expr {
    lean::expr_instantiate_rev_range(e, begin, end, subst)
}

/// `e.cleanupAnnotations`.
pub fn cleanup_annotations(e: Expr) -> Expr {
    lean::expr_cleanup_annotations(e)
}

/// `xs` as a Lean array.
pub fn expr_array(xs: &[Expr]) -> LArray<Expr> {
    let mut a = LArray::new();
    for x in xs {
        a = a.push(x.clone());
    }
    a
}

/// The parameters of `forallTelescopeReducingAuxAux`.
struct Telescope {
    reducing: bool,
    max_fvars: Option<Cut>,
    cleanup: bool,
    whnf_type_if_reducing: bool,
}

type TelescopeK<'k, R> = Box<dyn FnOnce(&mut MetaM<'_>, &[Expr], Expr) -> MetaResult<R> + 'k>;

impl Telescope {
    fn lt_max(&self, n: usize) -> bool {
        self.max_fvars.is_none_or(|m| m > n)
    }

    /// `process lctx fvars j type`: the telescope's binders become free variables in `lctx`; a
    /// type that reduces to another telescope continues inside the local instances added so far.
    fn process<R>(
        &self,
        m: &mut MetaM<'_>,
        mut lctx: LocalContext,
        mut fvars: Vec<Expr>,
        j: usize,
        mut ty: Expr,
        k: TelescopeK<'_, R>,
    ) -> MetaResult<R> {
        loop {
            if let ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = ty.view()
            {
                if self.lt_max(fvars.len()) {
                    let d = crate::meta::imports::instantiate_rev_range_slice(
                        binder_type,
                        j,
                        fvars.len(),
                        &fvars,
                    );
                    let d = if self.cleanup {
                        cleanup_annotations(d)
                    } else {
                        d
                    };
                    let fvar_id = m.mk_fresh_fvar_id();
                    lctx = lean::local_context_mk_local_decl(
                        lctx,
                        fvar_id.clone(),
                        binder_name.clone(),
                        d,
                        binder_info,
                        0,
                    );
                    fvars.push(Expr::fvar(fvar_id));
                    let b = body.clone();
                    ty = b;
                    continue;
                }
                let ty =
                    crate::meta::imports::instantiate_rev_range_slice(&ty, j, fvars.len(), &fvars);
                return m.with_lctx(lctx, |m| {
                    m.with_new_local_instances(&fvars, j, |m| k(m, &fvars, ty))
                });
            }
            let ty = crate::meta::imports::instantiate_rev_range_slice(&ty, j, fvars.len(), &fvars);
            // The new variables alone, for their instances. All of them go on to the rest of the telescope: a
            // copy of all kept here, once for each time the type is reduced, was `n²` for `n` arrows.
            let new = fvars[j..].to_vec();
            return m.with_lctx(lctx.clone(), |m| {
                m.with_new_local_instances(&new, 0, move |m| {
                    if self.reducing && self.lt_max(fvars.len()) {
                        let new_ty = m.whnf(ty.clone())?;
                        if new_ty.is_forall() {
                            let n = fvars.len();
                            return self.process(m, lctx, fvars, n, new_ty, k);
                        }
                        if self.whnf_type_if_reducing {
                            return k(m, &fvars, new_ty);
                        }
                    }
                    k(m, &fvars, ty)
                })
            });
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::import! {
        pap fn p_l_lean_meta_instbudgetedbeqexprconfigcachekey_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instBudgetedBEqExprConfigCacheKey___lam__0___boxed" / 4;
    }
    use lean_obj::cst::obj;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.819381015._hygCtx._hyg.12", module = "Lean.Meta.Basic")] pub c_private_lean_meta_basic_0_lean_meta_instimpl_lean_meta_basic_819381015_hygctx_hyg_12 "_private.Lean.Meta.Basic.0.Lean.Meta.instImpl._@.Lean.Meta.Basic.819381015._hygCtx._hyg.12" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Meta.Basic.0.Lean.Meta.RealizeConstantResult")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeConstantResult", module = "Lean.Meta.Basic")] pub c_private_lean_meta_basic_0_lean_meta_insttypenamerealizeconstantresult "_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeConstantResult" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Meta.Basic.0.Lean.Meta.RealizeConstantResult")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeValueResult", module = "Lean.Meta.Basic")] pub c_private_lean_meta_basic_0_lean_meta_insttypenamerealizevalueresult "_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeValueResult" = { lean_obj::Value::into_obj(lean_name!("_private.Lean.Meta.Basic.0.Lean.Meta.RealizeValueResult")) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instBudgetedBEqExprConfigCacheKey", module = "Lean.Meta.Basic")] pub c_l_lean_meta_instbudgetedbeqexprconfigcachekey "Lean.Meta.instBudgetedBEqExprConfigCacheKey" = {
        let x_1 = c_l_lean_meta_instbudgetedbeqexprconfigcachekey_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instbudgetedbeqexprconfigcachekey_closed_0 "Lean.Meta.instBudgetedBEqExprConfigCacheKey._closed_0" = {
        let x_1 = obj(p_l_lean_meta_instbudgetedbeqexprconfigcachekey_lam_0_boxed_0());
        x_1
    } }
}
