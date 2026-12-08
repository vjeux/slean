//! `MetaM` (Lean v4.36.0's `src/Lean/Meta/Basic.lean`): `ReaderT Meta.Context (StateRefT
//! Meta.State CoreM)`. The handle borrows the context and the state reference compiled code
//! passes, over the `CoreM` handle; functions return [`MetaResult`]. This file is the runtime
//! part (contexts, state, save/restore, scoped changes, the local-instance telescopes): what
//! every `MetaM` port builds on.

use slean_core::core_m::{CoreM, CoreOps, CoreResult, result_of};

use slean_core::views::{
    Array, BinderInfo, Environment, Expr, ExprExt, ExprView, FVarId, Handle, Level, MVarId, Name,
    O, Obj, Options, PersistentArray, PersistentArrayExt, borrow, nat, nat_value, own,
};
use slean_rt::lean::*;

pub use lean_abi::lean::local_context::{LocalContext, LocalDecl, LocalDeclView};
pub use lean_abi::lean::meta::basic::{Context as MetaContext, SavedState, State as MetaState};
pub use lean_abi::lean::metavar_context::{LocalInstance, MetavarContext, MetavarDecl};

/// The result of a `MetaM` computation.
pub type MetaResult<T = Obj> = CoreResult<T>;

pub use lean_abi::monad::MetaM;

/// The handle on compiled code's implicit arguments, borrowed from the slots holding them.
///
/// # Safety
/// The four objects are a live `Meta.Context`, `Meta.State` reference, `Core.Context` and
/// `Core.State` reference for the handle's uses.
pub unsafe fn meta_m<'a>(ctx: &'a O, st: &'a O, cctx: &'a O, cst: &'a O) -> MetaM<'a> {
    unsafe {
        MetaM {
            ctx: borrow(ctx),
            st: borrow(st),
            core: CoreM {
                ctx: borrow(cctx),
                st: borrow(cst),
            },
        }
    }
}

unsafe extern "C" {
    fn lean_whnf(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn lean_infer_type(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_whnfR(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_whnfD(e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_isExprDefEq(a: O, b: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_mkFreshLevelMVar(ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_saveState(ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_SavedState_restore(s: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_FVarId_getDecl(id: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_MVarId_getDecl___boxed(id: O, ctx: O, st: O, cctx: O, cst: O, w: O) -> O;
    fn l_Lean_instantiateMVarsCore(mctx: O, e: O) -> O;
    fn l_Lean_MetavarContext_getExprAssignmentCore_x3f(mctx: O, id: O) -> O;
    fn l_Lean_MetavarContext_incDepth(mctx: O, allow: u8) -> O;
    fn l_Lean_LocalDecl_isImplementationDetail(d: O) -> u8;
    fn l_Lean_LocalContext_mkLocalDecl(lctx: O, id: O, n: O, t: O, bi: u8, kind: u8) -> O;
    fn l_Lean_LocalContext_mkLetDecl(lctx: O, id: O, n: O, t: O, v: O, nondep: u8, kind: u8) -> O;
    fn l_Lean_LocalContext_addDecl(lctx: O, decl: O) -> O;
    fn l_Lean_isClass(env: O, n: O) -> u8;
    fn l_Lean_Name_num___override(p: O, i: O) -> O;
    fn l_Lean_Meta_ConfigWithKey_setTransparency(mode: u8, cfg: O) -> O;
    fn l_Lean_Meta_Context_config(ctx: O) -> O;
    fn lean_expr_instantiate_rev_range(e: O, begin: O, end: O, subst: O) -> O;
    fn l_Lean_Expr_cleanupAnnotations(e: O) -> O;
}

/// What the runtime reads from a `Meta.Context` beyond its fields.
pub trait MetaContextExt {
    /// `(← getConfig).transparency`.
    fn transparency(&self) -> u8;
    /// `{ ctx with keyedConfig := ctx.keyedConfig.setTransparency mode }`.
    fn set_transparency(self, mode: u8) -> MetaContext;
}

impl MetaContextExt for MetaContext {
    fn transparency(&self) -> u8 {
        unsafe {
            let c: Obj = own(l_Lean_Meta_Context_config(self.as_raw()));
            lean_ctor_get_uint8(c.as_raw(), 9)
        }
    }
    fn set_transparency(self, mode: u8) -> MetaContext {
        let k = unsafe {
            own(l_Lean_Meta_ConfigWithKey_setTransparency(
                mode,
                self.keyed_config().clone().into_raw(),
            ))
        };
        self.with_keyed_config(k)
    }
}

/// What the runtime adds to `MetavarContext`.
pub trait MetavarContextExt {
    fn depth_(&self) -> usize;
    /// `mctx.getExprAssignmentCore? id`.
    fn get_expr_assignment(&self, id: &MVarId) -> Option<Expr>;
    /// `mctx.incDepth allowLevelAssignments`.
    fn inc_depth(self, allow_level_assignments: bool) -> MetavarContext;
}

impl MetavarContextExt for MetavarContext {
    fn depth_(&self) -> usize {
        nat_value(self.depth())
    }
    fn get_expr_assignment(&self, id: &MVarId) -> Option<Expr> {
        let r: lean_abi::Option<Expr> = unsafe {
            own(l_Lean_MetavarContext_getExprAssignmentCore_x3f(
                self.as_raw(),
                id.as_raw(),
            ))
        };
        r.get().cloned()
    }
    fn inc_depth(self, allow_level_assignments: bool) -> MetavarContext {
        unsafe {
            own(l_Lean_MetavarContext_incDepth(
                self.into_raw(),
                allow_level_assignments as u8,
            ))
        }
    }
}

/// What the runtime adds to `LocalDecl`.
pub trait LocalDeclExt {
    fn type_(&self) -> &Expr;
    /// `decl.binderInfo` (`default` for a let).
    fn binder_info(&self) -> BinderInfo;
    fn is_implementation_detail(&self) -> bool;
}

impl LocalDeclExt for LocalDecl {
    fn type_(&self) -> &Expr {
        match self.view() {
            LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type,
        }
    }
    fn binder_info(&self) -> BinderInfo {
        match self.view() {
            LocalDeclView::Cdecl { bi, .. } => bi,
            LocalDeclView::Ldecl { .. } => BinderInfo::Default,
        }
    }
    fn is_implementation_detail(&self) -> bool {
        unsafe { l_Lean_LocalDecl_isImplementationDetail(self.as_raw()) != 0 }
    }
}

/// `lctx.mkLocalDecl fvarId userName type bi`.
pub fn mk_local_decl(
    lctx: LocalContext,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: BinderInfo,
) -> LocalContext {
    unsafe {
        own(l_Lean_LocalContext_mkLocalDecl(
            lctx.into_raw(),
            fvar_id.into_raw(),
            user_name.into_raw(),
            ty.into_raw(),
            bi as u8,
            0,
        ))
    }
}

/// `MetaM`'s runtime operations, on lean_abi's handle (PORT-DESIGN.md §4).
pub trait MetaOps<'a>: Copy {
    /// The handle.
    fn h(&self) -> MetaM<'a>;

    /// Calls a compiled `MetaM` function, `f(ctx, st, cctx, cst)` with all four borrowed.
    fn run(&self, f: impl FnOnce(O, O, O, O) -> O) -> MetaResult {
        let [c, s, cc, cs] = self.h().abi_args();
        result_of(unsafe { own(f(c, s, cc, cs)) })
    }

    /// Calls a compiled `MetaM` function returning a `T`.
    fn run_as<T: Handle>(&self, f: impl FnOnce(O, O, O, O) -> O) -> MetaResult<T> {
        self.run(f).map(|v| unsafe { own(v.into_raw()) })
    }

    /// Calls a compiled `MetaM` function that takes its context owned (`@[extern]`).
    fn run_owned<T: Handle>(&self, f: impl FnOnce(O, O, O, O) -> O) -> MetaResult<T> {
        unsafe {
            for o in self.h().abi_args() {
                lean_inc(o);
            }
        }
        self.run_as(f)
    }

    /// The four context objects, each with a new reference (for a `___boxed` call).
    fn owned_ctx(&self) -> [O; 4] {
        let c = self.h().abi_args();
        for o in c {
            unsafe { lean_inc(o) };
        }
        c
    }

    /// Calls a compiled `MetaM` function's `___boxed` form (everything owned, then the world).
    fn run_boxed(&self, f: impl FnOnce([O; 4]) -> O) -> MetaResult {
        result_of(unsafe { own(f(self.owned_ctx())) })
    }

    /// Calls a compiled `MetaM Bool` function.
    fn run_bool(&self, f: impl FnOnce(O, O, O, O) -> O) -> MetaResult<bool> {
        self.run(f).map(|v| v.unbox() != 0)
    }

    fn context(&self) -> &'a MetaContext {
        self.h().ctx
    }

    /// The state (a new reference: never kept across a call into Lean code).
    fn state(&self) -> MetaState {
        unsafe { own(lean_st_ref_get(self.h().st.as_raw())) }
    }

    /// `modify f` on the state.
    fn modify(&self, f: impl FnOnce(MetaState) -> MetaState) {
        unsafe {
            let s: MetaState = own(lean_st_ref_take(self.h().st.as_raw()));
            lean_dec(lean_st_ref_put(self.h().st.as_raw(), f(s).into_raw()));
        }
    }

    fn env(&self) -> Environment {
        self.h().core.env()
    }
    fn options(&self) -> &'a Options {
        self.h().core.options()
    }
    fn lctx(&self) -> &'a LocalContext {
        self.context().lctx()
    }
    /// `getLocalInstances`.
    fn local_instances(&self) -> &'a Array<LocalInstance> {
        self.context().local_instances()
    }

    /// `getMCtx`.
    fn mctx(&self) -> MetavarContext {
        self.state().mctx().clone()
    }

    /// `setMCtx mctx`.
    fn set_mctx(&self, mctx: MetavarContext) {
        self.modify(|s| s.with_mctx(mctx));
    }

    /// `modifyMCtx f`.
    fn modify_mctx(&self, g: impl FnOnce(MetavarContext) -> MetavarContext) {
        self.modify(|s| {
            let m = s.mctx().clone();
            // The state's reference is dropped before `g` runs, so `g` can update in place.
            let s = s.with_mctx(empty_mctx());
            s.with_mctx(g(m))
        });
    }

    /// Runs `f` in the context `ctx`.
    fn with_context<T>(
        &self,
        ctx: &MetaContext,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        f(MetaM { ctx, ..self.h() })
    }

    /// Runs `f` on the `CoreM` handle `core` (a changed `Core.Context`).
    fn with_core<T>(
        &self,
        core: CoreM<'_>,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        f(MetaM { core, ..self.h() })
    }

    /// `withReader (fun ctx => { ctx with lctx })`.
    fn with_lctx<T>(
        &self,
        lctx: LocalContext,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let ctx = self.context().clone().with_lctx(lctx);
        self.with_context(&ctx, f)
    }

    /// `withTransparency mode x` (a new context unless the mode is already `mode`).
    fn with_transparency<T>(
        &self,
        mode: u8,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        if self.context().transparency() == mode {
            return f(self.h());
        }
        let ctx = self.context().clone().set_transparency(mode);
        self.with_context(&ctx, f)
    }

    /// `withReducible x`.
    fn with_reducible<T>(&self, f: impl FnOnce(MetaM<'_>) -> MetaResult<T>) -> MetaResult<T> {
        self.with_transparency(TRANSPARENCY_REDUCIBLE, f)
    }

    /// `withIncRecDepth x`.
    fn with_inc_rec_depth<T>(&self, f: impl FnOnce(MetaM<'_>) -> MetaResult<T>) -> MetaResult<T> {
        self.h().core.with_inc_rec_depth(|c| {
            f(MetaM {
                core: c,
                ..self.h()
            })
        })
    }

    /// `checkSystem module`.
    fn check_system(&self, module: &str) -> MetaResult<()> {
        self.h().core.check_system(module)
    }

    /// `withMCtx mctx x`: `x` on `mctx`, the metavariable context put back afterwards whatever
    /// happens.
    fn with_mctx<T>(
        &self,
        mctx: MetavarContext,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let saved = self.mctx();
        self.set_mctx(mctx);
        let r = f(self.h());
        self.set_mctx(saved);
        r
    }

    /// `withNewMCtxDepth (allowLevelAssignments) x`.
    fn with_new_mctx_depth<T>(
        &self,
        allow_level_assignments: bool,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let saved = self.state();
        let (saved_mctx, saved_postponed) = (saved.mctx().clone(), saved.postponed().clone());
        drop(saved);
        self.modify(|s| {
            let m = s.mctx().clone();
            let s = s.with_mctx(empty_mctx());
            s.with_mctx(m.inc_depth(allow_level_assignments))
                .with_postponed(PersistentArray::empty_())
        });
        let r = f(self.h());
        self.modify(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
        r
    }

    /// `saveState`.
    fn save_state(&self) -> MetaResult<SavedState> {
        self.run_as(|c, s, cc, cs| unsafe { l_Lean_Meta_saveState(c, s, cc, cs) })
    }

    /// `s.restore` (Lean's own rules: caches kept, the type class cache rolled back with the
    /// environment).
    fn restore(&self, s: &SavedState) -> MetaResult<()> {
        self.run(|c, st, cc, cs| unsafe {
            l_Lean_Meta_SavedState_restore(s.clone().into_raw(), c, st, cc, cs)
        })
        .map(drop)
    }

    /// `mkFreshId` (from `Core.State.ngen`).
    fn mk_fresh_id(&self) -> Name {
        let mut out = None;
        self.h().core.modify(|s| {
            let g = s.ngen().clone();
            let name: Name = unsafe {
                own(l_Lean_Name_num___override(
                    g.name_prefix().clone().into_raw(),
                    g.idx().clone().into_raw(),
                ))
            };
            let next = nat_value(g.idx()) + 1;
            out = Some(name);
            s.with_ngen(g.with_idx(nat(next)))
        });
        out.unwrap()
    }

    /// `mkFreshFVarId`.
    fn mk_fresh_fvar_id(&self) -> FVarId {
        slean_core::views::cast(&self.mk_fresh_id())
    }

    fn whnf(&self, e: Expr) -> MetaResult<Expr> {
        self.run_owned(|c, s, cc, cs| unsafe { lean_whnf(e.into_raw(), c, s, cc, cs) })
    }
    fn whnf_r(&self, e: Expr) -> MetaResult<Expr> {
        self.run_as(|c, s, cc, cs| unsafe { l_Lean_Meta_whnfR(e.into_raw(), c, s, cc, cs) })
    }
    fn whnf_d(&self, e: Expr) -> MetaResult<Expr> {
        self.run_as(|c, s, cc, cs| unsafe { l_Lean_Meta_whnfD(e.into_raw(), c, s, cc, cs) })
    }
    fn infer_type(&self, e: Expr) -> MetaResult<Expr> {
        self.run_owned(|c, s, cc, cs| unsafe { lean_infer_type(e.into_raw(), c, s, cc, cs) })
    }
    fn is_def_eq(&self, a: Expr, b: Expr) -> MetaResult<bool> {
        self.run_bool(|c, s, cc, cs| unsafe {
            l_Lean_Meta_isExprDefEq(a.into_raw(), b.into_raw(), c, s, cc, cs)
        })
    }
    fn mk_fresh_level_mvar(&self) -> MetaResult<Level> {
        self.run_as(|c, s, cc, cs| unsafe { l_Lean_Meta_mkFreshLevelMVar(c, s, cc, cs) })
    }

    /// `instantiateMVars e`.
    fn instantiate_mvars(&self, e: Expr) -> Expr {
        if !e.has_mvar() {
            return e;
        }
        let r: lean_abi::Prod<Expr, MetavarContext> = unsafe {
            own(l_Lean_instantiateMVarsCore(
                self.mctx().into_raw(),
                e.into_raw(),
            ))
        };
        let (e, mctx) = (r.fst().clone(), r.snd().clone());
        drop(r);
        self.set_mctx(mctx);
        e
    }

    /// `getExprMVarAssignment? id`.
    fn get_expr_mvar_assignment(&self, id: &MVarId) -> Option<Expr> {
        self.state().mctx().get_expr_assignment(id)
    }

    /// `fvarId.getDecl`.
    fn get_fvar_decl(&self, fvar_id: &FVarId) -> MetaResult<LocalDecl> {
        self.run_as(|c, s, cc, cs| unsafe {
            l_Lean_FVarId_getDecl(fvar_id.clone().into_raw(), c, s, cc, cs)
        })
    }

    /// `getFVarLocalDecl fvar`.
    fn get_fvar_local_decl(&self, fvar: &Expr) -> MetaResult<LocalDecl> {
        match fvar.view() {
            ExprView::Fvar { fvar_id } => self.get_fvar_decl(fvar_id),
            _ => panic!("fvar expected"),
        }
    }

    /// `withLocalContextImp lctx localInsts x`: `x` with the local context and instances replaced.
    fn with_local_context<T>(
        &self,
        lctx: LocalContext,
        local_insts: Array<LocalInstance>,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let ctx = self
            .context()
            .clone()
            .with_lctx(lctx)
            .with_local_instances(local_insts);
        self.with_context(&ctx, f)
    }

    /// `mvarId.getDecl` (throws for an unknown metavariable).
    fn get_mvar_decl(&self, id: &MVarId) -> MetaResult<MetavarDecl> {
        self.run_boxed(|[a, b, c, d]| unsafe {
            l_Lean_MVarId_getDecl___boxed(id.clone().into_raw(), a, b, c, d, lean_box(0))
        })
        .map(|o| unsafe { own(o.into_raw()) })
    }

    /// `mvarId.withContext x` (`withMVarContextImp`): `x` in the metavariable's local context and
    /// local instances.
    fn with_mvar_context<T>(
        &self,
        id: &MVarId,
        f: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let d = self.get_mvar_decl(id)?;
        self.with_local_context(d.lctx().clone(), d.local_instances().clone(), f)
    }

    /// `isClass (← getEnv) n`.
    fn is_class_name(&self, n: &Name) -> bool {
        unsafe { l_Lean_isClass(self.env().into_raw(), n.as_raw()) != 0 }
    }

    /// `isClassQuickConst? n` (compiled).
    fn is_class_quick_const(&self, n: &Name) -> MetaResult<LOption> {
        let r = self.run(|c, s, cc, cs| unsafe {
            for o in [c, s, cc, cs] {
                lean_inc(o);
            }
            l___private_Lean_Meta_Basic_0__Lean_Meta_isClassQuickConst_x3f___boxed(
                n.clone().into_raw(),
                c,
                s,
                cc,
                cs,
                lean_box(0),
            )
        })?;
        // `LOption`: `none` (0), `some a` (tag 1), `undef` (2).
        Ok(if r.is_scalar() {
            if r.unbox() == 0 {
                LOption::None
            } else {
                LOption::Undef
            }
        } else {
            LOption::Some(unsafe { r.field::<Name>(0) }.clone())
        })
    }

    /// `isClassQuick? type`.
    fn is_class_quick(&self, ty: &Expr) -> MetaResult<LOption> {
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
        }
    }

    /// `withNewLocalInstance className fvar k`.
    fn with_new_local_instance<T>(
        &self,
        class_name: Name,
        fvar: &Expr,
        k: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let decl = self.get_fvar_local_decl(fvar)?;
        if decl.is_implementation_detail() {
            return k(self.h());
        }
        let insts = self
            .local_instances()
            .clone()
            .push(LocalInstance::mk(class_name, fvar.clone()));
        let ctx = self.context().clone().with_local_instances(insts);
        self.with_context(&ctx, k)
    }

    /// `withNewLocalInstancesImp fvars i k`.
    fn with_new_local_instances<T>(
        &self,
        fvars: &[Expr],
        i: usize,
        k: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        if i >= fvars.len() {
            return k(self.h());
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

    /// `forallTelescopeReducingAuxAux reducing maxFVars? type k cleanupAnnotations
    /// whnfTypeIfReducing`.
    fn forall_telescope_aux_aux<T>(
        &self,
        reducing: bool,
        max_fvars: Option<usize>,
        ty: Expr,
        cleanup: bool,
        whnf_type_if_reducing: bool,
        k: impl FnOnce(MetaM<'_>, &[Expr], Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let t = Telescope {
            reducing,
            max_fvars,
            cleanup,
            whnf_type_if_reducing,
        };
        t.process(
            self.h(),
            self.lctx().clone(),
            Vec::new(),
            0,
            ty,
            Box::new(k),
        )
    }

    /// `forallTelescopeReducingAux type maxFVars? k cleanupAnnotations whnfType`.
    fn forall_telescope_reducing_aux<T>(
        &self,
        ty: Expr,
        max_fvars: Option<usize>,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(MetaM<'_>, &[Expr], Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        if max_fvars == Some(0) {
            let t = if whnf_type { self.whnf(ty)? } else { ty };
            return k(self.h(), &[], t);
        }
        let new_ty = self.whnf(ty.clone())?;
        if new_ty.is_forall() {
            self.forall_telescope_aux_aux(true, max_fvars, new_ty, cleanup, whnf_type, k)
        } else if whnf_type {
            k(self.h(), &[], new_ty)
        } else {
            k(self.h(), &[], ty)
        }
    }

    /// `forallTelescopeReducing type k (cleanupAnnotations) (whnfType)`.
    fn forall_telescope_reducing<T>(
        &self,
        ty: Expr,
        cleanup: bool,
        whnf_type: bool,
        k: impl FnOnce(MetaM<'_>, &[Expr], Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        self.forall_telescope_reducing_aux(ty, None, cleanup, whnf_type, k)
    }

    /// `forallTelescope type k (cleanupAnnotations)`.
    fn forall_telescope<T>(
        &self,
        ty: Expr,
        cleanup: bool,
        k: impl FnOnce(MetaM<'_>, &[Expr], Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        self.forall_telescope_aux_aux(false, None, ty, cleanup, false, k)
    }

    /// `isClassApp? type` (`type` in weak head normal form).
    fn is_class_app(&self, ty: &Expr) -> Option<Name> {
        match ty.get_app_fn().view() {
            ExprView::Const { decl_name, .. } if self.is_class_name(decl_name) => {
                Some(decl_name.clone())
            }
            _ => None,
        }
    }

    /// `isClassExpensive? type`.
    fn is_class_expensive(&self, ty: Expr) -> MetaResult<Option<Name>> {
        self.with_reducible(|m| {
            m.forall_telescope_reducing_aux(ty, None, false, true, |m, _, t| Ok(m.is_class_app(&t)))
        })
    }

    /// `isClassImp? type`.
    fn is_class_imp(&self, ty: Expr) -> MetaResult<Option<Name>> {
        match self.is_class_quick(&ty)? {
            LOption::None => Ok(None),
            LOption::Some(c) => Ok(Some(c)),
            LOption::Undef => self.is_class_expensive(ty),
        }
    }

    /// `isClass? type`: `none` also when the check throws (an ordinary exception).
    fn is_class(&self, ty: Expr) -> MetaResult<Option<Name>> {
        let r = self.is_class_imp(ty);
        self.h().core.try_catch(r, |_| Ok(None))
    }

    /// `withLocalDecl n bi type k` (a new free variable, a local instance when its type is a
    /// class).
    fn with_local_decl<T>(
        &self,
        n: Name,
        bi: BinderInfo,
        ty: Expr,
        k: impl FnOnce(MetaM<'_>, Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let fvar_id = self.mk_fresh_fvar_id();
        let lctx = mk_local_decl(self.lctx().clone(), fvar_id.clone(), n, ty.clone(), bi);
        let fvar = Expr::fvar(fvar_id);
        self.with_lctx(lctx, |m| match m.is_class(ty)? {
            Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone())),
            None => k(m, fvar),
        })
    }

    /// `withLetDecl n type val k nondep kind` (`withLetDeclImp`).
    fn with_let_decl<T>(
        &self,
        n: Name,
        ty: Expr,
        val: Expr,
        nondep: bool,
        kind: u8,
        k: impl FnOnce(MetaM<'_>, Expr) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let fvar_id = self.mk_fresh_fvar_id();
        let lctx: LocalContext = unsafe {
            own(l_Lean_LocalContext_mkLetDecl(
                self.lctx().clone().into_raw(),
                fvar_id.clone().into_raw(),
                n.into_raw(),
                ty.clone().into_raw(),
                val.into_raw(),
                nondep as u8,
                kind,
            ))
        };
        let fvar = Expr::fvar(fvar_id);
        self.with_lctx(lctx, |m| match m.is_class(ty)? {
            Some(c) => m.with_new_local_instance(c, &fvar, |m| k(m, fvar.clone())),
            None => k(m, fvar),
        })
    }

    /// `withLocalInstances decls k` (`withLocalInstancesImp`): the class-typed declarations of
    /// `decls` that are not implementation details and not local instances yet become local
    /// instances.
    fn with_local_instances<T>(
        &self,
        decls: &[LocalDecl],
        k: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let mut insts = self.local_instances().clone();
        let size = insts.len();
        for decl in decls {
            if decl.is_implementation_detail() {
                continue;
            }
            if let Some(class_name) = self.is_class(decl.type_().clone())? {
                let id = local_decl_fvar_id(decl);
                let present = (0..insts.len()).any(|i| match insts.get(i).unwrap().fvar().view() {
                    ExprView::Fvar { fvar_id } => unsafe {
                        lean_name_eq(fvar_id.as_raw(), id.as_raw()) != 0
                    },
                    _ => panic!("fvarId!: free variable expected"),
                });
                if !present {
                    insts = insts.push(LocalInstance::mk(class_name, Expr::fvar(id)));
                }
            }
        }
        if insts.len() == size {
            return k(self.h());
        }
        let ctx = self.context().clone().with_local_instances(insts);
        self.with_context(&ctx, k)
    }

    /// `withExistingLocalDecls decls k` (`withExistingLocalDeclsImp`): `decls` (with valid free
    /// variable ids) added to the local context, and their local instances registered.
    fn with_existing_local_decls<T>(
        &self,
        decls: &[LocalDecl],
        k: impl FnOnce(MetaM<'_>) -> MetaResult<T>,
    ) -> MetaResult<T> {
        let mut lctx = self.lctx().clone();
        for decl in decls {
            lctx = unsafe {
                own(l_Lean_LocalContext_addDecl(
                    lctx.into_raw(),
                    decl.clone().into_raw(),
                ))
            };
        }
        self.with_lctx(lctx, |m| m.with_local_instances(decls, k))
    }
}

impl<'a> MetaOps<'a> for MetaM<'a> {
    fn h(&self) -> MetaM<'a> {
        *self
    }
}

fn empty_mctx() -> MetavarContext {
    unsafe {
        lean_inc(lean_box(0));
        own(lean_box(0))
    }
}

/// `TransparencyMode.reducible`.
pub const TRANSPARENCY_REDUCIBLE: u8 = 2;

/// `e.instantiateRevRange begin end subst`.
pub fn instantiate_rev_range(e: &Expr, begin: usize, end: usize, subst: &Array<Expr>) -> Expr {
    unsafe {
        own(lean_expr_instantiate_rev_range(
            e.as_raw(),
            lean_box(begin),
            lean_box(end),
            subst.as_raw(),
        ))
    }
}

/// `e.cleanupAnnotations`.
pub fn cleanup_annotations(e: Expr) -> Expr {
    unsafe { own(l_Lean_Expr_cleanupAnnotations(e.into_raw())) }
}

// ---------------------------------------------------------------------------------------------
// Local instances and telescopes (`withNewLocalInstances`, `forallTelescopeReducing`,
// `isClass?`, the mutual block of `Lean/Meta/Basic.lean`).

unsafe extern "C" {
    fn l___private_Lean_Meta_Basic_0__Lean_Meta_isClassQuickConst_x3f___boxed(
        n: O,
        ctx: O,
        st: O,
        cctx: O,
        cst: O,
        w: O,
    ) -> O;
}

/// `LOption Name`: `none`, `undef`, or `some c`.
pub enum LOption {
    None,
    Undef,
    Some(Name),
}

/// An `Array Expr` of `xs`.
pub fn expr_array(xs: &[Expr]) -> Array<Expr> {
    let mut a = Array::empty();
    for x in xs {
        a = a.push(x.clone());
    }
    a
}

/// The parameters of `forallTelescopeReducingAuxAux`.
struct Telescope {
    reducing: bool,
    max_fvars: Option<usize>,
    cleanup: bool,
    whnf_type_if_reducing: bool,
}

type TelescopeK<'a, T> = Box<dyn FnOnce(MetaM<'_>, &[Expr], Expr) -> MetaResult<T> + 'a>;

impl Telescope {
    fn lt_max(&self, n: usize) -> bool {
        self.max_fvars.is_none_or(|m| n < m)
    }

    /// `process lctx fvars j type`: the telescope's binders become free variables in `lctx`; a
    /// type that reduces to another telescope continues inside the local instances added so far.
    fn process<T>(
        &self,
        m: MetaM<'_>,
        mut lctx: LocalContext,
        mut fvars: Vec<Expr>,
        j: usize,
        mut ty: Expr,
        k: TelescopeK<'_, T>,
    ) -> MetaResult<T> {
        loop {
            if let ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } = ty.view()
            {
                if self.lt_max(fvars.len()) {
                    let subst = expr_array(&fvars);
                    let d = instantiate_rev_range(binder_type, j, fvars.len(), &subst);
                    let d = if self.cleanup {
                        cleanup_annotations(d)
                    } else {
                        d
                    };
                    let fvar_id = m.mk_fresh_fvar_id();
                    lctx =
                        mk_local_decl(lctx, fvar_id.clone(), binder_name.clone(), d, binder_info);
                    fvars.push(Expr::fvar(fvar_id));
                    let b = body.clone();
                    ty = b;
                    continue;
                }
                let subst = expr_array(&fvars);
                let ty = instantiate_rev_range(&ty, j, fvars.len(), &subst);
                return m.with_lctx(lctx, |m| {
                    m.with_new_local_instances(&fvars, j, |m| k(m, &fvars, ty))
                });
            }
            let subst = expr_array(&fvars);
            let ty = instantiate_rev_range(&ty, j, fvars.len(), &subst);
            return m.with_lctx(lctx.clone(), |m| {
                m.with_new_local_instances(&fvars, j, |m| {
                    if self.reducing && self.lt_max(fvars.len()) {
                        let new_ty = m.whnf(ty.clone())?;
                        if new_ty.is_forall() {
                            let n = fvars.len();
                            return self.process(m, lctx, fvars.clone(), n, new_ty, k);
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

/// `decl.fvarId`.
pub fn local_decl_fvar_id(decl: &LocalDecl) -> FVarId {
    match decl.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            fvar_id.clone()
        }
    }
}
