//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/SimpM.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the structural simplifier's monad (lean-types' `SimpM`
//! handle), its results, methods, configuration and caches, and the inner layers' context changes its ports
//! need (`withIncRecDepth`, a new local context).
//!
//! `SimpM.run`, `SimpM.run'` and `Sym.simp` run a Rust `SimpM` computation from `SymM`.
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::lean::meta::sym::simp::simp_m::{Config, Methods, Result as SResult, ResultView};
use lean_types::monad::{CoreM, MetaM, SimpM, SymM};
use lean_types::prelude::*;

pub type Res<T> = Result<T, Exception>;

/// The `SymM` layer of a `SimpM` handle.
pub fn sym<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut()
}

/// The `MetaM` layer of a `SimpM` handle.
pub fn meta<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut MetaM<'a> {
    sym(d).inner_mut()
}

/// The `CoreM` layer of a `SimpM` handle.
pub fn core<'b, 'a>(d: &'b mut SimpM<'a>) -> &'b mut CoreM<'a> {
    meta(d).inner_mut()
}

/// Runs `k` with the `MetaM` context replaced by `ctx` (`withTheReader Meta.Context`), the
/// other layers unchanged.
pub fn with_meta_ctx<R>(
    d: &mut SimpM<'_>,
    ctx: &MetaContext,
    k: impl FnOnce(&mut SimpM<'_>) -> R,
) -> R {
    let mut d2 = d.map_inner(|l| l.map_inner(|s| s.map_inner(|m| m.rebind(ctx))));
    k(&mut d2)
}

/// Runs `k` with the `CoreM` context replaced by `ctx` (`withTheReader Core.Context`).
pub fn with_core_ctx<R>(
    d: &mut SimpM<'_>,
    ctx: &lean_types::lean::core_m::Context,
    k: impl FnOnce(&mut SimpM<'_>) -> R,
) -> R {
    let mut d2 = d.map_inner(|l| l.map_inner(|s| s.map_inner(|m| m.map_inner(|c| c.rebind(ctx)))));
    k(&mut d2)
}

/// `withIncRecDepth x`: the maximal recursion depth error at the current reference when the
/// depth is at a nonzero maximum, otherwise `x` one level deeper.
pub fn with_inc_rec_depth<R>(
    d: &mut SimpM<'_>,
    x: impl FnOnce(&mut SimpM<'_>) -> Res<R>,
) -> Res<R> {
    let ctx = core(d).ctx();
    let curr = ctx.curr_rec_depth().clone();
    let max = ctx.to_cold().max_rec_depth();
    if !max.is_zero() && curr == *max {
        return Err(crate::core::rt::core_m::max_rec_depth_error(
            ctx.r#ref().clone(),
        ));
    }
    let deeper = ctx
        .clone()
        .with_curr_rec_depth(curr.add(&lean_obj::Nat::small(1)));
    with_core_ctx(d, &deeper, x)
}

/// `throwError msg` in `SimpM`.
pub fn throw_error<T>(d: &mut SimpM<'_>, msg: MessageData) -> Res<T> {
    let r = core(d).ref_();
    let msg = meta(d).add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `getMethods`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.getMethods", boxed)]
pub fn get_methods(d: &mut SimpM<'_>) -> Res<Methods> {
    Ok(d.ctx().clone())
}

/// `getConfig`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.getConfig", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn get_config(d: &mut SimpM<'_>) -> Res<Config> {
    Ok(d.inner().ctx().config().clone())
}

/// A `Simproc` (a Lean closure `Expr → SimpM Result`) applied to `e`.
pub fn call_simproc(d: &mut SimpM<'_>, f: &lean_obj::Obj, e: Expr) -> Res<SResult> {
    match Closure::from_obj(f.clone()).call(d, vec![e.into_obj()]) {
        Ok(r) => Ok(SResult::from_obj(r)),
        Err(ex) => Err(Exception::from_obj(ex)),
    }
}

/// `pre e`: the `pre` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.pre", boxed)]
pub fn pre(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let f = d.ctx().pre().clone();
    call_simproc(d, &f, e)
}

/// `post e`: the `post` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.post", boxed)]
pub fn post(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let f = d.ctx().post().clone();
    call_simproc(d, &f, e)
}

/// `simp e` (the forward declaration `lean_sym_simp`): `simpImpl`.
pub fn simp(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    crate::sym::simp::main::simp_impl(d, e)
}

/// `panic! msg` at a `SimpM` type: Lean's panic message, then `SimpM`'s `default`
/// (`throwError "<default>"`).
pub fn panic_default<T>(d: &mut SimpM<'_>, msg: &str) -> Res<T> {
    crate::sym::sym_m::lean_panic(msg);
    throw_error(d, crate::m!("<default>"))
}

/// `withNewFVar fvar type k` (private in `Lean/Meta/Basic.lean`) on the extended context `d`:
/// `k` with `fvar` as a new local instance when its type is a class.
fn with_new_fvar<R>(
    d: &mut SimpM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::{LocalDeclExt, MetaOps};
    let fvar = Expr::fvar(fvar_id.clone());
    // `withLocalDeclS`' continuation: the variable registered in the share set.
    let run = |d: &mut SimpM<'_>| -> Res<R> {
        let x = crate::sym::alpha_share_builder::mk_fvar_s(sym(d), fvar_id)?;
        k(d, x)
    };
    match meta(d).is_class(ty)? {
        None => run(d),
        Some(class_name) => {
            let decl = meta(d).get_fvar_local_decl(&fvar)?;
            if decl.is_implementation_detail() {
                return run(d);
            }
            let m = meta(d);
            let insts = m.local_instances().clone().push(
                lean_types::lean::metavar_context::LocalInstance::mk(class_name, fvar.clone()),
            );
            let ctx = m.ctx().clone().with_local_instances(insts);
            with_meta_ctx(d, &ctx, run)
        }
    }
}

/// `withLocalDeclS n bi type k` (`Sym.withLocalDeclS`, `withLocalDecl`'s variable added to
/// the share set) in `SimpM`.
pub fn with_local_decl_s<R>(
    d: &mut SimpM<'_>,
    n: lean_types::init::prelude::Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let m = meta(d);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = crate::data::vocab::local_context::mk_local_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        lean_types::lean::expr::BinderInfo::from_repr(bi as u8),
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    with_meta_ctx(d, &ctx, |d| with_new_fvar(d, fvar_id, ty, k))
}

/// `withLetDeclS n type val k nondep` (`Sym.withLetDeclS`) in `SimpM`.
pub fn with_let_decl_s<R>(
    d: &mut SimpM<'_>,
    n: lean_types::init::prelude::Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    k: impl FnOnce(&mut SimpM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    let m = meta(d);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = crate::data::vocab::local_context::mk_let_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        lean_types::lean::local_context::LocalDeclKind::from_repr(0),
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    with_meta_ctx(d, &ctx, |d| with_new_fvar(d, fvar_id, ty, k))
}

/// `Simp.Cache`: results by the address of the simplified term.
pub type Cache = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
    lean_types::lean::meta::sym::expr_ptr::ExprPtr,
    SResult,
>;

/// `mkRflResult done contextDependent`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkRflResult", boxed)]
pub fn mk_rfl_result(done: bool, context_dependent: bool) -> SResult {
    SResult::rfl(done, context_dependent)
}

/// `mkRflResultCD contextDependent`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkRflResultCD", boxed)]
pub fn mk_rfl_result_cd(context_dependent: bool) -> SResult {
    SResult::rfl(false, context_dependent)
}

/// `r.isContextDependent`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.isContextDependent", boxed)]
pub fn result_is_context_dependent(r: &SResult) -> bool {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        }
        | ResultView::Step {
            context_dependent, ..
        } => context_dependent,
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `r.withContextDependent`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.withContextDependent")]
pub fn result_with_context_dependent(r: SResult) -> SResult {
    match r.view() {
        ResultView::Rfl { done, .. } => SResult::rfl(done, true),
        ResultView::Step {
            e_prime,
            proof,
            done,
            ..
        } => SResult::step(e_prime.clone(), proof.clone(), done, true),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `withoutModifyingCache k`: both caches and the funext cache restored after `k`.
pub fn without_modifying_cache<R>(
    d: &mut SimpM<'_>,
    k: impl FnOnce(&mut SimpM<'_>) -> Res<R>,
) -> Res<R> {
    let (p, t, f) = d.inner().with_state(|st| {
        (
            st.persistent_cache().clone(),
            st.transient_cache().clone(),
            st.funext().clone(),
        )
    });
    let r = k(d);
    d.inner_mut().state().update(|st| {
        st.with_persistent_cache(p)
            .with_transient_cache(t)
            .with_funext(f)
    });
    r
}

/// `withFreshTransientCache k`: the transient and funext caches restored after `k`.
pub fn with_fresh_transient_cache<R>(
    d: &mut SimpM<'_>,
    k: impl FnOnce(&mut SimpM<'_>) -> Res<R>,
) -> Res<R> {
    let (t, f) = d
        .inner()
        .with_state(|st| (st.transient_cache().clone(), st.funext().clone()));
    let r = k(d);
    d.inner_mut()
        .state()
        .update(|st| st.with_transient_cache(t).with_funext(f));
    r
}

/// `mkConst n us`.
pub fn mk_const(
    n: &lean_types::init::prelude::Name,
    us: Vec<lean_types::lean::level::Level>,
) -> Expr {
    let mut l = lean_types::List::nil();
    for u in us.into_iter().rev() {
        l = lean_types::List::cons(u, l);
    }
    Expr::r#const(n.clone(), l)
}

/// `mkAppN f args`.
pub fn mk_app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `withNewLocalInstancesImp fvars i k` (private in `Lean/Meta/Basic.lean`) in `SimpM`: `k`
/// with the class-typed `fvars[i:]` as new local instances.
pub fn with_new_local_instances<R>(
    d: &mut SimpM<'_>,
    fvars: &[Expr],
    i: usize,
    k: impl FnOnce(&mut SimpM<'_>) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::{LocalDeclExt, MetaOps};
    if i >= fvars.len() {
        return k(d);
    }
    let fvar = &fvars[i];
    let decl = meta(d).get_fvar_local_decl(fvar)?;
    let class = match meta(d).is_class_quick(decl.type_())? {
        crate::meta::basic::LOption::None => None,
        crate::meta::basic::LOption::Undef => meta(d).is_class_expensive(decl.type_().clone())?,
        crate::meta::basic::LOption::Some(c) => Some(c),
    };
    match class {
        None => with_new_local_instances(d, fvars, i + 1, k),
        Some(c) => {
            // `withNewLocalInstance c fvar`.
            let decl = meta(d).get_fvar_local_decl(fvar)?;
            if decl.is_implementation_detail() {
                return with_new_local_instances(d, fvars, i + 1, k);
            }
            let m = meta(d);
            let insts = m.local_instances().clone().push(
                lean_types::lean::metavar_context::LocalInstance::mk(c, fvar.clone()),
            );
            let ctx = m.ctx().clone().with_local_instances(insts);
            with_meta_ctx(d, &ctx, |d| with_new_local_instances(d, fvars, i + 1, k))
        }
    }
}

/// `lambdaTelescope e k` in `SimpM`: `k` on the free variables of `e`'s leading lambdas and
/// its instantiated body, in the extended local context.
pub fn lambda_telescope<R>(
    d: &mut SimpM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut SimpM<'_>, Vec<Expr>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::ExprView;
    let m = meta(d);
    let mut lctx = m.lctx().clone();
    let mut fvars: Vec<Expr> = Vec::new();
    let mut cur = e.clone();
    while let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = cur.view()
    {
        let dom = slean_leanobj::instantiate::instantiate_rev(
            binder_type,
            &lean_obj::LArray::from_vec(fvars.clone()),
        );
        let fvar_id = m.mk_fresh_fvar_id();
        lctx = crate::data::vocab::local_context::mk_local_decl(
            lctx,
            fvar_id.clone(),
            binder_name.clone(),
            dom,
            lean_types::lean::expr::BinderInfo::from_repr(binder_info as u8),
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        );
        fvars.push(Expr::fvar(fvar_id));
        let b = body.clone();
        cur = b;
    }
    let body = slean_leanobj::instantiate::instantiate_rev(
        &cur,
        &lean_obj::LArray::from_vec(fvars.clone()),
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    with_meta_ctx(d, &ctx, |d| {
        with_new_local_instances(d, &fvars.clone(), 0, |d| k(d, fvars, body))
    })
}

/// `forallBoundedTelescope type (some maxFVars) k` in `SimpM` (`forallTelescopeReducingAux`,
/// reducing, without annotation cleanup): `k` on the free variables of at most `max_fvars`
/// leading binders of `type`, put in weak head normal form where they are not syntactic, and
/// the instantiated rest, in the extended local context.
pub fn forall_bounded_telescope<R>(
    d: &mut SimpM<'_>,
    ty: Expr,
    max_fvars: usize,
    k: impl FnOnce(&mut SimpM<'_>, Vec<Expr>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::ExprView;
    if max_fvars == 0 {
        return k(d, Vec::new(), ty);
    }
    let new_ty = meta(d).whnf(ty.clone())?;
    if !matches!(new_ty.view(), ExprView::ForallE { .. }) {
        return k(d, Vec::new(), ty);
    }
    let lctx = meta(d).lctx().clone();
    forall_bounded_telescope_process(d, max_fvars, lctx, Vec::new(), 0, new_ty, k)
}

/// `forallTelescopeReducingAuxAux.process lctx fvars j type` for [`forall_bounded_telescope`].
fn forall_bounded_telescope_process<R>(
    d: &mut SimpM<'_>,
    max_fvars: usize,
    mut lctx: lean_types::lean::local_context::LocalContext,
    mut fvars: Vec<Expr>,
    j: usize,
    mut ty: Expr,
    k: impl FnOnce(&mut SimpM<'_>, Vec<Expr>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::expr::ExprView;
    loop {
        if let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = ty.view()
        {
            if fvars.len() < max_fvars {
                let dom = crate::meta::imports::instantiate_rev_range_slice(
                    binder_type,
                    j,
                    fvars.len(),
                    &fvars,
                );
                let fvar_id = meta(d).mk_fresh_fvar_id();
                lctx = crate::data::vocab::local_context::mk_local_decl(
                    lctx,
                    fvar_id.clone(),
                    binder_name.clone(),
                    dom,
                    lean_types::lean::expr::BinderInfo::from_repr(binder_info as u8),
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                );
                fvars.push(Expr::fvar(fvar_id));
                let b = body.clone();
                ty = b;
                continue;
            }
            let ty = crate::meta::imports::instantiate_rev_range_slice(&ty, j, fvars.len(), &fvars);
            let ctx = meta(d).ctx().clone().with_lctx(lctx);
            let fv = fvars.clone();
            return with_meta_ctx(d, &ctx, move |d| {
                with_new_local_instances(d, &fv, j, move |d| k(d, fvars, ty))
            });
        }
        let ty = crate::meta::imports::instantiate_rev_range_slice(&ty, j, fvars.len(), &fvars);
        let ctx = meta(d).ctx().clone().with_lctx(lctx.clone());
        let fv = fvars.clone();
        return with_meta_ctx(d, &ctx, move |d| {
            with_new_local_instances(d, &fv, j, move |d| {
                if fvars.len() < max_fvars {
                    let new_ty = meta(d).whnf(ty.clone())?;
                    if matches!(new_ty.view(), ExprView::ForallE { .. }) {
                        let n = fvars.len();
                        return forall_bounded_telescope_process(
                            d, max_fvars, lctx, fvars, n, new_ty, k,
                        );
                    }
                }
                k(d, fvars, ty)
            })
        });
    }
}

/// `getMethods._redArg methodsRef`: the compiler's reduced form of [`get_methods`] (the
/// methods reference is the methods).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.getMethods._redArg", world, boxed)]
pub fn get_methods_red_arg(methods_ref: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(methods_ref.clone()))
}

// ----- `MethodsRef` (`MethodsRefPointed`, `Methods.toMethodsRef`, `MethodsRef.toMethods`):
// a `Methods` behind an opaque type, converted by `unsafeCast` both ways.

/// `MethodsRefPointed` (private): the opaque type's witness, `box 0` as compiled.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.SimpM.0.Lean.Meta.Sym.Simp.MethodsRefPointed",
    module = "Lean.Meta.Sym.Simp.SimpM"
)]
pub fn methods_ref_pointed() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Methods.toMethodsRefImpl m` (`Methods.toMethodsRef`'s implementation): `unsafeCast m`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Methods.toMethodsRefImpl", boxed)]
pub fn methods_to_methods_ref_impl(m: &Methods) -> lean_obj::Obj {
    m.clone().into_obj()
}

/// `MethodsRef.toMethodsImpl m` (`MethodsRef.toMethods`'s implementation): `unsafeCast m`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.MethodsRef.toMethodsImpl", boxed)]
pub fn methods_ref_to_methods_impl(m: &lean_obj::Obj) -> Methods {
    Methods::from_obj(m.clone())
}

// ----- `SimpM.run`, `SimpM.run'` and `Sym.simp`: a `SimpM` computation run from `SymM`.

/// The empty `PHashMap` (`{}`) of a cache field.
fn empty_cache() -> lean_obj::Obj {
    use slean_rt::containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        Expr,
    >::empty()
    .into_obj()
}

/// `SimpM.run x methods config s`: `x` over `methods`, `config` and the size of the current local
/// context, from the state `s` (its transient cache emptied and its step count reset); `x`'s
/// result and the final state.
pub fn simp_m_run<R>(
    s: &mut SymM<'_>,
    methods: &Methods,
    config: Config,
    st: lean_types::lean::meta::sym::simp::simp_m::State,
    f: impl for<'b> FnOnce(&mut SimpM<'b>) -> Res<R>,
) -> Res<(R, lean_types::lean::meta::sym::simp::simp_m::State)> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    use lean_types::lean::local_context::LocalContextApi as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::meta::sym::simp::simp_m::{Context, ContextApi, StateApi};
    let initial_lctx_size = s.inner().ctx().lctx().decls().size().clone();
    let ctx = Context::mk(config, initial_lctx_size, lean_obj::Nat::small(0));
    let st = st
        .with_transient_cache(empty_cache())
        .with_num_steps(lean_obj::Nat::small(0));
    let (r, st) = lean_obj::monad::Layer::run(&ctx, st, s.reborrow(), |l| {
        let mut d = lean_obj::monad::ReaderLayer::new(methods, l.reborrow());
        f(&mut d)
    });
    r.map(|r| (r, st))
}

/// `SimpM.run' x methods config`: `x` from the empty state, its result.
pub fn simp_m_run_prime<R>(
    s: &mut SymM<'_>,
    methods: &Methods,
    config: Config,
    f: impl for<'b> FnOnce(&mut SimpM<'b>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::sym::simp::simp_m::{State, StateApi};
    let st = State::mk(
        lean_obj::Nat::small(0),
        empty_cache(),
        empty_cache(),
        empty_cache(),
    );
    simp_m_run(s, methods, config, st, f).map(|(r, _)| r)
}

/// `Sym.simp e methods config`: `e` simplified in a fresh `SimpM` run.
pub fn sym_simp(s: &mut SymM<'_>, e: Expr, methods: &Methods, config: Config) -> Res<SResult> {
    simp_m_run_prime(s, methods, config, |d| {
        crate::sym::simp::main::simp_impl(d, e)
    })
}

/// `SimpM.run x methods config s` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.SimpM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_simp_m_run(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    methods: Methods,
    config: Config,
    st: lean_types::lean::meta::sym::simp::simp_m::State,
) -> Res<lean_types::Prod<lean_obj::Obj, lean_types::lean::meta::sym::simp::simp_m::State>> {
    let x = Closure::from_obj(x);
    let (r, st) = simp_m_run(s, &methods, config, st, |d| {
        x.call(d, Vec::new()).map_err(Exception::from_obj)
    })?;
    Ok(lean_types::Prod::new(r, st))
}

/// `SimpM.run' x methods config` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.SimpM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_simp_m_run_prime(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    methods: Methods,
    config: Config,
) -> Res<lean_obj::Obj> {
    let x = Closure::from_obj(x);
    simp_m_run_prime(s, &methods, config, |d| {
        x.call(d, Vec::new()).map_err(Exception::from_obj)
    })
}

/// `Sym.simp e methods config`.
#[lean_obj::lean_export("Lean.Meta.Sym.simp", boxed)]
pub fn entry_sym_simp(s: &mut SymM<'_>, e: Expr, methods: Methods, config: Config) -> Res<SResult> {
    sym_simp(s, e, &methods, config)
}

/// `withoutModifyingCache k` for a compiled `k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.withoutModifyingCache", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_without_modifying_cache(d: &mut SimpM<'_>, k: lean_obj::Obj) -> Res<lean_obj::Obj> {
    let k: lean_obj::closure::Closure = lean_obj::Value::from_obj(k);
    without_modifying_cache(d, |d| k.call(d, Vec::new()).map_err(Exception::from_obj))
}

/// `withFreshTransientCache k` for a compiled `k`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.withFreshTransientCache", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_with_fresh_transient_cache(d: &mut SimpM<'_>, k: lean_obj::Obj) -> Res<lean_obj::Obj> {
    let k: lean_obj::closure::Closure = lean_obj::Value::from_obj(k);
    with_fresh_transient_cache(d, |d| k.call(d, Vec::new()).map_err(Exception::from_obj))
}

/// `instance : Inhabited (SimpM α) where default := throwError "<default>"`
/// (`Lean/Meta/Sym/Simp/SimpM.lean`), its `_redArg` (the type erased): the action that throws it.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.instInhabitedSimpM._redArg", world, boxed)]
pub fn inst_inhabited_simp_m_red_arg() -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::SimpFamily>(vec![], 0, |d, _, _| {
        crate::sym::sym_m::throw_error::<lean_obj::Obj>(
            d.inner_mut().inner_mut(),
            crate::data::vocab::message::message_of_format(<lean_types::init::data::format::basic::Format as lean_types::init::data::format::basic::FormatApi>::text(lean_obj::LString::new(
                "<default>",
            ))),
        )
        .map_err(lean_obj::Value::into_obj)
    })
    .into_obj()
}

/// `instInhabitedSimpM α`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.instInhabitedSimpM", erased = [0])]
pub fn inst_inhabited_simp_m() -> lean_obj::Obj {
    inst_inhabited_simp_m_red_arg()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_sym_simp_instinhabitedmethods_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_instInhabitedMethods_default___lam__0___boxed" / 11;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Simp.instInhabitedMethods", module = "Lean.Meta.Sym.Simp.SimpM")] pub c_l_lean_meta_sym_simp_instinhabitedmethods "Lean.Meta.Sym.Simp.instInhabitedMethods" = { c_l_lean_meta_sym_simp_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.Simp.instInhabitedMethods.default", module = "Lean.Meta.Sym.Simp.SimpM")] pub c_l_lean_meta_sym_simp_instinhabitedmethods_default "Lean.Meta.Sym.Simp.instInhabitedMethods.default" = {
        let v1126_x_1 = obj(p_l_lean_meta_sym_simp_instinhabitedmethods_default_lam_0_boxed_0());
        ctor(0, [v1126_x_1.clone(), v1126_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "simp_m/derived.rs"]
pub mod derived;
