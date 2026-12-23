//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/DSimpM.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the definitional simplifier's monad (lean-types' `DSimpM`
//! handle), its methods and configuration, and the inner layers' context changes its ports
//! need (`withIncRecDepth`, a new local context).
//!
//! `DSimpM.run`, `DSimpM.run'` and `Sym.dsimp` run a Rust `DSimpM` computation from `SymM`.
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
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Config, Methods, Result as DResult};
use lean_types::monad::{CoreM, DSimpM, MetaM, SymM};
use lean_types::prelude::*;

pub type Res<T> = Result<T, Exception>;

/// The `SymM` layer of a `DSimpM` handle.
pub fn sym<'b, 'a>(d: &'b mut DSimpM<'a>) -> &'b mut SymM<'a> {
    d.inner_mut().inner_mut()
}

/// The `MetaM` layer of a `DSimpM` handle.
pub fn meta<'b, 'a>(d: &'b mut DSimpM<'a>) -> &'b mut MetaM<'a> {
    sym(d).inner_mut()
}

/// The `CoreM` layer of a `DSimpM` handle.
pub fn core<'b, 'a>(d: &'b mut DSimpM<'a>) -> &'b mut CoreM<'a> {
    meta(d).inner_mut()
}

/// Runs `k` with the `MetaM` context replaced by `ctx` (`withTheReader Meta.Context`), the
/// other layers unchanged.
pub fn with_meta_ctx<R>(
    d: &mut DSimpM<'_>,
    ctx: &MetaContext,
    k: impl FnOnce(&mut DSimpM<'_>) -> R,
) -> R {
    let mut d2 = d.map_inner(|l| l.map_inner(|s| s.map_inner(|m| m.rebind(ctx))));
    k(&mut d2)
}

/// Runs `k` with the `CoreM` context replaced by `ctx` (`withTheReader Core.Context`).
pub fn with_core_ctx<R>(
    d: &mut DSimpM<'_>,
    ctx: &lean_types::lean::core_m::Context,
    k: impl FnOnce(&mut DSimpM<'_>) -> R,
) -> R {
    let mut d2 = d.map_inner(|l| l.map_inner(|s| s.map_inner(|m| m.map_inner(|c| c.rebind(ctx)))));
    k(&mut d2)
}

/// `withIncRecDepth x`: the maximal recursion depth error at the current reference when the
/// depth is at a nonzero maximum, otherwise `x` one level deeper.
pub fn with_inc_rec_depth<R>(
    d: &mut DSimpM<'_>,
    x: impl FnOnce(&mut DSimpM<'_>) -> Res<R>,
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

/// `throwError msg` in `DSimpM`.
pub fn throw_error<T>(d: &mut DSimpM<'_>, msg: MessageData) -> Res<T> {
    let r = core(d).ref_();
    let msg = meta(d).add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `getMethods`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.getMethods", boxed)]
pub fn get_methods(d: &mut DSimpM<'_>) -> Res<Methods> {
    Ok(d.ctx().clone())
}

/// `getConfig`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.getConfig", boxed)]
pub fn get_config(d: &mut DSimpM<'_>) -> Res<Config> {
    Ok(d.inner().ctx().config().clone())
}

/// A `DSimproc` (a Lean closure `Expr → DSimpM Result`) applied to `e`.
pub fn call_dsimproc(d: &mut DSimpM<'_>, f: &lean_obj::Obj, e: Expr) -> Res<DResult> {
    match Closure::from_obj(f.clone()).into_call(d, vec![e.into_obj()]) {
        Ok(r) => Ok(DResult::from_obj(r)),
        Err(ex) => Err(Exception::from_obj(ex)),
    }
}

/// `pre e`: the `pre` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.pre", boxed)]
pub fn pre(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let f = d.ctx().pre().clone();
    call_dsimproc(d, &f, e)
}

/// `post e`: the `post` method on `e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.post", boxed)]
pub fn post(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let f = d.ctx().post().clone();
    call_dsimproc(d, &f, e)
}

/// `dsimp e` (the forward declaration `lean_sym_dsimp`): `dsimpImpl`.
pub fn dsimp(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    crate::sym::d_simp::main::dsimp_impl(d, e)
}

/// `panic! msg` at a `DSimpM` type: Lean's panic message, then `DSimpM`'s `default`
/// (`throwError "<default>"`).
pub fn panic_default<T>(d: &mut DSimpM<'_>, msg: &str) -> Res<T> {
    crate::sym::sym_m::lean_panic(msg);
    throw_error(d, crate::m!("<default>"))
}

/// `withNewFVar fvar type k` (private in `Lean/Meta/Basic.lean`) on the extended context `d`:
/// `k` with `fvar` as a new local instance when its type is a class.
fn with_new_fvar<R>(
    d: &mut DSimpM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    ty: Expr,
    k: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use crate::meta::basic::{LocalDeclExt, MetaOps};
    let fvar = Expr::fvar(fvar_id.clone());
    // `withLocalDeclS`' continuation: the variable registered in the share set.
    let run = |d: &mut DSimpM<'_>| -> Res<R> {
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
/// the share set) in `DSimpM`.
pub fn with_local_decl_s<R>(
    d: &mut DSimpM<'_>,
    n: lean_types::init::prelude::Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: Expr,
    k: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<R>,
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

/// `withLetDeclS n type val k nondep` (`Sym.withLetDeclS`) in `DSimpM`.
pub fn with_let_decl_s<R>(
    d: &mut DSimpM<'_>,
    n: lean_types::init::prelude::Name,
    ty: Expr,
    val: Expr,
    nondep: bool,
    k: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<R>,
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

/// `getConfig._redArg ctx`: the compiler's reduced form of [`get_config`] (only the
/// `DSimpM` context is read).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.getConfig._redArg", world, boxed)]
pub fn get_config_red_arg(ctx: &lean_obj::Obj) -> lean_obj::Obj {
    // `Context` has one field, so the context is its `Config`.
    lean_obj::closure::est_out(Ok(ctx.clone()))
}

/// `getMethods._redArg methodsRef`: the compiler's reduced form of [`get_methods`] (the
/// methods reference is the methods).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.getMethods._redArg", world, boxed)]
pub fn get_methods_red_arg(methods_ref: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(methods_ref.clone()))
}

// ----- `MethodsRef` (`MethodsRefPointed`, `Methods.toMethodsRef`, `MethodsRef.toMethods`):
// a `Methods` behind an opaque type, converted by `unsafeCast` both ways.

/// `MethodsRefPointed` (private): the opaque type's witness, `box 0` as compiled.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.DSimpM.0.Lean.Meta.Sym.DSimp.MethodsRefPointed",
    module = "Lean.Meta.Sym.DSimp.DSimpM"
)]
pub fn methods_ref_pointed() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Methods.toMethodsRefImpl m` (`Methods.toMethodsRef`'s implementation): `unsafeCast m`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Methods.toMethodsRefImpl", boxed)]
pub fn methods_to_methods_ref_impl(m: &Methods) -> lean_obj::Obj {
    m.clone().into_obj()
}

/// `MethodsRef.toMethodsImpl m` (`MethodsRef.toMethods`'s implementation): `unsafeCast m`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.MethodsRef.toMethodsImpl", boxed)]
pub fn methods_ref_to_methods_impl(m: &lean_obj::Obj) -> Methods {
    Methods::from_obj(m.clone())
}

// ----- `DSimpM.run`, `DSimpM.run'` and `Sym.dsimp`: a `DSimpM` computation run from `SymM`.

/// The empty `PHashMap` (`{}`) of the cache.
fn empty_cache() -> lean_obj::Obj {
    use slean_rt::containers::PersistentHashMapExt;
    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
        lean_types::lean::meta::sym::expr_ptr::ExprPtr,
        Expr,
    >::empty()
    .into_obj()
}

/// `DSimpM.run x methods config s`: `x` over `methods` and `config`, from the state `s` (its step
/// count reset); `x`'s result and the final state.
pub fn d_simp_m_run<R>(
    s: &mut SymM<'_>,
    methods: &Methods,
    config: Config,
    st: lean_types::lean::meta::sym::d_simp::d_simp_m::State,
    f: impl for<'b> FnOnce(&mut DSimpM<'b>) -> Res<R>,
) -> Res<(R, lean_types::lean::meta::sym::d_simp::d_simp_m::State)> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{Context, ContextApi, StateApi};
    let ctx = Context::mk(config);
    let st = st.with_num_steps(lean_obj::Nat::small(0));
    // v4.37 also resets `transientCache` (spec 036 FR4).
    let st = st.with_transient_cache(empty_cache());
    let (r, st) = lean_obj::monad::Layer::run(&ctx, st, s.reborrow(), |l| {
        let mut d = lean_obj::monad::ReaderLayer::new(methods, l.reborrow());
        f(&mut d)
    });
    r.map(|r| (r, st))
}

/// `DSimpM.run' x methods config`: `x` from the empty state, its result.
pub fn d_simp_m_run_prime<R>(
    s: &mut SymM<'_>,
    methods: &Methods,
    config: Config,
    f: impl for<'b> FnOnce(&mut DSimpM<'b>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::{State, StateApi};
    // v4.37's `State` gains `transientCache` (spec 036 FR4).
    let st = State::mk(lean_obj::Nat::small(0), empty_cache(), empty_cache());
    d_simp_m_run(s, methods, config, st, f).map(|(r, _)| r)
}

/// `Sym.dsimp e methods config`: `e` simplified in a fresh `DSimpM` run (`e` itself when it is
/// unchanged).
pub fn sym_dsimp(s: &mut SymM<'_>, e: Expr, methods: &Methods, config: Config) -> Res<Expr> {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::ResultView;
    let r = d_simp_m_run_prime(s, methods, config, |d| {
        crate::sym::d_simp::main::dsimp_impl(d, e.clone())
    })?;
    Ok(match r.view() {
        ResultView::Step { e_prime, .. } => e_prime.clone(),
        ResultView::Rfl { .. } | ResultView::_Phantom(..) => e,
    })
}

/// `DSimpM.run x methods config s` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.DSimpM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_d_simp_m_run(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    methods: Methods,
    config: Config,
    st: lean_types::lean::meta::sym::d_simp::d_simp_m::State,
) -> Res<lean_types::Prod<lean_obj::Obj, lean_types::lean::meta::sym::d_simp::d_simp_m::State>> {
    let x = Closure::from_obj(x);
    let (r, st) = d_simp_m_run(s, &methods, config, st, |d| {
        x.into_call(d, Vec::new()).map_err(Exception::from_obj)
    })?;
    Ok(lean_types::Prod::new(r, st))
}

/// `DSimpM.run' x methods config` for a compiled `x`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.DSimpM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_d_simp_m_run_prime(
    s: &mut SymM<'_>,
    x: lean_obj::Obj,
    methods: Methods,
    config: Config,
) -> Res<lean_obj::Obj> {
    let x = Closure::from_obj(x);
    d_simp_m_run_prime(s, &methods, config, |d| {
        x.into_call(d, Vec::new()).map_err(Exception::from_obj)
    })
}

/// `Sym.dsimp e methods config`.
#[lean_obj::lean_export("Lean.Meta.Sym.dsimp", boxed)]
pub fn entry_sym_dsimp(s: &mut SymM<'_>, e: Expr, methods: Methods, config: Config) -> Res<Expr> {
    sym_dsimp(s, e, &methods, config)
}

/// `instance : Inhabited (DSimpM α) where default := throwError "<default>"`
/// (`Lean/Meta/Sym/DSimp/DSimpM.lean`), its `_redArg` (the type erased): the action that throws it.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.instInhabitedDSimpM._redArg", world, boxed)]
pub fn inst_inhabited_d_simp_m_red_arg() -> lean_obj::Obj {
    lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::DSimpFamily>(vec![], 0, |d, _, _| {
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

/// `instInhabitedDSimpM α`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.instInhabitedDSimpM", erased = [0])]
pub fn inst_inhabited_d_simp_m() -> lean_obj::Obj {
    inst_inhabited_d_simp_m_red_arg()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_sym_dsimp_instinhabitedmethods_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_instInhabitedMethods_default___lam__0___boxed" / 11;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.instInhabitedMethods", module = "Lean.Meta.Sym.DSimp.DSimpM")] pub c_l_lean_meta_sym_dsimp_instinhabitedmethods "Lean.Meta.Sym.DSimp.instInhabitedMethods" = { c_l_lean_meta_sym_dsimp_instinhabitedmethods_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.instInhabitedMethods.default", module = "Lean.Meta.Sym.DSimp.DSimpM")] pub c_l_lean_meta_sym_dsimp_instinhabitedmethods_default "Lean.Meta.Sym.DSimp.instInhabitedMethods.default" = {
        let v1124_x_1 = obj(p_l_lean_meta_sym_dsimp_instinhabitedmethods_default_lam_0_boxed_0());
        ctor(0, [v1124_x_1.clone(), v1124_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "d_simp_m/derived.rs"]
pub mod derived;
