//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/DSimpM.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the definitional simplifier's monad (lean-types' `DSimpM`
//! handle), its methods and configuration, and the inner layers' context changes its ports
//! need (`withIncRecDepth`, a new local context).
//!
//! `DSimpM.run`, `DSimpM.run'` and `Sym.dsimp` start a new `DSimpM` state and stay Lean's.
//! Safe code over lean-types handles; its C entries are generated (`ports.txt`,
//! `gen/exports.rs`).

use lean_obj::Value;
use lean_obj::closure::Closure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::basic::Context as MetaContext;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Config, Methods, Result as DResult};
use lean_types::monad::{CoreM, DSimpM, MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::trace::TraceM;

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
        return Err(slean_core::rt::core_m::max_rec_depth_error(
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
pub fn get_methods(d: &mut DSimpM<'_>) -> Res<Methods> {
    Ok(d.ctx().clone())
}

/// `getConfig`.
pub fn get_config(d: &mut DSimpM<'_>) -> Res<Config> {
    Ok(d.inner().ctx().config().clone())
}

/// A `DSimproc` (a Lean closure `Expr → DSimpM Result`) applied to `e`.
pub fn call_dsimproc(d: &mut DSimpM<'_>, f: &lean_obj::Obj, e: Expr) -> Res<DResult> {
    match Closure::from_obj(f.clone()).call(d, vec![e.into_obj()]) {
        Ok(r) => Ok(DResult::from_obj(r)),
        Err(ex) => Err(Exception::from_obj(ex)),
    }
}

/// `pre e`: the `pre` method on `e`.
pub fn pre(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let f = d.ctx().pre().clone();
    call_dsimproc(d, &f, e)
}

/// `post e`: the `post` method on `e`.
pub fn post(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    let f = d.ctx().post().clone();
    call_dsimproc(d, &f, e)
}

/// `dsimp e` (the forward declaration `lean_sym_dsimp`): `dsimpImpl`.
pub fn dsimp(d: &mut DSimpM<'_>, e: Expr) -> Res<DResult> {
    crate::d_simp::main::dsimp_impl(d, e)
}

/// `panic! msg` at a `DSimpM` type: Lean's panic message, then `DSimpM`'s `default`
/// (`throwError "<default>"`).
pub fn panic_default<T>(d: &mut DSimpM<'_>, msg: &str) -> Res<T> {
    crate::sym_m::lean_panic(msg);
    throw_error(d, slean_core::m!("<default>"))
}

/// `withNewFVar fvar type k` (private in `Lean/Meta/Basic.lean`) on the extended context `d`:
/// `k` with `fvar` as a new local instance when its type is a class.
fn with_new_fvar<R>(
    d: &mut DSimpM<'_>,
    fvar_id: lean_types::lean::expr::FVarId,
    ty: Expr,
    k: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<R>,
) -> Res<R> {
    use slean_meta::basic::{LocalDeclExt, MetaOps};
    let fvar = Expr::fvar(fvar_id.clone());
    // `withLocalDeclS`' continuation: the variable registered in the share set.
    let run = |d: &mut DSimpM<'_>| -> Res<R> {
        let x = crate::alpha_share_builder::mk_fvar_s(sym(d), fvar_id)?;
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
    use slean_meta::basic::MetaOps;
    let m = meta(d);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = lean_calls::lean::local_context::mk_local_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        bi as u8,
        0,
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
    use slean_meta::basic::MetaOps;
    let m = meta(d);
    let fvar_id = m.mk_fresh_fvar_id();
    let lctx = lean_calls::lean::local_context::mk_let_decl(
        m.lctx().clone(),
        fvar_id.clone(),
        n,
        ty.clone(),
        val,
        nondep,
        0,
    );
    let ctx = m.ctx().clone().with_lctx(lctx);
    with_meta_ctx(d, &ctx, |d| with_new_fvar(d, fvar_id, ty, k))
}

/// `getConfig._redArg ctx`: the compiler's reduced form of [`get_config`] (only the
/// `DSimpM` context is read).
pub fn get_config_red_arg(ctx: &lean_obj::Obj) -> lean_obj::Obj {
    // `Context` has one field, so the context is its `Config`.
    lean_obj::closure::est_out(Ok(ctx.clone()))
}

/// `getMethods._redArg methodsRef`: the compiler's reduced form of [`get_methods`] (the
/// methods reference is the methods).
pub fn get_methods_red_arg(methods_ref: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(methods_ref.clone()))
}

/// `instInhabitedConfig.default`: the configuration's defaults (`maxSteps := 100_000`,
/// `instances := false`).
pub fn inst_inhabited_config_default() -> Config {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::ConfigApi;
    Config::mk(lean_obj::Nat::small(100_000), false)
}

/// `instInhabitedConfig`: `⟨instInhabitedConfig.default⟩` (`Inhabited` is unboxed).
pub fn inst_inhabited_config() -> Config {
    inst_inhabited_config_default()
}

/// `instInhabitedResult.default`: `.rfl (done := false)`.
pub fn inst_inhabited_result_default() -> DResult {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::ResultApi;
    DResult::rfl(false)
}

/// `instInhabitedResult`.
pub fn inst_inhabited_result() -> DResult {
    inst_inhabited_result_default()
}

/// `instInhabitedMethods.default`: `pre` and `post` both `fun _ => return .rfl` (one closure).
pub fn inst_inhabited_methods_default() -> lean_types::lean::meta::sym::d_simp::d_simp_m::Methods {
    use lean_types::lean::meta::sym::d_simp::d_simp_m::MethodsApi;
    let rfl = Closure::from_monadic_fn::<lean_types::monad::DSimpFamily>(1, |_d, _args| {
        Ok(inst_inhabited_result_default().into_obj())
    })
    .into_obj();
    lean_types::lean::meta::sym::d_simp::d_simp_m::Methods::mk(rfl.clone(), rfl)
}

/// `instInhabitedMethods`.
pub fn inst_inhabited_methods() -> lean_types::lean::meta::sym::d_simp::d_simp_m::Methods {
    inst_inhabited_methods_default()
}
