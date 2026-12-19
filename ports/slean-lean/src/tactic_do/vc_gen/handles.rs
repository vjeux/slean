//! The `SymM`, `GrindM` and `VCGenM` handles seen from `vcgen`'s code: the inner layers, and
//! context changes at the `MetaM` layer (`withTheReader Meta.Context`) seen from the outer ones.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::basic::{Context as MetaContext, ContextApi};
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::{GrindM, MetaM, SymM, VCGenM};

/// The `MetaM` handle under a `SymM` one.
pub fn meta_s<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut MetaM<'a> {
    s.inner_mut()
}

/// The `GrindM` handle under a `VCGenM` one.
pub fn grind_v<'b, 'a>(v: &'b mut VCGenM<'a>) -> &'b mut GrindM<'a> {
    v.inner_mut()
}

/// The `SymM` handle under a `VCGenM` one.
pub fn sym_v<'b, 'a>(v: &'b mut VCGenM<'a>) -> &'b mut SymM<'a> {
    v.inner_mut().inner_mut().inner_mut()
}

/// The `MetaM` handle under a `VCGenM` one.
pub fn meta_v<'b, 'a>(v: &'b mut VCGenM<'a>) -> &'b mut MetaM<'a> {
    v.inner_mut().inner_mut().inner_mut().inner_mut()
}

/// Runs `k` with the `MetaM` context replaced by `ctx`, from `SymM`.
pub fn with_meta_ctx_s<R>(
    s: &mut SymM<'_>,
    ctx: &MetaContext,
    k: impl FnOnce(&mut SymM<'_>) -> R,
) -> R {
    let mut s2 = s.map_inner(|m| m.rebind(ctx));
    k(&mut s2)
}

/// Runs `k` with the `MetaM` context replaced by `ctx`, from `VCGenM`.
pub fn with_meta_ctx_v<R>(
    v: &mut VCGenM<'_>,
    ctx: &MetaContext,
    k: impl FnOnce(&mut VCGenM<'_>) -> R,
) -> R {
    let mut v2 =
        v.map_inner(|g| g.map_inner(|gl| gl.map_inner(|s| s.map_inner(|m| m.rebind(ctx)))));
    k(&mut v2)
}

/// `withReducible k` from `SymM`.
pub fn with_reducible_s<R>(s: &mut SymM<'_>, k: impl FnOnce(&mut SymM<'_>) -> R) -> R {
    let ctx = meta_s(s).with_reducible(|m| m.ctx().clone());
    with_meta_ctx_s(s, &ctx, k)
}

/// `withReducibleAndInstances k` at `MetaM`.
pub fn with_reducible_and_instances<R>(
    m: &mut MetaM<'_>,
    k: impl FnOnce(&mut MetaM<'_>) -> R,
) -> R {
    m.with_transparency(lean_types::init::meta_types::TransparencyMode::Instances, k)
}

/// `goal.withContext k` from `VCGenM`.
pub fn with_mvar_context_v<R>(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    k: impl FnOnce(&mut VCGenM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let m = meta_v(v);
    let d = m.get_mvar_decl(goal)?;
    let ctx = m
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    with_meta_ctx_v(v, &ctx, k)
}

/// `withLocalDecl n bi ty k` from `VCGenM`.
pub fn with_local_decl_v<R>(
    v: &mut VCGenM<'_>,
    n: lean_types::init::prelude::Name,
    bi: lean_types::lean::expr::BinderInfo,
    ty: lean_types::lean::expr::Expr,
    k: impl FnOnce(&mut VCGenM<'_>, lean_types::lean::expr::Expr) -> MetaResult<R>,
) -> MetaResult<R> {
    let (ctx, x) = meta_v(v).with_local_decl(n, bi, ty, |m, x| Ok((m.ctx().clone(), x)))?;
    with_meta_ctx_v(v, &ctx, |v| k(v, x))
}
