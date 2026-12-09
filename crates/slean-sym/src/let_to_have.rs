//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/LetToHave.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `Sym.letToHave`, which turns the dependent `let`s of a term
//! whose bodies type check without unfolding them into `have`s (non-dependent `let`s).
//!
//! The file's monad `M` is private to it and never escapes `letToHave`: its context and state
//! are plain Rust here (PORT-DESIGN: data that never escapes), the pointer-keyed maps keyed by
//! address with their keys kept alive. Safe code over lean-types handles, calling compiled
//! Lean through lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::alpha_share_builder::{
    mk_fvar_s, mk_let_s, update_app_s, update_forall_s, update_lambda_s, update_let_s,
    update_mdata_s, update_proj_s,
};
use crate::expr_ptr::is_same_expr;
use crate::replace_s::replace_s;
use crate::sym_m::{lean_panic, share, share_common, throw_error, with_meta_ctx_sym};
use lean_calls::lean::expr::{has_loose_b_vars, instantiate1};
use lean_containers::TreeSetExt;
use lean_containers::name::quick_cmp;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView, FVarId};
use lean_types::lean::local_context::LocalContext;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;
use slean_meta::basic::MetaOps;
use std::collections::HashMap;

type Res<T> = Result<T, Exception>;

/// The module and private prefix of this file's panics.
const PRIVATE: &str = "_private.Lean.Meta.Sym.LetToHave.0.Lean.Meta.Sym.LetToHave.";
const MODULE: &str = "Lean.Meta.Sym.LetToHave";

/// The `MetaM` layer of a `SymM` handle.
fn meta<'b, 'a>(s: &'b mut SymM<'a>) -> &'b mut MetaM<'a> {
    s.inner_mut()
}

/// `unreachable!` in `decl` at `line:col` (`M`'s default is `SymM`'s).
fn unreachable_at<T>(s: &mut SymM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    crate::sym_m::panic_default(
        s,
        &format!(
            "PANIC at {PRIVATE}{decl} {MODULE}:{line}:{col}: unreachable code has been reached"
        ),
    )
}

/// `LetToHave.Context`.
#[derive(Clone)]
struct Ctx {
    /// The free variables of the enclosing binders: bvar `i` is `xs[xs.len() - i - 1]`.
    xs: Vec<Expr>,
    /// The number of candidate `let`s in scope.
    num_candidates: usize,
    /// The number of consecutive clean innermost binders.
    clean_suffix: u32,
}

/// A map keyed by the address of an expression, the key kept alive.
type PtrMap<V> = HashMap<usize, (Expr, V)>;

fn ptr_get<V: Clone>(m: &PtrMap<V>, e: &Expr) -> Option<V> {
    m.get(&e.obj().addr()).map(|(_, v)| v.clone())
}

fn ptr_insert<V>(m: &mut PtrMap<V>, e: &Expr, v: V) {
    m.insert(e.obj().addr(), (e.clone(), v));
}

/// `LetToHave.State`.
#[derive(Default)]
struct St {
    visited: PtrMap<Expr>,
    types: PtrMap<Expr>,
    subst: PtrMap<Expr>,
    visited_closed: PtrMap<Expr>,
    has_dep_let_cache: PtrMap<bool>,
    num_converted: usize,
}

/// `withNewScope x`: the scoped caches emptied for `x`, then restored.
fn with_new_scope<R>(st: &mut St, x: impl FnOnce(&mut St) -> Res<R>) -> Res<R> {
    let visited = std::mem::take(&mut st.visited);
    let types = std::mem::take(&mut st.types);
    let subst = std::mem::take(&mut st.subst);
    let r = x(st);
    st.visited = visited;
    st.types = types;
    st.subst = subst;
    r
}

/// `hasDepLet e`: `e` contains a dependent `let` (cached by address).
fn has_dep_let(st: &mut St, e: &Expr) -> bool {
    let compute = |st: &mut St, parts: &[&Expr]| -> bool {
        if let Some(r) = ptr_get(&st.has_dep_let_cache, e) {
            return r;
        }
        let mut r = false;
        for p in parts {
            if has_dep_let(st, p) {
                r = true;
                break;
            }
        }
        ptr_insert(&mut st.has_dep_let_cache, e, r);
        r
    };
    match e.view() {
        ExprView::LetE { nondep: false, .. } => true,
        ExprView::LetE {
            r#type,
            value,
            body,
            nondep: true,
            ..
        } => compute(st, &[r#type, value, body]),
        ExprView::App { r#fn, arg } => compute(st, &[r#fn, arg]),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => compute(st, &[binder_type, body]),
        ExprView::Mdata { expr, .. } => compute(st, &[expr]),
        ExprView::Proj { r#struct, .. } => compute(st, &[r#struct]),
        _ => false,
    }
}

/// `substEnv e`: the loose bound variables of `e` replaced by the enclosing free variables.
fn subst_env(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    if !has_loose_b_vars(e) {
        return Ok(e.clone());
    }
    if let Some(r) = ptr_get(&st.subst, e) {
        return Ok(r);
    }
    let xs = &ctx.xs;
    let n = xs.len();
    let r = replace_s(s, e, |_b, sub: &Expr, offset: usize| match sub.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let idx = de_bruijn_index.to_u64().map_or(usize::MAX, |v| v as usize);
            if idx >= offset {
                let i = n.wrapping_sub(idx - offset).wrapping_sub(1);
                Ok(Some(match xs.get(i) {
                    Some(x) => x.clone(),
                    None => {
                        lean_panic("Error: index out of bounds");
                        Expr::bvar(Nat::small(0))
                    }
                }))
            } else {
                Ok(Some(sub.clone()))
            }
        }
        ExprView::Lit { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Const { .. }
        | ExprView::Sort { .. } => Ok(Some(sub.clone())),
        _ => {
            if offset >= sub.loose_bvar_range() as usize {
                Ok(Some(sub.clone()))
            } else {
                Ok(None)
            }
        }
    })?;
    ptr_insert(&mut st.subst, e, r.clone());
    Ok(r)
}

/// `checkDefEq t s`: an error unless `t` and `s` are definitionally equal.
fn check_def_eq(s: &mut SymM<'_>, t: &Expr, v: &Expr) -> Res<()> {
    if is_same_expr(t, v) {
        return Ok(());
    }
    if !slean_meta::imports::is_expr_def_eq(meta(s), t.clone(), v.clone())? {
        let msg = slean_core::m!(
            "`Sym.letToHave` failed, type error",
            slean_core::rt::message::indent_expr(t),
            "\nis not definitionally equal to",
            slean_core::rt::message::indent_expr(v)
        );
        return throw_error(s, msg);
    }
    Ok(())
}

/// `ensureForall type`: `type` in weak head normal form, a `∀`, shared.
fn ensure_forall(s: &mut SymM<'_>, ty: &Expr) -> Res<Expr> {
    if matches!(ty.view(), ExprView::ForallE { .. }) {
        return Ok(ty.clone());
    }
    let ty = slean_meta::imports::whnf(meta(s), ty.clone())?;
    if !matches!(ty.view(), ExprView::ForallE { .. }) {
        let msg = slean_core::m!(
            "`Sym.letToHave` failed, function expected",
            slean_core::rt::message::indent_expr(&ty)
        );
        return throw_error(s, msg);
    }
    share_common(s, ty)
}

/// `isClean e ctx`: `e` only references clean binders.
fn is_clean(e: &Expr, ctx: &Ctx) -> bool {
    e.loose_bvar_range() <= ctx.clean_suffix
}

/// `visit e`.
fn visit(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. } => return Ok(e.clone()),
        _ => {}
    }
    if (ctx.num_candidates == 0 || is_clean(e, ctx)) && !has_dep_let(st, e) {
        return Ok(e.clone());
    }
    if !has_loose_b_vars(e) {
        return visit_closed(s, st, e);
    }
    if let Some(r) = ptr_get(&st.visited, e) {
        return Ok(r);
    }
    let r = visit_core(s, ctx, st, e)?;
    ptr_insert(&mut st.visited, e, r.clone());
    Ok(r)
}

/// `visitClosed e`: a closed term, in an empty context and a new scope (cached per run).
fn visit_closed(s: &mut SymM<'_>, st: &mut St, e: &Expr) -> Res<Expr> {
    if let Some(r) = ptr_get(&st.visited_closed, e) {
        return Ok(r);
    }
    let ctx = Ctx {
        xs: Vec::new(),
        num_candidates: 0,
        clean_suffix: 0,
    };
    let r = with_new_scope(st, |st| visit_core(s, &ctx, st, e))?;
    ptr_insert(&mut st.visited_closed, e, r.clone());
    Ok(r)
}

/// `visitCore e`.
fn visit_core(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::App { r#fn: f, arg: a } => {
            let f2 = visit(s, ctx, st, f)?;
            let a2 = visit(s, ctx, st, a)?;
            let r = update_app_s(s, e, f2, a2)?;
            if ctx.num_candidates > 0 {
                check_app(s, ctx, st, f, a)?;
            }
            Ok(r)
        }
        ExprView::Mdata { expr: b, .. } => {
            let b2 = visit(s, ctx, st, b)?;
            update_mdata_s(s, e, b2)
        }
        ExprView::Proj { r#struct: b, .. } => {
            let b2 = visit(s, ctx, st, b)?;
            let r = update_proj_s(s, e, b2)?;
            if ctx.num_candidates > 0 && !is_clean(b, ctx) {
                infer_type_fallback(s, ctx, st, e)?;
            }
            Ok(r)
        }
        ExprView::Lam {
            binder_name,
            binder_type: t,
            body: b,
            ..
        } => {
            let t2 = visit(s, ctx, st, t)?;
            let tf = subst_env(s, ctx, st, &t2)?;
            check_domain(s, ctx, t, &tf)?;
            let tainted = !is_clean(t, ctx);
            let b = b.clone();
            with_binder(
                s,
                ctx,
                st,
                binder_name.clone(),
                tf,
                None,
                tainted,
                false,
                |s, ctx, st, _x| {
                    let b2 = visit(s, ctx, st, &b)?;
                    update_lambda_s(s, e, t2, b2)
                },
            )
        }
        ExprView::ForallE { .. } => visit_forall(s, ctx, st, e),
        ExprView::LetE {
            decl_name,
            r#type: t,
            value: v,
            body: b,
            nondep,
        } => {
            let t2 = visit(s, ctx, st, t)?;
            let v2 = visit(s, ctx, st, v)?;
            let tf = subst_env(s, ctx, st, &t2)?;
            if ctx.num_candidates > 0 {
                check_domain(s, ctx, t, &tf)?;
                if !is_clean(t, ctx) || !is_clean(v, ctx) {
                    if matches!(v.view(), ExprView::Lam { .. }) {
                        check_fun(s, ctx, st, v, &tf)?;
                    } else {
                        let vt = infer_type_o(s, ctx, st, v)?;
                        check_def_eq(s, &vt, &tf)?;
                    }
                }
            }
            let vf = subst_env(s, ctx, st, &v2)?;
            let is_dep = !nondep;
            let is_candidate = is_dep && !lean_calls::lean::expr::has_expr_m_var_ex(e.clone());
            let tainted = is_dep || !is_clean(t, ctx);
            let (n, b) = (decl_name.clone(), b.clone());
            with_binder(
                s,
                ctx,
                st,
                n.clone(),
                tf,
                Some((vf, nondep)),
                tainted,
                is_candidate,
                |s, ctx, st, x| {
                    let b2 = visit(s, ctx, st, &b)?;
                    let nondep2 = if nondep {
                        true
                    } else if !is_candidate {
                        false
                    } else if zeta_delta_contains(s, &crate::sym_m::fvar_id_bang(&x)) {
                        false
                    } else {
                        st.num_converted += 1;
                        true
                    };
                    if nondep2 == nondep {
                        update_let_s(s, e, t2, v2, b2)
                    } else {
                        mk_let_s(s, n, t2, v2, b2, nondep2)
                    }
                },
            )
        }
        _ => unreachable_at(s, "visitCore", 263, 9),
    }
}

/// `(← getZetaDeltaFVarIds).contains fvarId`.
fn zeta_delta_contains(s: &mut SymM<'_>, id: &FVarId) -> bool {
    meta(s).with_state(|ms| {
        let set: &TreeSet<FVarId> = ms.zeta_delta_f_var_ids();
        set.contains(|a: &FVarId, b: &FVarId| quick_cmp(a.name(), b.name()), id)
    })
}

/// `visitForall e`.
fn visit_forall(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type: t,
            body: b,
            ..
        } => {
            let t2 = visit(s, ctx, st, t)?;
            let tf = subst_env(s, ctx, st, &t2)?;
            check_domain(s, ctx, t, &tf)?;
            let tainted = !is_clean(t, ctx);
            let b = b.clone();
            with_binder(
                s,
                ctx,
                st,
                binder_name.clone(),
                tf,
                None,
                tainted,
                false,
                |s, ctx, st, _x| {
                    let b2 = visit_forall(s, ctx, st, &b)?;
                    update_forall_s(s, e, t2, b2)
                },
            )
        }
        _ => {
            let r = visit(s, ctx, st, e)?;
            if ctx.num_candidates > 0 && !is_clean(e, ctx) {
                let rf = subst_env(s, ctx, st, &r)?;
                slean_meta::infer_type::get_level(meta(s), &rf)?;
            }
            Ok(r)
        }
    }
}

/// `checkDomain t tf`: the binder type is a type, when it may reach a candidate.
fn check_domain(s: &mut SymM<'_>, ctx: &Ctx, t: &Expr, tf: &Expr) -> Res<()> {
    if ctx.num_candidates > 0 && !is_clean(t, ctx) {
        slean_meta::infer_type::get_level(meta(s), tf)?;
    }
    Ok(())
}

/// `withBinder n type value? tainted isCandidate k`: `k` on a new free variable for the binder
/// (shared), in the extended local context (with no local instances), a new scope.
#[allow(clippy::too_many_arguments)]
fn with_binder<R>(
    s: &mut SymM<'_>,
    ctx: &Ctx,
    st: &mut St,
    n: Name,
    ty: Expr,
    value: Option<(Expr, bool)>,
    tainted: bool,
    is_candidate: bool,
    k: impl FnOnce(&mut SymM<'_>, &Ctx, &mut St, Expr) -> Res<R>,
) -> Res<R> {
    let fvar_id = meta(s).mk_fresh_fvar_id();
    let x = mk_fvar_s(s, fvar_id.clone())?;
    let lctx: LocalContext = meta(s).lctx().clone();
    let lctx = match value {
        Some((v, nondep)) => {
            lean_calls::lean::local_context::mk_let_decl(lctx, fvar_id, n, ty, v, nondep, 0)
        }
        None => lean_calls::lean::local_context::mk_local_decl(
            lctx,
            fvar_id,
            n,
            ty,
            BinderInfo::Default as u8,
            0,
        ),
    };
    let mctx = meta(s)
        .ctx()
        .clone()
        .with_lctx(lctx)
        .with_local_instances(LArray::from_vec(Vec::new()));
    let mut ctx2 = ctx.clone();
    ctx2.xs.push(x.clone());
    if is_candidate {
        ctx2.num_candidates += 1;
    }
    ctx2.clean_suffix = if tainted { 0 } else { ctx.clean_suffix + 1 };
    with_meta_ctx_sym(s, &mctx, |s| with_new_scope(st, |st| k(s, &ctx2, st, x)))
}

/// `checkApp f a`: `a` has the type `f` expects, when it may reach a candidate.
fn check_app(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, f: &Expr, a: &Expr) -> Res<()> {
    let ft = infer_type_o(s, ctx, st, f)?;
    let fn_type = ensure_forall(s, &ft)?;
    let ExprView::ForallE { binder_type: d, .. } = fn_type.view() else {
        return unreachable_at(s, "checkApp", 322, 35);
    };
    let d = d.clone();
    if !has_loose_b_vars(a) && !d.has_fvar() {
        return Ok(());
    }
    if matches!(a.view(), ExprView::Lam { .. }) {
        check_fun(s, ctx, st, a, &d)
    } else {
        let at = infer_type_o(s, ctx, st, a)?;
        check_def_eq(s, &at, &d)
    }
}

/// `checkFun e expected`: the lambda `e` has the type `expected`, binder by binder.
fn check_fun(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr, expected: &Expr) -> Res<()> {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type: t,
            body: b,
            ..
        } => {
            let expected = ensure_forall(s, expected)?;
            let ExprView::ForallE {
                binder_type: d,
                body,
                ..
            } = expected.view()
            else {
                return unreachable_at(s, "checkFun", 340, 42);
            };
            let (d, body) = (d.clone(), body.clone());
            let tf = subst_env(s, ctx, st, t)?;
            check_def_eq(s, &tf, &d)?;
            let tainted = !is_clean(t, ctx);
            let b = b.clone();
            with_binder(
                s,
                ctx,
                st,
                binder_name.clone(),
                tf,
                None,
                tainted,
                false,
                |s, ctx, st, x| {
                    let body = if has_loose_b_vars(&body) {
                        share(s, instantiate1(&body, &x))?
                    } else {
                        body
                    };
                    check_fun(s, ctx, st, &b, &body)
                },
            )
        }
        _ => {
            let et = infer_type_o(s, ctx, st, e)?;
            check_def_eq(s, &et, expected)
        }
    }
}

/// `inferTypeO e`: the type of `e` (in free-variable form), cached per scope.
fn infer_type_o(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    if !has_loose_b_vars(e) {
        return crate::infer_type::infer_type(s, e.clone());
    }
    if let Some(t) = ptr_get(&st.types, e) {
        return Ok(t);
    }
    let ty = match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            let xs = &ctx.xs;
            let idx = de_bruijn_index.to_u64().map_or(usize::MAX, |v| v as usize);
            let x = match xs.len().checked_sub(idx + 1).and_then(|i| xs.get(i)) {
                Some(x) => x.clone(),
                None => {
                    lean_panic("Error: index out of bounds");
                    Expr::bvar(Nat::small(0))
                }
            };
            let id = crate::sym_m::fvar_id_bang(&x);
            let decl = lean_calls::lean::local_context::get_bang(meta(s).lctx().clone(), id);
            slean_meta::basic::LocalDeclExt::type_(&decl).clone()
        }
        ExprView::Mdata { expr: b, .. } => infer_type_o(s, ctx, st, b)?,
        ExprView::App { r#fn: f, arg: a } => {
            let ft = infer_type_o(s, ctx, st, f)?;
            let fn_type = ensure_forall(s, &ft)?;
            let ExprView::ForallE { body, .. } = fn_type.view() else {
                return unreachable_at(s, "inferTypeO", 367, 44);
            };
            let body = body.clone();
            if has_loose_b_vars(&body) {
                let af = subst_env(s, ctx, st, a)?;
                share(s, instantiate1(&body, &af))?
            } else {
                body
            }
        }
        _ => infer_type_fallback(s, ctx, st, e)?,
    };
    ptr_insert(&mut st.types, e, ty.clone());
    Ok(ty)
}

/// `inferTypeFallback e`: `Meta.inferType` of `e` in free-variable form, without its cache,
/// shared.
fn infer_type_fallback(s: &mut SymM<'_>, ctx: &Ctx, st: &mut St, e: &Expr) -> Res<Expr> {
    let ef = subst_env(s, ctx, st, e)?;
    let mctx = meta(s).ctx().clone().with_cache_infer_type(false);
    let ty = with_meta_ctx_sym(s, &mctx, |s| slean_meta::imports::infer_type(meta(s), ef))?;
    share_common(s, ty)
}

/// `letToHave e`: the dependent `let`s of the closed term `e` that type check as `have`s
/// converted.
pub fn let_to_have(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    if has_loose_b_vars(&e) {
        return throw_error(
            s,
            slean_core::m!("`Sym.letToHave` internal error, input term has loose bound variables"),
        );
    }
    without_exporting(s, |s| {
        with_new_mctx_depth(s, |s| {
            with_tracking_zeta_delta(s, |s| {
                // `withTransparency .all`, then `withConfig` (the monad-generic
                // `withInferTypeConfig`), then `withLCtx (← getLCtx) {}`.
                let ctx0 = meta(s).ctx().clone();
                let ctx1 = if ctx0.keyed_config().config().transparency()
                    == lean_types::init::meta_types::TransparencyMode::All
                {
                    ctx0
                } else {
                    let keyed = slean_meta::imports::config_with_key_set_transparency(
                        lean_types::init::meta_types::TransparencyMode::All as u8,
                        ctx0.keyed_config().clone(),
                    );
                    ctx0.with_keyed_config(keyed)
                };
                let cfg = ctx1
                    .keyed_config()
                    .config()
                    .clone()
                    .with_beta(true)
                    .with_iota(true)
                    .with_zeta(true)
                    .with_zeta_have(true)
                    .with_zeta_delta(true)
                    .with_proj(lean_types::lean::meta::basic::ProjReductionKind::YesWithDelta)
                    .with_eta_struct(lean_types::init::meta_types::EtaStructMode::All);
                let lctx = ctx1.lctx().clone();
                let ctx2 = ctx1
                    .with_keyed_config(slean_meta::imports::config_to_config_with_key(cfg))
                    .with_lctx(lctx)
                    .with_local_instances(LArray::from_vec(Vec::new()));
                with_meta_ctx_sym(s, &ctx2, |s| {
                    let mut st = St::default();
                    if has_dep_let(&mut st, &e) {
                        let ctx = Ctx {
                            xs: Vec::new(),
                            num_candidates: 0,
                            clean_suffix: 0,
                        };
                        visit(s, &ctx, &mut st, &e)
                    } else {
                        Ok(e.clone())
                    }
                })
            })
        })
    })
}

/// `modifyEnv f` in `SymM` (`MonadEnv MetaM`: the core and `MetaM` caches reset).
fn modify_env(
    s: &mut SymM<'_>,
    f: impl FnOnce(
        lean_types::lean::environment::LeanEnvironment,
    ) -> lean_types::lean::environment::LeanEnvironment,
) {
    meta(s).inner_mut().modify_env(f);
    meta(s).state().update(|ms| {
        ms.with_cache(
            lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
                .get()
                .clone(),
        )
    });
}

/// `withoutExporting x` (`withExporting (isExporting := false)`).
fn without_exporting<R>(s: &mut SymM<'_>, x: impl FnOnce(&mut SymM<'_>) -> Res<R>) -> Res<R> {
    let env = meta(s).inner().env();
    let old = env.is_exporting();
    if !lean_calls::lean::environment::header(&env).is_module() || !old {
        return x(s);
    }
    modify_env(s, |env| {
        lean_calls::lean::environment::set_exporting(env, false)
    });
    let r = x(s);
    modify_env(s, |env| {
        lean_calls::lean::environment::set_exporting(env, old)
    });
    r
}

/// `withNewMCtxDepth x` in `SymM` (`allowLevelAssignments := false`).
fn with_new_mctx_depth<R>(s: &mut SymM<'_>, x: impl FnOnce(&mut SymM<'_>) -> Res<R>) -> Res<R> {
    let m = meta(s);
    let (saved_mctx, saved_postponed) =
        m.with_state(|ms| (ms.mctx().clone(), ms.postponed().clone()));
    m.state().update(|ms| {
        let mc = ms.mctx().clone();
        ms.with_mctx(slean_meta::imports::metavar_context_inc_depth(mc, false))
            .with_postponed(slean_core::rt::imports::persistent_array_empty())
    });
    let r = x(s);
    meta(s)
        .state()
        .update(|ms| ms.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `withTrackingZetaDelta x` in `SymM`: a fresh `MetaM` cache, zeta-delta tracking on, the
/// tracked set reset; the cache and the set restored afterwards.
fn with_tracking_zeta_delta<R>(
    s: &mut SymM<'_>,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    // `withFreshCache`.
    let cache_saved = meta(s).with_state(|ms| ms.cache().clone());
    meta(s).state().update(|ms| {
        ms.with_cache(
            lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
                .get()
                .clone(),
        )
    });
    let ctx = meta(s).ctx().clone().with_track_zeta_delta(true);
    let r = with_meta_ctx_sym(s, &ctx, |s| {
        // `withResetZetaDeltaFVarIds`.
        let saved = meta(s).with_state(|ms| ms.zeta_delta_f_var_ids().clone());
        meta(s)
            .state()
            .update(|ms| ms.with_zeta_delta_f_var_ids(TreeSet::<FVarId>::empty()));
        let r = x(s);
        meta(s)
            .state()
            .update(|ms| ms.with_zeta_delta_f_var_ids(saved));
        r
    });
    meta(s).state().update(|ms| ms.with_cache(cache_saved));
    r
}
