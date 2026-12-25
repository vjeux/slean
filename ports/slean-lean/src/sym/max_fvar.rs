//! Port of Lean v4.35.0's `src/Lean/Meta/Sym/MaxFVar.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the maximal free variable of a term, cached by address in
//! `Sym.State.maxFVar`.
//!
//! Safe code over lean-types handles and lean-containers;
//! its C entries are generated (by its `#[lean_export]` attributes).

use lean_obj::Value;
use lean_types::Option as LOption;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

type Res<T> = Result<T, Exception>;
type Cache = PersistentHashMap<ExprPtr, LOption<FVarId>>;

/// `max fvarId1? fvarId2?` (private): the later of the two in the local context.
fn max(m: &mut MetaM<'_>, a: LOption<FVarId>, b: LOption<FVarId>) -> Res<LOption<FVarId>> {
    let Some(x) = a.get() else { return Ok(b) };
    let Some(y) = b.get() else { return Ok(a) };
    if x == y {
        return Ok(a);
    }
    let d1 = crate::meta::meta_basic::exports::fvar_id_get_decl(m, x.clone())?;
    let d2 = crate::meta::meta_basic::exports::fvar_id_get_decl(m, y.clone())?;
    Ok(
        if crate::data::vocab::local_context::index(&d1)
            > crate::data::vocab::local_context::index(&d2)
        {
            a
        } else {
            b
        },
    )
}

/// `check e k` (private): `k`'s answer for `e`, cached by `e`'s address when `e` has free
/// variables or metavariables, and `none` otherwise.
fn check(
    s: &mut SymM<'_>,
    e: &Expr,
    k: impl FnOnce(&mut SymM<'_>) -> Res<LOption<FVarId>>,
) -> Res<LOption<FVarId>> {
    if !(e.has_fvar() || e.has_expr_mvar() || e.has_level_mvar()) {
        return Ok(LOption::none());
    }
    let key = ExprPtr::mk(e.clone());
    let cached = s.with_state(|st| Cache::cast_ref(st.max_f_var()).find(&key).cloned());
    if let Some(v) = cached {
        return Ok(v);
    }
    let v = k(s)?;
    let mut st = s.state();
    st.update(|st| {
        let cache = Cache::from_obj(st.max_f_var().clone()).insert(key, v.clone());
        st.with_max_f_var(cache.into_obj())
    });
    Ok(v)
}

/// `getMaxFVar? e`: the maximal free variable occurring in `e`, assuming the local context has
/// every free variable of `e`.
pub fn get_max_fvar(e: &Expr, s: &mut SymM<'_>) -> Res<LOption<FVarId>> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Ok(LOption::some(fvar_id.clone())),
        ExprView::Const { .. }
        | ExprView::Bvar { .. }
        | ExprView::Sort { .. }
        | ExprView::Lit { .. } => Ok(LOption::none()),
        ExprView::App { r#fn, arg } => check(s, e, |s| {
            let a = get_max_fvar(r#fn, s)?;
            let b = get_max_fvar(arg, s)?;
            max(s.inner_mut(), a, b)
        }),
        ExprView::Proj { r#struct, .. } => check(s, e, |s| get_max_fvar(r#struct, s)),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => check(s, e, |s| {
            let a = get_max_fvar(binder_type, s)?;
            let b = get_max_fvar(body, s)?;
            max(s.inner_mut(), a, b)
        }),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => check(s, e, |s| {
            let t = get_max_fvar(r#type, s)?;
            let v = get_max_fvar(value, s)?;
            let tv = max(s.inner_mut(), t, v)?;
            let b = get_max_fvar(body, s)?;
            max(s.inner_mut(), tv, b)
        }),
        // `.mdata _ e => check e do getMaxFVar? e`: the pattern's `e` is the annotated term.
        ExprView::Mdata { expr, .. } => check(s, expr, |s| get_max_fvar(expr, s)),
        ExprView::Mvar { mvar_id } => check(s, e, |s| {
            let decl =
                crate::meta::meta_basic::exports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
            let lctx = decl.lctx();
            if lctx.decls().size().is_zero() {
                return Ok(LOption::none());
            }
            // SymM local contexts have no holes.
            let last = crate::data::vocab::local_context::last_decl(lctx);
            let Some(last) = last.get() else {
                return crate::sym::sym_m::panic_default(
                    s,
                    "PANIC at Lean.Meta.Sym.getMaxFVar? Lean.Meta.Sym.MaxFVar:52:37: unreachable code has been reached",
                );
            };
            Ok(LOption::some(crate::data::vocab::local_context::fvar_id(
                last,
            )))
        }),
    }
}

/// The C entry's signature (its `#[lean_export]` attribute): the monad handle first, `e` owned.
#[lean_obj::lean_export("Lean.Meta.Sym.getMaxFVar?", boxed)]
pub fn entry_get_max_fvar(s: &mut SymM<'_>, e: Expr) -> Res<LOption<FVarId>> {
    get_max_fvar(&e, s)
}
