//! Small functions over the arena's terms that several engines need, each here once: constants by
//! name, a term by its head, and its free variables.

use crate::{ArenaCtx, Checker, SpineArgs};
use slean_term::{ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

/// The name `dotted` ([`ArenaCtx::static_name`]).
pub(crate) fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: &'static str) -> NameId {
    C::static_name(chk, dotted)
}

/// `mkConst c us`
pub(crate) fn mk_const<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: &'static str,
    us: &[LevelId],
) -> ExprId {
    let n = name(chk, c);
    let us = chk.st.intern_levels(us);
    chk.st.mk_const(n, us)
}

/// The constant `e.getAppFn` is.
pub(crate) fn head_const<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Option<NameId> {
    match chk.st.expr_view(chk.st.app_head(e)) {
        ExprView::Const(c, _) => Some(c),
        _ => None,
    }
}

/// `e.isAppOf c`
pub(crate) fn is_app_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, c: &'static str) -> bool {
    head_const(chk, e).is_some_and(|k| k == name(chk, c))
}

/// `e.isAppOfArity c n`
pub(crate) fn is_app_of_arity<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: &'static str,
    n: usize,
) -> bool {
    let (f, arity) = crate::app_head_arity(&chk.st, e);
    arity == n && matches!(chk.st.expr_view(f), ExprView::Const(k, _) if k == name(chk, c))
}

/// The arguments of `e`, where it is the constant `c` applied to `n` of them.
pub(crate) fn app_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: &'static str,
    n: usize,
) -> Option<SpineArgs> {
    is_app_of_arity(chk, e, c, n).then(|| chk.spine(e).1)
}

/// `e.isRawNatLit`
pub(crate) fn is_raw_nat_lit<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(
        chk.st.expr_view(e),
        ExprView::NatSmall(_) | ExprView::NatBig(_)
    )
}

/// `(collectFVars {} e).fvarIds`: the free variables of `e` in the order `CollectFVars.main` visits
/// them (a binder's type before its body, a function before its argument), each once.
pub(crate) fn fvars_in_order<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> Vec<ExprId> {
    let mut out = Vec::new();
    let mut seen = crate::LazySeen::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if !chk.st.expr(x).has_fvar() || !seen.first(x) {
            continue;
        }
        match chk.st.expr_view(x) {
            ExprView::FVar(_) => {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
            ExprView::App(f, a) => stack.extend([a, f]),
            ExprView::Lam(_, t, b, _) | ExprView::Pi(_, t, b, _) => stack.extend([b, t]),
            ExprView::Let(_, t, v, b, _) => stack.extend([b, v, t]),
            ExprView::MData(_, b) | ExprView::Proj(_, _, b) => stack.push(b),
            _ => {}
        }
    }
    out
}
