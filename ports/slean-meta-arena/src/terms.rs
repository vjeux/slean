//! Small functions over the arena's terms that several engines need, each here once: constants by
//! name and a term by its head. Its free variables are [`slean_kernel::walk::fvars`].

use crate::{ArenaCtx, Checker, SpineArgs};
use slean_base::names::NameLit;
use slean_term::{ExprId, ExprView, LevelId, NameId, Terms as _, TermsMut as _};

/// The name `dotted` ([`ArenaCtx::static_name`]).
pub(crate) fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: NameLit) -> NameId {
    C::static_name(chk, dotted)
}

/// `mkConst c us`
pub(crate) fn mk_const<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    c: NameLit,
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
pub(crate) fn is_app_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, c: NameLit) -> bool {
    head_const(chk, e).is_some_and(|k| k == name(chk, c))
}

/// `e.isAppOfArity c n`
pub(crate) fn is_app_of_arity<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: NameLit,
    n: usize,
) -> bool {
    let (f, arity) = slean_term::form::Form::head(&chk.st, e);
    arity == n && matches!(chk.st.expr_view(f), ExprView::Const(k, _) if k == name(chk, c))
}

/// The arguments of `e`, where it is the constant `c` applied to `n` of them.
pub(crate) fn app_args<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
    c: NameLit,
    n: usize,
) -> Option<SpineArgs> {
    is_app_of_arity(chk, e, c, n).then(|| chk.spine(e).1)
}

/// `e.isRawNatLit`
pub(crate) fn is_raw_nat_lit<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(chk.st.expr_view(e), ExprView::Nat(_))
}
