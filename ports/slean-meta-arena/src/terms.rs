//! Small functions over the arena's terms that several engines need, each here once: constants by
//! name and a term by its head. Its free variables are [`slean_kernel::walk::fvars`].

use crate::{ArenaCtx, Checker};
use slean_base::names::NameLit;
use slean_term::form::{Form, View};
use slean_term::{ExprId, ExprView, NameId, Terms as _};
use smallvec::SmallVec;

/// The name `dotted` ([`ArenaCtx::static_name`]).
pub(crate) fn name<C: ArenaCtx>(chk: &mut Checker<'_, C>, dotted: NameLit) -> NameId {
    C::static_name(chk, dotted)
}

/// `mkConst c us`
pub(crate) fn mk_const<F: Form>(f: &mut F, c: NameLit, us: &[F::Level]) -> F::Expr {
    let c = f.known(c);
    let us = f.mk_levels(us);
    f.mk(View::Const(c, us))
}

/// The constant `e.getAppFn` is.
pub(crate) fn head_const<F: Form>(f: &F, e: F::Expr) -> Option<F::Name> {
    match f.view(f.head(e).0) {
        View::Const(c, _) => Some(c),
        _ => None,
    }
}

/// `e.isAppOf c`
pub(crate) fn is_app_of<F: Form>(f: &mut F, e: F::Expr, c: NameLit) -> bool {
    head_const(f, e).is_some_and(|k| k == f.known(c))
}

/// `e.isAppOfArity c n`
pub(crate) fn is_app_of_arity<F: Form>(f: &mut F, e: F::Expr, c: NameLit, n: usize) -> bool {
    let (h, arity) = f.head(e);
    arity == n && matches!(f.view(h), View::Const(k, _) if k == f.known(c))
}

/// The arguments of `e`, where it is the constant `c` applied to `n` of them.
pub(crate) fn app_args<F: Form>(
    f: &mut F,
    e: F::Expr,
    c: NameLit,
    n: usize,
) -> Option<SmallVec<[F::Expr; 8]>> {
    is_app_of_arity(f, e, c, n).then(|| f.spine(e).1)
}

/// `e.isRawNatLit`
pub(crate) fn is_raw_nat_lit<C: ArenaCtx>(chk: &Checker<'_, C>, e: ExprId) -> bool {
    matches!(chk.st.expr_view(e), ExprView::Nat(_))
}
