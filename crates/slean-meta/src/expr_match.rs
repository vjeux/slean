//! `match_expr` and `let_expr` on expressions, as they elaborate: `e.cleanupAnnotations`, then the
//! application spine, each function cleaned with `appFnCleanup` (`src/Lean/Meta/Match/MatchExpr`
//! patterns; `Expr.cleanupAnnotations` and `Expr.appFnCleanup` are Lean's compiled functions).

/// The matching on lean-types' handles.
pub mod safe {
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::{Expr, ExprView};

    use lean_calls::lean::expr::{app_fn_cleanup, cleanup_annotations};

    /// The head of `e`'s application spine and its arguments, in order.
    pub fn spine(e: &Expr) -> (Expr, Vec<Expr>) {
        let mut f = cleanup_annotations(e.clone());
        let mut args = Vec::new();
        while let ExprView::App { arg, .. } = f.view() {
            args.push(arg.clone());
            f = app_fn_cleanup(f);
        }
        args.reverse();
        (f, args)
    }

    /// Whether `head` is the constant `name` (`Expr.isConstOf`).
    pub fn is_const_of(head: &Expr, name: &Name) -> bool {
        matches!(head.view(), ExprView::Const { decl_name, .. } if decl_name == name)
    }

    /// The pattern `name a₁ … aₙ`: the arguments when `head` is `name` applied to exactly `n`.
    pub fn app_of<'a>(head: &Expr, args: &'a [Expr], name: &Name, n: usize) -> Option<&'a [Expr]> {
        (args.len() == n && is_const_of(head, name)).then_some(args)
    }

    /// One pattern `name a₁ … aₙ` against `e` ([`spine`], then [`app_of`]): `let_expr … := e`,
    /// `match_expr (meta := false)` and a term-level `match_expr`. The walk stops at the
    /// `n + 1`-th argument: the pattern cannot match a longer spine, and the cleanups it skips are
    /// pure (the literal-value tests of the simprocs call this on most subterms).
    pub fn app_args(e: &Expr, name: &Name, n: usize) -> Option<Vec<Expr>> {
        let mut f = cleanup_annotations(e.clone());
        let mut args = Vec::new();
        while let ExprView::App { arg, .. } = f.view() {
            if args.len() == n {
                return None;
            }
            args.push(arg.clone());
            f = app_fn_cleanup(f);
        }
        if args.len() != n || !is_const_of(&f, name) {
            return None;
        }
        args.reverse();
        Some(args)
    }

    /// [`app_args`] on `instantiateMVarsIfMVarApp e`: `let_expr … ← e` and a `match_expr e with`
    /// that is a `do` element (`meta := true`, the default).
    pub fn app_args_m(
        m: &mut crate::basic::MetaM<'_>,
        e: &Expr,
        name: &Name,
        n: usize,
    ) -> Option<Vec<Expr>> {
        let e = crate::offset::instantiate_mvars_if_mvar_app(m, e);
        app_args(&e, name, n)
    }
}
