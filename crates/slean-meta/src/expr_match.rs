//! `match_expr` and `let_expr` on expressions, as they elaborate: `e.cleanupAnnotations`, then the
//! application spine, each function cleaned with `appFnCleanup` (`src/Lean/Meta/Match/MatchExpr`
//! patterns; `Expr.cleanupAnnotations` and `Expr.appFnCleanup` are Lean's compiled functions).

/// The matching on lean-types' handles.
pub mod safe {
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::{Expr, ExprView};

    /// `Expr.cleanupAnnotations` borrowed (slean-data's port of Lean/Expr.lean, called directly:
    /// the spine walk borrows each function along it instead of owning one per step).
    use slean_data::vocab::expr2::cleanup_annotations_ref as cleanup;

    /// The head of `e`'s application spine and its arguments, in order.
    pub fn spine(e: &Expr) -> (Expr, Vec<Expr>) {
        let (f, args) = spine_ref(e);
        (f.clone(), args.into_iter().cloned().collect())
    }

    /// [`spine`] borrowed: the head and the arguments as references into `e` (no reference count
    /// touched; `match_expr`'s compiled code reads the fields in place).
    pub fn spine_ref(e: &Expr) -> (&Expr, Vec<&Expr>) {
        let mut f = cleanup(e);
        let mut args = Vec::new();
        while let ExprView::App { r#fn, arg } = f.view() {
            args.push(arg);
            // `appFnCleanup`: the function, without annotations
            f = cleanup(r#fn);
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
        // Borrowed along the spine: a term that is not the pattern costs no reference count and
        // no allocation (the head and the arity are checked first; the arguments are collected
        // only for a match, by a second walk).
        let mut f = cleanup(e);
        let mut k = 0;
        while let ExprView::App { r#fn, .. } = f.view() {
            if k == n {
                return None;
            }
            k += 1;
            f = cleanup(r#fn);
        }
        if k != n || !is_const_of(f, name) {
            return None;
        }
        let mut args: Vec<Expr> = Vec::with_capacity(n);
        let mut f = cleanup(e);
        while let ExprView::App { r#fn, arg } = f.view() {
            args.push(arg.clone());
            f = cleanup(r#fn);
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
        let e = crate::offset::instantiate_mvars_if_mvar_app_ref(m, e);
        app_args(&e, name, n)
    }
}
