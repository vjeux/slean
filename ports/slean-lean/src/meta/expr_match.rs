//! `match_expr` and `let_expr` on expressions, as they elaborate: `e.cleanupAnnotations`, then the
//! application spine, each function cleaned with `appFnCleanup` (`src/Lean/Meta/Match/MatchExpr`
//! patterns; `Expr.cleanupAnnotations` and `Expr.appFnCleanup` are Lean's compiled functions).

/// The matching on lean-types' handles.
pub mod safe {
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::{Expr, ExprView};

    /// `Expr.cleanupAnnotations` borrowed (slean-data's port of Lean/Expr.lean, called directly:
    /// the spine walk borrows each function along it instead of owning one per step).
    use crate::data::vocab::expr2::cleanup_annotations_ref as cleanup;

    /// The most arguments a [`SpineRef`] keeps: patterns of at most this many arguments.
    pub const SPINE_ARGS: usize = 12;

    /// A term's application spine as `match_expr` walks it (`cleanupAnnotations` on the term and
    /// on every function prefix), its arguments borrowed in order, without allocating: the walk
    /// a `match_expr` with several alternatives shares, each alternative then a test of the head
    /// and the argument count ([`SpineRef::app_of`]) where each [`app_args`] call walked the
    /// spine again. A spine of more than [`SPINE_ARGS`] arguments matches no pattern (the walk
    /// stops there).
    pub struct SpineRef<'a> {
        head: &'a Expr,
        args: [&'a Expr; SPINE_ARGS],
        /// The number of arguments, `SPINE_ARGS + 1` for any longer spine.
        n: usize,
    }

    impl<'a> SpineRef<'a> {
        /// The spine of `e`.
        pub fn of(e: &'a Expr) -> Self {
            let mut args: [&'a Expr; SPINE_ARGS] = [e; SPINE_ARGS];
            let mut n = 0;
            let mut f = cleanup(e);
            while let ExprView::App { r#fn, arg } = f.view() {
                if n == SPINE_ARGS {
                    // longer than any pattern: matches none
                    return SpineRef {
                        head: f,
                        args,
                        n: SPINE_ARGS + 1,
                    };
                }
                args[n] = arg;
                n += 1;
                f = cleanup(r#fn);
            }
            args[..n].reverse();
            SpineRef { head: f, args, n }
        }

        /// The constant at the head and its arguments; `None` for another head and for a spine longer
        /// than any pattern.
        #[inline]
        pub fn const_app(&self) -> Option<(&'a Name, &[&'a Expr])> {
            match self.head.view() {
                ExprView::Const { decl_name, .. } if self.n <= SPINE_ARGS => {
                    Some((decl_name, &self.args[..self.n]))
                }
                _ => None,
            }
        }

        /// The pattern `name a₁ … aₙ` ([`app_args`]'s answer, borrowed): the arguments when the
        /// head is the constant `name` applied to exactly `n` of them.
        #[inline]
        pub fn app_of(&self, name: &Name, n: usize) -> Option<&[&'a Expr]> {
            debug_assert!(
                n <= SPINE_ARGS,
                "a pattern of more than SPINE_ARGS arguments"
            );
            (self.n == n && is_const_of(self.head, name)).then(|| &self.args[..n])
        }
    }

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

    /// [`spine`] of `instantiateMVarsIfMVarApp e`: what a `match_expr e with` that is a `do`
    /// element (`meta := true`, the default) matches its patterns on.
    pub fn spine_m(m: &mut crate::meta::basic::MetaM<'_>, e: &Expr) -> (Expr, Vec<Expr>) {
        spine(&crate::meta::offset::instantiate_mvars_if_mvar_app_ref(
            m, e,
        ))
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
        m: &mut crate::meta::basic::MetaM<'_>,
        e: &Expr,
        name: &Name,
        n: usize,
    ) -> Option<Vec<Expr>> {
        let e = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, e);
        app_args(&e, name, n)
    }
}
