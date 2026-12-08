//! `match_expr` and `let_expr` on expressions, as they elaborate: `e.cleanupAnnotations`, then the
//! application spine, each function cleaned with `appFnCleanup` (`src/Lean/Meta/Match/MatchExpr`
//! patterns; `Expr.cleanupAnnotations` and `Expr.appFnCleanup` are Lean's compiled functions).

use slean_leanobj::compiled::O;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

unsafe extern "C" {
    fn l_Lean_Expr_cleanupAnnotations(e: O) -> O;
    fn l_Lean_Expr_appFnCleanup___redArg(e: O) -> O;
}

/// The head of `e`'s application spine and its arguments, in order.
pub fn spine(e: &ObjRef) -> (ObjRef, Vec<ObjRef>) {
    unsafe {
        let mut f = ObjRef::from_owned(l_Lean_Expr_cleanupAnnotations(e.clone().into_raw()));
        let mut args = Vec::new();
        // `Expr.app` is constructor 5.
        while lean_obj_tag(f.raw()) == 5 {
            args.push(f.field(1).clone());
            f = ObjRef::from_owned(l_Lean_Expr_appFnCleanup___redArg(f.into_raw()));
        }
        args.reverse();
        (f, args)
    }
}

/// Whether `head` is the constant `name` (`Expr.isConstOf`).
pub fn is_const_of(head: &ObjRef, name: O) -> bool {
    // `Expr.const` is constructor 4.
    unsafe { lean_obj_tag(head.raw()) == 4 && lean_name_eq(head.field(0).raw(), name) != 0 }
}

/// The pattern `name a₁ … aₙ`: the arguments when `head` is `name` applied to exactly `n`.
pub fn app_of<'a>(head: &ObjRef, args: &'a [ObjRef], name: O, n: usize) -> Option<&'a [ObjRef]> {
    (args.len() == n && is_const_of(head, name)).then_some(args)
}

/// The same matching on lean-types' handles (SAFETY.md).
pub mod safe {
    use lean_types::init::prelude::Name;
    use lean_types::lean::expr::{Expr, ExprView};

    lean_obj::import! {
        /// `Expr.cleanupAnnotations`.
        pub fn cleanup_annotations(e: Expr) -> Expr = "l_Lean_Expr_cleanupAnnotations";
        /// `Expr.appFnCleanup` (its proof argument erased).
        pub fn app_fn_cleanup(e: Expr) -> Expr = "l_Lean_Expr_appFnCleanup___redArg";
    }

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
}
