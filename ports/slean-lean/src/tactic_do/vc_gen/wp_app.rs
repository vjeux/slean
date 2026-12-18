//! `Lean.Elab.Tactic.VCGen.WPApp` (`Lean/Elab/Tactic/VCGen/WPApp.lean`): the metadata of a goal
//! whose right-hand side is a `wp` application.

use crate::tactic_do::util::{get_app_args, get_app_fn, is_const_of};
use crate::tactic_do_name;
use lean_obj::LArray;
use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;

tactic_do_name! { STD_WP_WP = "Std.WP.WP.wp" }

/// `info.args[i]!`.
fn arg(info: &WPApp, i: usize) -> Expr {
    info.args()
        .get(i)
        .cloned()
        .unwrap_or_else(crate::tactic::calls::default_expr)
}

/// `WPApp.Prog info`: the program type argument of `wp`.
pub fn prog_ty(info: &WPApp) -> Expr {
    arg(info, 0)
}

/// `WPApp.M info`: the monad of an `m α`-shaped program type (the type itself otherwise).
pub fn m(info: &WPApp) -> Expr {
    let a = arg(info, 0);
    match a.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => a,
    }
}

/// `WPApp.Value info`.
pub fn value(info: &WPApp) -> Expr {
    arg(info, 1)
}

/// `WPApp.Pred info`.
pub fn pred(info: &WPApp) -> Expr {
    arg(info, 2)
}

/// `WPApp.EPosts info`.
pub fn eposts(info: &WPApp) -> Expr {
    arg(info, 3)
}

/// `WPApp.instAL info`: the `Assertion Pred` instance argument of `wp`.
pub fn inst_al(info: &WPApp) -> Expr {
    arg(info, 4)
}

/// `WPApp.instWP info`.
pub fn inst_wp(info: &WPApp) -> Expr {
    arg(info, 6)
}

/// `WPApp.prog info`: the program expression.
pub fn prog(info: &WPApp) -> Expr {
    arg(info, 7)
}

/// `WPApp.post info`.
pub fn post(info: &WPApp) -> Expr {
    arg(info, 8)
}

/// `e.stripArgsN n`.
pub fn strip_args_n(e: &Expr, n: usize) -> Expr {
    let mut e = e;
    for _ in 0..n {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            _ => break,
        }
    }
    e.clone()
}

/// `WPApp.wp info`: the `wp` application before the excess state arguments.
pub fn wp(info: &WPApp) -> Expr {
    strip_args_n(info.expr(), info.excess_args().len())
}

/// `isWPApp? rhs`: the `wp` metadata of `rhs`.
pub fn is_wp_app_q(rhs: &Expr) -> Option<WPApp> {
    let head = get_app_fn(rhs);
    let args = get_app_args(rhs);
    if is_const_of(head, STD_WP_WP.get()) && args.len() >= 10 {
        Some(WPApp::mk(
            rhs.clone(),
            head.clone(),
            LArray::from_vec(args[..10].to_vec()),
            LArray::from_vec(args[10..].to_vec()),
        ))
    } else {
        None
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.Prog", boxed)]
    pub fn prog_ty(info: &WPApp) -> Expr {
        super::prog_ty(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.M", boxed)]
    pub fn m(info: &WPApp) -> Expr {
        super::m(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.Value", boxed)]
    pub fn value(info: &WPApp) -> Expr {
        super::value(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.Pred", boxed)]
    pub fn pred(info: &WPApp) -> Expr {
        super::pred(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.EPosts", boxed)]
    pub fn eposts(info: &WPApp) -> Expr {
        super::eposts(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.instAL", boxed)]
    pub fn inst_al(info: &WPApp) -> Expr {
        super::inst_al(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.instWP", boxed)]
    pub fn inst_wp(info: &WPApp) -> Expr {
        super::inst_wp(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.prog", boxed)]
    pub fn prog(info: &WPApp) -> Expr {
        super::prog(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.post", boxed)]
    pub fn post(info: &WPApp) -> Expr {
        super::post(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.WPApp.wp", boxed)]
    pub fn wp(info: &WPApp) -> Expr {
        super::wp(info)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.isWPApp?")]
    pub fn is_wp_app_q(rhs: Expr) -> LOption<WPApp> {
        LOption::from_option(super::is_wp_app_q(&rhs))
    }
}
