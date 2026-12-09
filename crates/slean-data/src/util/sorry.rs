//! Lean/Util/Sorry.lean: recognizing `sorryAx` applications.

use lean_calls::lean::expr as lexpr;
use lean_obj::{Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;
use std::collections::HashSet;

fn name(s: &str) -> Name {
    s.split('.').fold(Name::anonymous(), |n, p| {
        Name::str(n, lean_obj::LString::new(p))
    })
}

/// `e.isAppOf ``sorryAx`.
fn is_sorry_app(e: &Expr) -> bool {
    lexpr::is_app_of(e, &name("sorryAx"))
}

/// `sorryAx _ b ..` with `b` the constant `c`.
fn is_sorry_with(e: &Expr, c: &str) -> bool {
    if !is_sorry_app(e) {
        return false;
    }
    let n = lexpr::get_app_num_args(e);
    n >= Nat::from_u64(2)
        && lexpr::is_const_of(&lexpr::get_arg_bang(e, &Nat::from_u64(1), &n), &name(c))
}

/// `Expr.isSorry e`.
pub fn is_sorry(e: &Expr) -> bool {
    is_sorry_app(e)
}
/// `Expr.isSyntheticSorry e`.
pub fn is_synthetic_sorry(e: &Expr) -> bool {
    is_sorry_with(e, "Bool.true")
}
/// `Expr.isNonSyntheticSorry e`.
pub fn is_non_synthetic_sorry(e: &Expr) -> bool {
    is_sorry_with(e, "Bool.false")
}

/// Whether some subterm satisfies `p` (`e.find? p |>.isSome`; each shared subterm visited once).
fn any_subterm(e: &Expr, p: &impl Fn(&Expr) -> bool) -> bool {
    fn go(e: &Expr, p: &impl Fn(&Expr) -> bool, seen: &mut HashSet<usize>) -> bool {
        if !seen.insert(e.as_obj().addr()) {
            return false;
        }
        if p(e) {
            return true;
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => go(binder_type, p, seen) || go(body, p, seen),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r#type, p, seen) || go(value, p, seen) || go(body, p, seen),
            ExprView::App { r#fn, arg } => go(r#fn, p, seen) || go(arg, p, seen),
            ExprView::Mdata { expr, .. } => go(expr, p, seen),
            ExprView::Proj { r#struct, .. } => go(r#struct, p, seen),
            _ => false,
        }
    }
    go(e, p, &mut HashSet::new())
}
/// `Expr.hasSorry e`.
pub fn has_sorry(e: &Expr) -> bool {
    let c = name("sorryAx");
    any_subterm(e, &|x| lexpr::is_const_of(x, &c))
}
/// `Expr.hasSyntheticSorry e`.
pub fn has_synthetic_sorry(e: &Expr) -> bool {
    any_subterm(e, &is_synthetic_sorry)
}
/// `Expr.hasNonSyntheticSorry e`.
pub fn has_non_synthetic_sorry(e: &Expr) -> bool {
    any_subterm(e, &is_non_synthetic_sorry)
}
