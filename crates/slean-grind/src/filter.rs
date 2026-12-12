//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Filter.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): the filters of `grind`'s interactive commands, evaluated on a term.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; entries from
//! export!.

use crate::handles::Res;
use lean_calls::lean::meta::tactic::grind::types::{already_internalized, grind_get_generation};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::tactic::grind::filter::{Filter, FilterView};
use lean_types::monad::GoalM;
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;
use std::collections::HashSet;

name! {
    EQ = "Eq",
}

/// `getGen e`: `e`'s generation, or the larger of an equality's sides' when `e` is not
/// internalized.
pub fn get_gen(g: &mut GoalM<'_>, e: Expr) -> Res<Nat> {
    if already_internalized(g, &e)? {
        return grind_get_generation(g, &e);
    }
    let (head, args) = spine(&e);
    match app_of(&head, &args, EQ.get(), 3) {
        Some([_, lhs, rhs]) => {
            let a = grind_get_generation(g, lhs)?;
            let b = grind_get_generation(g, rhs)?;
            Ok(if a > b { a } else { b })
        }
        _ => Ok(Nat::small(0)),
    }
}

/// `(e.find? p).isSome`: some subterm of `e` satisfies `p` (each shared subterm visited once).
fn any_subterm(e: &Expr, p: impl Fn(&Expr) -> bool) -> bool {
    let mut seen: HashSet<usize> = HashSet::new();
    let mut todo = vec![e.clone()];
    while let Some(t) = todo.pop() {
        if !seen.insert(t.obj().addr()) {
            continue;
        }
        if p(&t) {
            return true;
        }
        match t.view() {
            ExprView::App { r#fn, arg } => {
                todo.push(arg.clone());
                todo.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                todo.push(body.clone());
                todo.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                todo.push(body.clone());
                todo.push(value.clone());
                todo.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } => todo.push(expr.clone()),
            ExprView::Proj { r#struct, .. } => todo.push(r#struct.clone()),
            _ => {}
        }
    }
    false
}

fn is_const_of(e: &Expr, n: &Name) -> bool {
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == n)
}

fn is_fvar_of(e: &Expr, id: &FVarId) -> bool {
    matches!(e.view(), ExprView::Fvar { fvar_id } if fvar_id == id)
}

/// `Filter.eval filter e`.
pub fn filter_eval(g: &mut GoalM<'_>, filter: &Filter, e: Expr) -> Res<bool> {
    match filter.view() {
        FilterView::True => Ok(true),
        FilterView::And { a, b } => Ok(filter_eval(g, a, e.clone())? && filter_eval(g, b, e)?),
        FilterView::Or { a, b } => Ok(filter_eval(g, a, e.clone())? || filter_eval(g, b, e)?),
        FilterView::Not { a } => Ok(!filter_eval(g, a, e)?),
        FilterView::Const { decl_name } => Ok(any_subterm(&e, |t| is_const_of(t, decl_name))),
        FilterView::Fvar { fvar_id } => Ok(any_subterm(&e, |t| is_fvar_of(t, fvar_id))),
        FilterView::Gen { pred } => {
            let generation = get_gen(g, e)?;
            let r = Closure::cast_ref(pred).apply1(generation.into_obj());
            Ok(r.unbox() == Some(1))
        }
    }
}

/// `Filter.eval`'s C entry signature (`filter` owned).
pub fn entry_filter_eval(g: &mut GoalM<'_>, filter: Filter, e: Expr) -> Res<bool> {
    filter_eval(g, &filter, e)
}

/// `Filter.eval.go e filter`'s C entry signature (the `where` helper, `e` captured first).
pub fn entry_filter_eval_go(g: &mut GoalM<'_>, e: Expr, filter: Filter) -> Res<bool> {
    filter_eval(g, &filter, e)
}
