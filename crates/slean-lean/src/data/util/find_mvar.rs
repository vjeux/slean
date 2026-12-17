//! Lean/Util/FindMVar.lean: the first expression metavariable satisfying `p`, depth first and
//! left to right, skipping subterms without metavariables.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

fn visit_(p: &Closure, e: &Expr, s: &mut Option<MVarId>) {
    if s.is_some() || !e.has_expr_mvar() {
        return;
    }
    main_(p, e, s);
}

fn main_(p: &Closure, e: &Expr, s: &mut Option<MVarId>) {
    match e.view() {
        ExprView::Proj { r#struct, .. } => visit_(p, r#struct, s),
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            visit_(p, binder_type, s);
            visit_(p, body, s);
        }
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            visit_(p, r#type, s);
            visit_(p, value, s);
            visit_(p, body, s);
        }
        ExprView::App { r#fn, arg } => {
            visit_(p, r#fn, s);
            visit_(p, arg, s);
        }
        ExprView::Mdata { expr, .. } => visit_(p, expr, s),
        ExprView::Mvar { mvar_id } => {
            if s.is_none() && p.apply1(mvar_id.clone().into_obj()).unbox() == Some(1) {
                *s = Some(mvar_id.clone());
            }
        }
        _ => {}
    }
}

/// `visit p e s`.
#[lean_obj::lean_export("Lean.FindMVar.visit", boxed)]
pub fn visit(p: Obj, e: Expr, s: &LOption<MVarId>) -> LOption<MVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    visit_(&p, &e, &mut st);
    LOption::from_option(st)
}
/// `main p e s`.
#[lean_obj::lean_export("Lean.FindMVar.main", boxed)]
pub fn main(p: Obj, e: Expr, s: &LOption<MVarId>) -> LOption<MVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    main_(&p, &e, &mut st);
    LOption::from_option(st)
}
/// `Expr.findMVar? e p`: `main p e none`.
#[lean_obj::lean_export("Lean.Expr.findMVar?")]
pub fn find_mvar_q(e: Expr, p: Obj) -> LOption<MVarId> {
    let p = Closure::from_obj(p);
    let mut st = None;
    main_(&p, &e, &mut st);
    LOption::from_option(st)
}
