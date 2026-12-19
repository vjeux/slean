//! Lean/Util/FindLevelMVar.lean: the first universe metavariable satisfying `p`, skipping
//! subterms and levels without metavariables. The order is Lean's composition order: a
//! constant's levels from the last, `max`/`imax` from the second argument.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::{Level, LevelApi, LevelMVarId as LMVarId, LevelView};
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `Level.hasMVar`: bit 32 of the cached data.
fn level_has_mvar(u: &Level) -> bool {
    (u.data() >> 32) & 1 == 1
}

fn visit_(p: &Closure, e: &Expr, s: &mut Option<LMVarId>) {
    if s.is_some() || !e.has_level_mvar() {
        return;
    }
    main_(p, e, s);
}

fn main_(p: &Closure, e: &Expr, s: &mut Option<LMVarId>) {
    match e.view() {
        ExprView::Sort { u } => visit_level_(p, u, s),
        // `ls.foldr (init := id) fun l acc => visitLevel p l ∘ acc`: the last level first.
        ExprView::Const { us, .. } => {
            let ls: Vec<&Level> = us.iter().collect();
            for l in ls.into_iter().rev() {
                visit_level_(p, l, s);
            }
        }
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
        ExprView::Proj { r#struct, .. } => visit_(p, r#struct, s),
        _ => {}
    }
}

fn visit_level_(p: &Closure, l: &Level, s: &mut Option<LMVarId>) {
    if s.is_some() || !level_has_mvar(l) {
        return;
    }
    main_level_(p, l, s);
}

fn main_level_(p: &Closure, l: &Level, s: &mut Option<LMVarId>) {
    match l.view() {
        LevelView::Succ { a0 } => visit_level_(p, a0, s),
        // `visitLevel p l₁ ∘ visitLevel p l₂`: the second first.
        LevelView::Max { a0, a1 } | LevelView::Imax { a0, a1 } => {
            visit_level_(p, a1, s);
            visit_level_(p, a0, s);
        }
        LevelView::Mvar { a0 } => {
            if p.apply1(a0.clone().into_obj()).unbox() == Some(1) {
                *s = Some(a0.clone());
            }
        }
        _ => {}
    }
}

/// `visit p e s`.
#[lean_obj::lean_export("Lean.FindLevelMVar.visit")]
pub fn visit(p: Obj, e: Expr, s: LOption<LMVarId>) -> LOption<LMVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    visit_(&p, &e, &mut st);
    LOption::from_option(st)
}
/// `main p e s`.
#[lean_obj::lean_export("Lean.FindLevelMVar.main")]
pub fn main(p: Obj, e: Expr, s: LOption<LMVarId>) -> LOption<LMVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    main_(&p, &e, &mut st);
    LOption::from_option(st)
}
/// `visitLevel p l s`.
#[lean_obj::lean_export("Lean.FindLevelMVar.visitLevel", boxed)]
pub fn visit_level(p: Obj, l: Level, s: &LOption<LMVarId>) -> LOption<LMVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    visit_level_(&p, &l, &mut st);
    LOption::from_option(st)
}
/// `mainLevel p l s`.
#[lean_obj::lean_export("Lean.FindLevelMVar.mainLevel", boxed)]
pub fn main_level(p: Obj, l: Level, s: &LOption<LMVarId>) -> LOption<LMVarId> {
    let p = Closure::from_obj(p);
    let mut st = s.get().cloned();
    main_level_(&p, &l, &mut st);
    LOption::from_option(st)
}
/// `Expr.findLevelMVar? e p`: `main p e none`.
#[lean_obj::lean_export("Lean.Expr.findLevelMVar?")]
pub fn find_level_mvar_q(e: Expr, p: Obj) -> LOption<LMVarId> {
    let p = Closure::from_obj(p);
    let mut st = None;
    main_(&p, &e, &mut st);
    LOption::from_option(st)
}
