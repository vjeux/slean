//! Port of Lean v4.37.0's `src/Init/Data/AC.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! `ac_rfl`'s normalization of an associative (commutative, idempotent) operation's expression, a
//! list of variables, and its evaluation back. The operation's properties come from a
//! `ContextInformation` instance and the evaluation from an `EvalInformation` one: records of
//! closures, applied here.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::init::data::ac::{
    ContextInformation, ContextInformationApi as _, EvalInformation, EvalInformationApi as _, Expr,
    ExprView,
};
use lean_types::prelude::*;

fn apply1(f: &Obj, a: Obj) -> Obj {
    Closure::from_obj(f.clone()).into_apply1(a)
}

fn apply2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f.clone()).into_apply2(a, b)
}

fn apply3(f: &Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    Closure::from_obj(f.clone()).into_apply3(a, b, c)
}

fn bool_of(o: Obj) -> bool {
    o.unbox() == Some(1)
}

/// `Expr.toList e`: the variables, left to right.
#[lean_obj::lean_export("Lean.Data.AC.Expr.toList", boxed)]
pub fn expr_to_list(e: &Expr) -> List<Nat> {
    fn go(e: &Expr, out: &mut Vec<Nat>) {
        match e.view() {
            ExprView::Var { x } => out.push(x.clone()),
            ExprView::Op { lhs, rhs } => {
                go(lhs, out);
                go(rhs, out);
            }
        }
    }
    let mut out = Vec::new();
    go(e, &mut out);
    List::from_vec(out)
}

/// `evalList β ctx xs`: `arbitrary ctx` for `[]`, else the variables combined from the right.
#[lean_obj::lean_export("Lean.Data.AC.evalList", erased = [0, 1], red_arg(x2, x3, x4), types(x2 = "lean_types::init::data::ac::EvalInformation<lean_obj::Obj, lean_obj::Obj>", x3 = "lean_obj::Obj"))]
pub fn eval_list<T0: Value, T1: Value>(
    inst: EvalInformation<T0, T1>,
    ctx: T0,
    xs: List<Nat>,
) -> T1 {
    let ctx = ctx.into_obj();
    let v: Vec<Nat> = xs.iter().cloned().collect();
    let eval_var = |x: Nat| apply2(inst.eval_var(), ctx.clone(), x.into_obj());
    let r = match v.split_last() {
        None => apply1(inst.arbitrary(), ctx.clone()),
        Some((last, init)) => init.iter().rev().fold(eval_var(last.clone()), |acc, x| {
            apply3(inst.eval_op(), ctx.clone(), eval_var(x.clone()), acc)
        }),
    };
    T1::from_obj(r)
}

/// `eval β ctx e`: `e` with its variables evaluated and its operations applied.
#[lean_obj::lean_export("Lean.Data.AC.eval", erased = [0, 1], red_arg(x2, x3, x4), types(x2 = "lean_types::init::data::ac::EvalInformation<lean_obj::Obj, lean_obj::Obj>", x3 = "lean_obj::Obj"))]
pub fn eval<T0: Value, T1: Value>(inst: EvalInformation<T0, T1>, ctx: T0, e: Expr) -> T1 {
    fn go(inst: &(Obj, Obj), ctx: &Obj, e: &Expr) -> Obj {
        match e.view() {
            ExprView::Var { x } => apply2(&inst.1, ctx.clone(), x.clone().into_obj()),
            ExprView::Op { lhs, rhs } => {
                let (l, r) = (go(inst, ctx, lhs), go(inst, ctx, rhs));
                apply3(&inst.0, ctx.clone(), l, r)
            }
        }
    }
    let fns = (inst.eval_op().clone(), inst.eval_var().clone());
    T1::from_obj(go(&fns, &ctx.into_obj(), &e))
}

/// `insert x xs`: `x` before the first element it is less than.
fn insert_vec(x: Nat, xs: &mut Vec<Nat>) {
    let i = xs.iter().position(|a| x < *a).unwrap_or(xs.len());
    xs.insert(i, x);
}

/// `insert x xs`.
#[lean_obj::lean_export("Lean.Data.AC.insert")]
pub fn insert(x: Nat, xs: List<Nat>) -> List<Nat> {
    let mut v: Vec<Nat> = xs.iter().cloned().collect();
    insert_vec(x, &mut v);
    List::from_vec(v)
}

/// `sort.loop acc xs`: the elements of `xs` inserted into `acc` one at a time.
#[lean_obj::lean_export("Lean.Data.AC.sort.loop")]
pub fn sort_loop(acc: List<Nat>, xs: List<Nat>) -> List<Nat> {
    let mut v: Vec<Nat> = acc.iter().cloned().collect();
    for x in xs.iter() {
        insert_vec(x.clone(), &mut v);
    }
    List::from_vec(v)
}

/// `sort xs`: insertion sort.
#[lean_obj::lean_export("Lean.Data.AC.sort")]
pub fn sort(xs: List<Nat>) -> List<Nat> {
    sort_loop(List::nil(), xs)
}

/// `mergeIdem.loop curr xs`: runs of equal adjacent elements merged.
#[lean_obj::lean_export("Lean.Data.AC.mergeIdem.loop")]
pub fn merge_idem_loop(curr: Nat, xs: List<Nat>) -> List<Nat> {
    let mut out = Vec::new();
    let mut curr = curr;
    for next in xs.iter() {
        if *next != curr {
            out.push(std::mem::replace(&mut curr, next.clone()));
        }
    }
    out.push(curr);
    List::from_vec(out)
}

/// `mergeIdem xs`.
#[lean_obj::lean_export("Lean.Data.AC.mergeIdem")]
pub fn merge_idem(xs: List<Nat>) -> List<Nat> {
    let mut it = xs.iter();
    match it.next() {
        None => List::nil(),
        Some(x) => {
            let x = x.clone();
            let rest = List::from_vec(it.cloned().collect());
            merge_idem_loop(x, rest)
        }
    }
}

/// `removeNeutrals.loop ctx xs`: the variables `isNeutral` does not hold of.
#[lean_obj::lean_export("Lean.Data.AC.removeNeutrals.loop", erased = [0], red_arg(x1, x2, x3), types(x1 = "lean_types::init::data::ac::ContextInformation<lean_obj::Obj>", x2 = "lean_obj::Obj"))]
pub fn remove_neutrals_loop<T0: Value>(
    info: ContextInformation<T0>,
    ctx: T0,
    xs: List<Nat>,
) -> List<Nat> {
    let ctx = ctx.into_obj();
    List::from_vec(
        xs.iter()
            .filter(|x| {
                !bool_of(apply2(
                    info.is_neutral(),
                    ctx.clone(),
                    (*x).clone().into_obj(),
                ))
            })
            .cloned()
            .collect(),
    )
}

/// `removeNeutrals ctx xs`: the neutral variables removed, the first kept if all are.
#[lean_obj::lean_export("Lean.Data.AC.removeNeutrals", erased = [0], red_arg(x1, x2, x3), types(x1 = "lean_types::init::data::ac::ContextInformation<lean_obj::Obj>", x2 = "lean_obj::Obj"))]
pub fn remove_neutrals<T0: Value>(
    info: ContextInformation<T0>,
    ctx: T0,
    xs: List<Nat>,
) -> List<Nat> {
    let Some(first) = xs.iter().next().cloned() else {
        return List::nil();
    };
    let ys = remove_neutrals_loop(info, ctx, xs);
    if ys.iter().next().is_none() {
        List::from_vec(vec![first])
    } else {
        ys
    }
}

/// `norm ctx e`: the variables of `e`, the neutral ones removed, sorted when the operation is
/// commutative and deduplicated when it is idempotent.
#[lean_obj::lean_export("Lean.Data.AC.norm", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed, types(x1 = "lean_types::init::data::ac::ContextInformation<lean_obj::Obj>", x2 = "lean_obj::Obj"))]
pub fn norm<T0: Value>(info: ContextInformation<T0>, ctx: T0, e: &Expr) -> List<Nat> {
    let ctx = ctx.into_obj();
    let xs = expr_to_list(e);
    let is_comm = bool_of(apply1(info.is_comm(), ctx.clone()));
    let is_idem = bool_of(apply1(info.is_idem(), ctx.clone()));
    let xs = remove_neutrals(info, T0::from_obj(ctx), xs);
    let xs = if is_comm { sort(xs) } else { xs };
    if is_idem { merge_idem(xs) } else { xs }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "ac/derived.rs"]
pub mod derived;
