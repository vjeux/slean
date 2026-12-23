//! Lean/Util/Recognizers.lean: recognizers of applications of known constants, of arrows and of
//! list, array and `Name` literals.

use crate::data::vocab::closed;
use lean_obj::{LString, Nat, Value};
use lean_types::expr_data::ExprDataApi;
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;

fn none<T: Value>() -> LOption<T> {
    LOption::from_option(None)
}
fn some<T: Value>(x: T) -> LOption<T> {
    LOption::from_option(Some(x))
}
fn pair<A: Value, B: Value>(a: A, b: B) -> Prod<A, B> {
    Prod::new(a, b)
}

/// `Expr.isAppOfArity e f n`: `f` applied to exactly `n` arguments.
fn is_app_of_arity(e: &Expr, f: &Name, n: usize) -> bool {
    match e.view() {
        ExprView::Const { decl_name, .. } => n == 0 && decl_name == f,
        ExprView::App { r#fn, .. } => n > 0 && is_app_of_arity(r#fn, f, n - 1),
        _ => false,
    }
}
/// `Expr.isAppOfArity'`: the same through metadata.
fn is_app_of_arity_mdata(e: &Expr, f: &Name, n: usize) -> bool {
    match e.view() {
        ExprView::Mdata { expr, .. } => is_app_of_arity_mdata(expr, f, n),
        ExprView::Const { decl_name, .. } => n == 0 && decl_name == f,
        ExprView::App { r#fn, .. } => n > 0 && is_app_of_arity_mdata(r#fn, f, n - 1),
        _ => false,
    }
}
/// The function and argument of an application (`appFn!`, `appArg!`), after `skip` metadata
/// when `mdata` (`appFn!'`, `appArg!'`); only called on recognized applications.
fn app(e: &Expr, mdata: bool) -> (&Expr, &Expr) {
    match e.view() {
        ExprView::App { r#fn, arg } => (r#fn, arg),
        ExprView::Mdata { expr, .. } if mdata => app(expr, mdata),
        _ => unreachable!("a recognized application"),
    }
}
/// The last `n` arguments of a recognized application, first to last.
fn args(e: &Expr, n: usize) -> Vec<Expr> {
    let mut out = Vec::with_capacity(n);
    let mut e = e;
    for _ in 0..n {
        let (f, a) = app(e, false);
        out.push(a.clone());
        e = f;
    }
    out.reverse();
    out
}

/// `Expr.const? e`.
#[lean_obj::lean_export("Lean.Expr.const?", boxed)]
pub fn const_q(e: &Expr) -> LOption<Prod<Name, List<Level>>> {
    match e.view() {
        ExprView::Const { decl_name, us } => some(pair(decl_name.clone(), us.clone())),
        _ => none(),
    }
}
/// `Expr.app1? e fName`.
#[lean_obj::lean_export("Lean.Expr.app1?", boxed)]
pub fn app1_q(e: &Expr, f: &Name) -> LOption<Expr> {
    if is_app_of_arity(e, f, 1) {
        some(app(e, false).1.clone())
    } else {
        none()
    }
}
/// `Expr.app2? e fName`.
#[lean_obj::lean_export("Lean.Expr.app2?", boxed)]
pub fn app2_q(e: &Expr, f: &Name) -> LOption<Prod<Expr, Expr>> {
    if is_app_of_arity(e, f, 2) {
        let [a, b]: [Expr; 2] = args(e, 2).try_into().unwrap();
        some(pair(a, b))
    } else {
        none()
    }
}
/// `Expr.app3? e fName`.
#[lean_obj::lean_export("Lean.Expr.app3?", boxed)]
pub fn app3_q(e: &Expr, f: &Name) -> LOption<Prod<Expr, Prod<Expr, Expr>>> {
    if is_app_of_arity(e, f, 3) {
        let [a, b, c]: [Expr; 3] = args(e, 3).try_into().unwrap();
        some(pair(a, pair(b, c)))
    } else {
        none()
    }
}
/// `Expr.app4? e fName`.
#[lean_obj::lean_export("Lean.Expr.app4?", boxed)]
pub fn app4_q(e: &Expr, f: &Name) -> LOption<Prod<Expr, Prod<Expr, Prod<Expr, Expr>>>> {
    if is_app_of_arity(e, f, 4) {
        let [a, b, c, d]: [Expr; 4] = args(e, 4).try_into().unwrap();
        some(pair(a, pair(b, pair(c, d))))
    } else {
        none()
    }
}
/// `Expr.eq? p`.
#[lean_obj::lean_export("Lean.Expr.eq?", boxed)]
pub fn eq_q(p: &Expr) -> LOption<Prod<Expr, Prod<Expr, Expr>>> {
    app3_q(p, closed::EQ.get())
}
/// `Expr.ne? p`.
#[lean_obj::lean_export("Lean.Expr.ne?", boxed)]
pub fn ne_q(p: &Expr) -> LOption<Prod<Expr, Prod<Expr, Expr>>> {
    app3_q(p, closed::NE.get())
}
/// `Expr.iff? p`.
#[lean_obj::lean_export("Lean.Expr.iff?", boxed)]
pub fn iff_q(p: &Expr) -> LOption<Prod<Expr, Expr>> {
    app2_q(p, closed::IFF.get())
}
/// `Expr.eqOrIff? p`: an equation's sides, else an `Iff`'s.
#[lean_obj::lean_export("Lean.Expr.eqOrIff?", boxed)]
pub fn eq_or_iff_q(p: &Expr) -> LOption<Prod<Expr, Expr>> {
    if is_app_of_arity(p, closed::EQ.get(), 3) {
        let [_, l, r]: [Expr; 3] = args(p, 3).try_into().unwrap();
        some(pair(l, r))
    } else {
        iff_q(p)
    }
}
/// `Expr.not? p`.
#[lean_obj::lean_export("Lean.Expr.not?", boxed)]
pub fn not_q(p: &Expr) -> LOption<Expr> {
    app1_q(p, closed::NOT.get())
}
/// `Expr.notNot? p`.
#[lean_obj::lean_export("Lean.Expr.notNot?", boxed)]
pub fn not_not_q(p: &Expr) -> LOption<Expr> {
    match not_q(p).get() {
        Some(q) => not_q(q),
        None => none(),
    }
}
/// `Expr.and? p`.
#[lean_obj::lean_export("Lean.Expr.and?", boxed)]
pub fn and_q(p: &Expr) -> LOption<Prod<Expr, Expr>> {
    app2_q(p, closed::AND.get())
}
/// `Expr.heq? p`.
#[lean_obj::lean_export("Lean.Expr.heq?", boxed)]
pub fn heq_q(p: &Expr) -> LOption<Prod<Expr, Prod<Expr, Prod<Expr, Expr>>>> {
    app4_q(p, closed::HEQ.get())
}
/// `Expr.natAdd? e`.
#[lean_obj::lean_export("Lean.Expr.natAdd?", boxed)]
pub fn nat_add_q(e: &Expr) -> LOption<Prod<Expr, Expr>> {
    app2_q(e, closed::NAT_ADD.get())
}
/// `Expr.arrow? e`: a non-dependent `forall`'s domain and body.
#[lean_obj::lean_export("Lean.Expr.arrow?", boxed)]
pub fn arrow_q(e: &Expr) -> LOption<Prod<Expr, Expr>> {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        } if body.loose_bvar_range() == 0 => some(pair(binder_type.clone(), body.clone())),
        _ => none(),
    }
}
/// `Expr.isEq e`.
#[lean_obj::lean_export("Lean.Expr.isEq", boxed)]
pub fn is_eq(e: &Expr) -> bool {
    is_app_of_arity(e, closed::EQ.get(), 3)
}
/// `Expr.isHEq e`.
#[lean_obj::lean_export("Lean.Expr.isHEq", boxed)]
pub fn is_heq(e: &Expr) -> bool {
    is_app_of_arity(e, closed::HEQ.get(), 4)
}
/// `Expr.isIte e`.
#[lean_obj::lean_export("Lean.Expr.isIte", boxed)]
pub fn is_ite(e: &Expr) -> bool {
    is_app_of_arity(e, closed::ITE.get(), 5)
}
/// `Expr.isDIte e`.
#[lean_obj::lean_export("Lean.Expr.isDIte", boxed)]
pub fn is_dite(e: &Expr) -> bool {
    is_app_of_arity(e, closed::DITE.get(), 5)
}
/// `Expr.listLit? e`: a list literal's element type and elements (through metadata).
#[lean_obj::lean_export("Lean.Expr.listLit?")]
pub fn list_lit_q(e: Expr) -> LOption<Prod<Expr, List<Expr>>> {
    let (nil, cons) = (closed::LIST_NIL.get(), closed::LIST_CONS.get());
    let mut acc: Vec<Expr> = Vec::new();
    let mut e = e;
    loop {
        if is_app_of_arity_mdata(&e, nil, 1) {
            let ty = app(&e, true).1.clone();
            return some(pair(ty, List::from_vec(acc)));
        } else if is_app_of_arity_mdata(&e, cons, 3) {
            let (f, tail) = app(&e, true);
            acc.push(app(f, true).1.clone());
            e = tail.clone();
        } else {
            return none();
        }
    }
}
/// `Expr.arrayLit? e`: `List.toArray` of a list literal.
#[lean_obj::lean_export("Lean.Expr.arrayLit?", boxed)]
pub fn array_lit_q(e: &Expr) -> LOption<Prod<Expr, List<Expr>>> {
    if is_app_of_arity_mdata(e, closed::LIST_TO_ARRAY.get(), 2) {
        list_lit_q(app(e, true).1.clone())
    } else {
        none()
    }
}
/// `Expr.prod? e`.
#[lean_obj::lean_export("Lean.Expr.prod?", boxed)]
pub fn prod_q(e: &Expr) -> LOption<Prod<Expr, Expr>> {
    app2_q(e, closed::PROD.get())
}

/// A string literal's value.
fn str_lit(e: &Expr) -> Option<&LString> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::StrVal { val } => Some(val),
            _ => None,
        },
        _ => None,
    }
}
/// The head constant and the arguments of an application, first to last.
fn head_args(e: &Expr) -> (Option<&Name>, Vec<&Expr>) {
    let mut out = Vec::new();
    let mut e = e;
    while let ExprView::App { r#fn, arg } = e.view() {
        out.push(arg);
        e = r#fn;
    }
    out.reverse();
    match e.view() {
        ExprView::Const { decl_name, .. } => (Some(decl_name), out),
        _ => (None, out),
    }
}
/// `Expr.name? e`: the `Name` a `Name` literal builds (`Name.anonymous`, `Name.str`, `Name.num`,
/// `Name.mkStr1` … `Name.mkStr8`).
#[lean_obj::lean_export("Lean.Expr.name?")]
pub fn name_q(e: Expr) -> LOption<Name> {
    LOption::from_option(name_of(&e))
}
fn name_of(e: &Expr) -> Option<Name> {
    let (head, args) = head_args(e);
    let head = head?;
    let s = |n: &str| Name::str(lean_name!("Lean.Name"), LString::new(n));
    if args.is_empty() {
        return (head == &s("anonymous")).then(Name::anonymous);
    }
    if head == &s("str") && args.len() == 2 {
        let v = str_lit(args[1])?;
        return name_of(args[0]).map(|n| Name::str(n, v.clone()));
    }
    if head == &s("num") && args.len() == 2 {
        let i: Nat = crate::data::vocab::expr::raw_nat_lit_q(args[1].clone())
            .get()
            .cloned()
            .or_else(|| {
                crate::data::vocab::expr2::nat_q(args[1].clone())
                    .get()
                    .cloned()
            })?;
        return name_of(args[0]).map(|n| Name::num(n, i));
    }
    let k = args.len();
    if (1..=8).contains(&k) && head == &s(&format!("mkStr{k}")) {
        let parts: Option<Vec<&LString>> = args.iter().map(|a| str_lit(a)).collect();
        return parts.map(|ps| {
            ps.into_iter()
                .fold(Name::anonymous(), |n, p| Name::str(n, p.clone()))
        });
    }
    None
}
