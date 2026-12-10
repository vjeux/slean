//! Lean/ToExpr.lean: `Name.toExprAux`, the `ToExpr Name` instance's expression (a `Name.mkStrN`
//! application for up to eight string components, else `Name.str`/`Name.num` applications).

use super::expr::{mk_app_n, mk_app2, mk_const, mk_nat_lit, mk_str_lit};
use lean_obj::{LArray, LString};
use lean_types::List;
use lean_types::init::prelude::{Name, NameApi, NameView};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

fn c(s: &str) -> Expr {
    mk_const(super::closed::mk_name(s), List::nil())
}
/// `Name.toExprAux.isSimple n sz`.
fn is_simple(n: &Name, sz: usize) -> bool {
    match n.view() {
        NameView::Anonymous => 0 < sz && sz <= 8,
        NameView::Str { pre, .. } => is_simple(pre, sz + 1),
        _ => false,
    }
}
/// `Name.toExprAux.go`.
fn go(n: &Name) -> Expr {
    match n.view() {
        NameView::Str { pre, str } => mk_app2(c("Lean.Name.str"), go(pre), mk_str_lit(str.clone())),
        NameView::Num { pre, i } => mk_app2(c("Lean.Name.num"), go(pre), mk_nat_lit(i.clone())),
        _ => c("Lean.Name.anonymous"),
    }
}
/// `Name.toExprAux n`.
pub fn name_to_expr_aux(n: Name) -> Expr {
    let n = &n;
    if !is_simple(n, 0) {
        return go(n);
    }
    // `mkStr n 0 #[]`: the components pushed innermost-last, then reversed.
    let mut args: Vec<Expr> = Vec::new();
    let mut cur = n;
    while let NameView::Str { pre, str } = cur.view() {
        args.push(mk_str_lit(str.clone()));
        cur = pre;
    }
    let f = mk_const(
        Name::str(
            super::closed::mk_name("Lean.Name"),
            LString::new(&format!("mkStr{}", args.len())),
        ),
        List::nil(),
    );
    args.reverse();
    mk_app_n(f, &LArray::from_vec(args))
}

/// `instToExprInt.mkNat n`: `@OfNat.ofNat Int (rawNatLit n) (instOfNat (rawNatLit n))`.
pub fn inst_to_expr_int_mk_nat(n: lean_obj::Nat) -> lean_types::lean::expr::Expr {
    use crate::vocab::expr::{mk_app3, mk_const, mk_raw_nat_lit};
    let name = |s: &str| {
        s.split('.')
            .fold(lean_types::init::prelude::Name::anonymous(), |n, p| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(p))
            })
    };
    let zero = lean_calls::lean::level::LEVEL_ZERO.get().clone();
    let r = mk_raw_nat_lit(n);
    let of_nat = mk_const(name("OfNat.ofNat"), lean_types::List::from_vec(vec![zero]));
    let int = mk_const(name("Int"), lean_types::List::nil());
    let inst = lean_types::lean::expr::Expr::app(
        mk_const(name("instOfNat"), lean_types::List::nil()),
        r.clone(),
    );
    mk_app3(of_nat, int, r, inst)
}
