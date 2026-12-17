//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Offset.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `Nat` expressions as a base plus a constant offset.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use crate::name;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use crate::sym::lit_values::{get_nat_value, lit_nat};
use lean_obj::{Nat, Obj};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::offset::{Offset, OffsetView};
use lean_types::prelude::*;

name! {
    OF_NAT = "OfNat.ofNat",
    NAT = "Nat",
    NAT_ZERO = "Nat.zero",
    NAT_SUCC = "Nat.succ",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
}

/// `Offset.inc o k'`.
pub fn inc(o: &Offset, k: &Nat) -> Offset {
    match o.view() {
        OffsetView::Num { k: k0 } => Offset::num(k0.add(k)),
        OffsetView::Add { e, k: k0 } => Offset::add(e.clone(), k0.add(k)),
    }
}

/// `evalNat? e`: the value of a closed `Nat` term built from literals, `Nat.zero`, `Nat.succ`
/// and `+ - * / %` (assuming the standard instances).
fn eval_nat(e: &Expr) -> Option<Nat> {
    match e.view() {
        ExprView::Lit { .. } => lit_nat(e),
        ExprView::Mdata { expr, .. } => eval_nat(expr),
        ExprView::Const { .. } => is_const_of(e, NAT_ZERO.get()).then(|| Nat::small(0)),
        ExprView::App { .. } | ExprView::Mvar { .. } => eval_nat_visit(e),
        _ => None,
    }
}

/// `evalNat?.visit e`.
fn eval_nat_visit(e: &Expr) -> Option<Nat> {
    let (head, args) = spine(e);
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return eval_nat(n);
    }
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return Some(eval_nat(a)?.add(&Nat::small(1)));
    }
    let ops: [(&Name, fn(&Nat, &Nat) -> Nat); 5] = [
        (HADD.get(), |a, b| a.add(b)),
        (HSUB.get(), |a, b| a.sub(b)),
        (HMUL.get(), |a, b| a.mul(b)),
        (HDIV.get(), |a, b| a.div(b)),
        (HMOD.get(), |a, b| a.modulo(b)),
    ];
    for (c, op) in ops {
        if let Some([_, _, _, _, a, b]) = app_of(&head, &args, c, 6) {
            let a = eval_nat(a)?;
            let b = eval_nat(b)?;
            return Some(op(&a, &b));
        }
    }
    None
}

/// `isOffset? e`: `Nat.succ a` or `a + k` over `Nat` with `k` a numeral.
pub fn is_offset_opt(e: &Expr) -> Option<Offset> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return Some(inc(&is_offset_get(a), &Nat::small(1)));
    }
    let [ty, _, _, _, a, b] = app_of(&head, &args, HADD.get(), 6)? else {
        unreachable!()
    };
    if !is_const_of(ty, NAT.get()) {
        return None;
    }
    let n = eval_nat(b)?;
    Some(inc(&is_offset_get(a), &n))
}

/// `isOffset?.get e`: `isOffset? e |>.getD (.add e 0)`.
fn is_offset_get(e: &Expr) -> Offset {
    is_offset_opt(e).unwrap_or_else(|| Offset::add(e.clone(), Nat::small(0)))
}

fn is_succ_or_add(decl_name: &Name) -> bool {
    decl_name == NAT_SUCC.get() || decl_name == HADD.get()
}

/// `isOffset?' declName p`.
pub fn is_offset_opt2(decl_name: &Name, p: &Expr) -> Option<Offset> {
    if !is_succ_or_add(decl_name) {
        return None;
    }
    is_offset_opt(p)
}

fn is_nat_type(e: &Expr) -> bool {
    is_const_of(e, NAT.get())
}

/// `isOffset e`.
pub fn is_offset(e: &Expr) -> bool {
    let (head, args) = spine(e);
    if app_of(&head, &args, NAT_SUCC.get(), 1).is_some() {
        return true;
    }
    match app_of(&head, &args, HADD.get(), 6) {
        Some([ty, _, _, _, _, b]) => is_nat_type(ty) && eval_nat(b).is_some(),
        _ => false,
    }
}

/// `isQuasiOffset p`: `a + k` over `Nat` with loose bound variables in `k`.
pub fn is_quasi_offset(p: &Expr) -> bool {
    let (head, args) = spine(p);
    match app_of(&head, &args, HADD.get(), 6) {
        Some([ty, _, _, _, _, k]) => {
            is_nat_type(ty) && crate::data::vocab::expr::has_loose_bvars(k)
        }
        _ => false,
    }
}

/// `isOffset' declName p`.
pub fn is_offset2(decl_name: &Name, p: &Expr) -> bool {
    is_succ_or_add(decl_name) && is_offset(p)
}

/// `toOffset e`.
pub fn to_offset(e: &Expr) -> Offset {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return inc(&to_offset(a), &Nat::small(1));
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        return match get_nat_value(b) {
            Some(n) => inc(&to_offset(a), &n),
            None => Offset::add(e.clone(), Nat::small(0)),
        };
    }
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return match lit_nat(n) {
            Some(n) => Offset::num(n),
            None => Offset::add(e.clone(), Nat::small(0)),
        };
    }
    Offset::add(e.clone(), Nat::small(0))
}

/// `isNatExpr e`: a numeral, `Nat.succ`, or an arithmetic operation whose result type is `Nat`.
fn is_nat_expr(e: &Expr) -> bool {
    let (head, args) = spine(e);
    if let Some([ty, _, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return is_nat_type(ty);
    }
    if app_of(&head, &args, NAT_SUCC.get(), 1).is_some() {
        return true;
    }
    for c in [HADD.get(), HSUB.get(), HMUL.get(), HDIV.get(), HMOD.get()] {
        if let Some([_, _, ty, _, _, _]) = app_of(&head, &args, c, 6) {
            return is_nat_type(ty);
        }
    }
    false
}

/// `isNatValue? e`.
pub fn is_nat_value(e: &Expr) -> Option<Nat> {
    if is_nat_expr(e) { eval_nat(e) } else { None }
}

// ----- C entries' signatures (gen/exports.rs, from ports.txt): owned arguments by value, and the
// results whose Lean type the generator leaves as `Obj`.

#[lean_obj::lean_export("Lean.Meta.Sym.Offset.inc", boxed)]
pub fn entry_inc(o: Offset, k: &Nat) -> Offset {
    inc(&o, k)
}

#[lean_obj::lean_export("Lean.Meta.Sym.isOffset?")]
pub fn entry_is_offset_opt(e: Expr) -> Obj {
    LOption::from_option(is_offset_opt(&e)).into_obj()
}

#[lean_obj::lean_export("Lean.Meta.Sym.isOffset?'", boxed)]
pub fn entry_is_offset_opt2(decl_name: &Name, p: Expr) -> Obj {
    LOption::from_option(is_offset_opt2(decl_name, &p)).into_obj()
}

#[lean_obj::lean_export("Lean.Meta.Sym.isOffset", boxed)]
pub fn entry_is_offset(e: Expr) -> bool {
    is_offset(&e)
}

#[lean_obj::lean_export("Lean.Meta.Sym.isQuasiOffset", boxed)]
pub fn entry_is_quasi_offset(p: Expr) -> bool {
    is_quasi_offset(&p)
}

#[lean_obj::lean_export("Lean.Meta.Sym.isOffset'", boxed)]
pub fn entry_is_offset2(decl_name: &Name, p: Expr) -> bool {
    is_offset2(decl_name, &p)
}

#[lean_obj::lean_export("Lean.Meta.Sym.toOffset")]
pub fn entry_to_offset(e: Expr) -> Offset {
    to_offset(&e)
}

#[lean_obj::lean_export("Lean.Meta.Sym.isNatValue?")]
pub fn entry_is_nat_value(e: Expr) -> LOption<Nat> {
    LOption::from_option(is_nat_value(&e))
}
