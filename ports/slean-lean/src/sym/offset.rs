//! Port of Lean v4.33.1's `src/Lean/Meta/Sym/Offset.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `Nat` expressions as a base plus a constant offset.
//!
//! On lean-types' handles (SAFETY.md); the entry points
//! below still take raw pointers until IR's `export!`.

use crate::name;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use crate::sym::lit_values::{get_nat_value, lit_nat};
use lean_obj::{Nat, Obj};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::offset::{Offset, OffsetView};
use lean_types::prelude::*;

name! {
    OF_NAT = "OfNat.ofNat",
    NAT = "Nat",
    NAT_SUCC = "Nat.succ",
    HADD = "HAdd.hAdd",
}

/// `Offset.inc o k'`.
pub fn inc(o: &Offset, k: &Nat) -> Offset {
    match o.view() {
        OffsetView::Num { k: k0 } => Offset::num(k0.add(k)),
        OffsetView::Add { e, k: k0 } => Offset::add(e.clone(), k0.add(k)),
    }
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
    let n = get_nat_value(b)?;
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

/// `isOffset e`.
pub fn is_offset(e: &Expr) -> bool {
    let (head, args) = spine(e);
    if app_of(&head, &args, NAT_SUCC.get(), 1).is_some() {
        return true;
    }
    match app_of(&head, &args, HADD.get(), 6) {
        Some([ty, _, _, _, _, b]) => {
            is_const_of(ty, NAT.get())
                && {
                    let (bh, bargs) = spine(b);
                    matches!(app_of(&bh, &bargs, OF_NAT.get(), 3), Some([_, n, _]) if lit_nat(n).is_some())
                }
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

// ----- C entries' signatures (their `#[lean_export]` attributes): owned arguments by value, and the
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

#[lean_obj::lean_export("Lean.Meta.Sym.isOffset'", boxed)]
pub fn entry_is_offset2(decl_name: &Name, p: Expr) -> bool {
    is_offset2(decl_name, &p)
}

#[lean_obj::lean_export("Lean.Meta.Sym.toOffset")]
pub fn entry_to_offset(e: Expr) -> Offset {
    to_offset(&e)
}
