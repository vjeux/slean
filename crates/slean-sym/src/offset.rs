//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Offset.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `Nat` expressions as a base plus a constant offset.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use crate::expr_match::safe::{app_of, is_const_of, spine};
use crate::lit_values::{get_nat_value, lit_nat};
use crate::name;
use lean_calls::lean::expr::has_loose_b_vars;
use lean_obj::Nat;
use lean_obj::ffi::{borrow, from_raw, into_raw};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::offset::{Offset, OffsetView};
use lean_types::prelude::*;
use slean_leanobj::compiled::O;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Offset";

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
        Some([ty, _, _, _, _, k]) => is_nat_type(ty) && has_loose_b_vars(k),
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

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Offset.inc",
    fn l_Lean_Meta_Sym_Offset_inc(o: O, k: O) -> O, owned [o],
    into_raw(inc(&from_raw(o), borrow(&k))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset?",
    fn l_Lean_Meta_Sym_isOffset_x3f(e: O) -> O, owned [e],
    into_raw(LOption::from_option(is_offset_opt(&from_raw(e)))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset?'",
    fn l_Lean_Meta_Sym_isOffset_x3f_x27(d: O, p: O) -> O, owned [p],
    into_raw(LOption::from_option(is_offset_opt2(borrow(&d), &from_raw(p)))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset",
    fn l_Lean_Meta_Sym_isOffset(e: O) -> u8, owned [e], u8::from(is_offset(&from_raw(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isQuasiOffset",
    fn l_Lean_Meta_Sym_isQuasiOffset(e: O) -> u8, owned [e], u8::from(is_quasi_offset(&from_raw(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset'",
    fn l_Lean_Meta_Sym_isOffset_x27(d: O, p: O) -> u8, owned [p],
    u8::from(is_offset2(borrow(&d), &from_raw(p))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.toOffset",
    fn l_Lean_Meta_Sym_toOffset(e: O) -> O, owned [e], into_raw(to_offset(&from_raw(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isNatValue?",
    fn l_Lean_Meta_Sym_isNatValue_x3f(e: O) -> O, owned [e],
    into_raw(LOption::from_option(is_nat_value(&from_raw(e)))));

macro_rules! boxed {
    ($boxed:ident, $name:ident, ($($a:ident),*), dec: [$($d:ident),*], $wrap:expr) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: O),*) -> O {
            unsafe {
                let r = $name($($a),*);
                $(lean_dec($d);)*
                $wrap(r)
            }
        }
    };
}
boxed!(l_Lean_Meta_Sym_Offset_inc___boxed, l_Lean_Meta_Sym_Offset_inc, (o, k), dec: [k], |r| r);
boxed!(l_Lean_Meta_Sym_isOffset_x3f_x27___boxed, l_Lean_Meta_Sym_isOffset_x3f_x27, (d, p), dec: [d], |r| r);
boxed!(l_Lean_Meta_Sym_isOffset___boxed, l_Lean_Meta_Sym_isOffset, (e), dec: [], |r: u8| lean_box(r as usize));
boxed!(l_Lean_Meta_Sym_isQuasiOffset___boxed, l_Lean_Meta_Sym_isQuasiOffset, (e), dec: [], |r: u8| lean_box(r as usize));
boxed!(l_Lean_Meta_Sym_isOffset_x27___boxed, l_Lean_Meta_Sym_isOffset_x27, (d, p), dec: [d], |r: u8| lean_box(r as usize));

slean_leanobj::ctor_elims! {
    fields: [1, 2];
    ctor_idx: l_Lean_Meta_Sym_Offset_ctorIdx, l_Lean_Meta_Sym_Offset_ctorIdx___boxed;
    ctor_elim: l_Lean_Meta_Sym_Offset_ctorElim___redArg, l_Lean_Meta_Sym_Offset_ctorElim, l_Lean_Meta_Sym_Offset_ctorElim___boxed;
    elims: [
        l_Lean_Meta_Sym_Offset_num_elim___redArg, l_Lean_Meta_Sym_Offset_num_elim;
        l_Lean_Meta_Sym_Offset_add_elim___redArg, l_Lean_Meta_Sym_Offset_add_elim;
    ];
}

/// `instInhabitedOffset` (`deriving Inhabited`: `.num default`); a one-field class, so the value.
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instInhabitedOffset_default: O = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_Meta_Sym_instInhabitedOffset: O = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_Offset, meta_initialize_Lean_Meta_Sym_Offset, initialize_Lean_Meta_Sym_Offset;
    imports: [
        Lean_Meta_Sym_LitValues: runtime_initialize_Lean_Meta_Sym_LitValues, initialize_Lean_Meta_Sym_LitValues,
    ];
    globals: [l_Lean_Meta_Sym_instInhabitedOffset_default, l_Lean_Meta_Sym_instInhabitedOffset];
    aliases: [];
    runtime: |_| {
        unsafe {
            let d = into_raw(Offset::num(Nat::small(0)));
            lean_mark_persistent(d);
            l_Lean_Meta_Sym_instInhabitedOffset_default = d;
            l_Lean_Meta_Sym_instInhabitedOffset = d;
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_Offset_inc as *const (),
        l_Lean_Meta_Sym_Offset_inc___boxed as *const (),
        l_Lean_Meta_Sym_isOffset_x3f as *const (),
        l_Lean_Meta_Sym_isOffset_x3f_x27 as *const (),
        l_Lean_Meta_Sym_isOffset_x3f_x27___boxed as *const (),
        l_Lean_Meta_Sym_isOffset as *const (),
        l_Lean_Meta_Sym_isOffset___boxed as *const (),
        l_Lean_Meta_Sym_isQuasiOffset as *const (),
        l_Lean_Meta_Sym_isQuasiOffset___boxed as *const (),
        l_Lean_Meta_Sym_isOffset_x27 as *const (),
        l_Lean_Meta_Sym_isOffset_x27___boxed as *const (),
        l_Lean_Meta_Sym_toOffset as *const (),
        l_Lean_Meta_Sym_isNatValue_x3f as *const (),
        l_Lean_Meta_Sym_Offset_ctorElim___redArg as *const (),
        l_Lean_Meta_Sym_Offset_ctorElim as *const (),
        l_Lean_Meta_Sym_Offset_ctorElim___boxed as *const (),
        l_Lean_Meta_Sym_Offset_num_elim___redArg as *const (),
        l_Lean_Meta_Sym_Offset_num_elim as *const (),
        l_Lean_Meta_Sym_Offset_add_elim___redArg as *const (),
        l_Lean_Meta_Sym_Offset_add_elim as *const (),
        runtime_initialize_Lean_Meta_Sym_Offset as *const (),
        meta_initialize_Lean_Meta_Sym_Offset as *const (),
        initialize_Lean_Meta_Sym_Offset as *const (),
    ]
}
