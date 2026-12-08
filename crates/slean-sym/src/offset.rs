//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Offset.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): `Nat` expressions as a base plus a constant offset.

use crate::expr_match::{app_of, is_const_of, spine};
use crate::lit_values::{get_nat_value, lit_nat};
use crate::num::{nat_add, nat_of};
use lean_abi::lean::expr::Expr as AExpr;
use lean_abi::lean::meta::sym::offset::{Offset, OffsetView};
use lean_abi::{Handle, Nat};
use slean_leanobj::compiled::O;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.Offset";

unsafe extern "C" {
    fn l_Lean_Expr_hasLooseBVars(e: O) -> u8;
}

slean_leanobj::static_name!(OF_NAT = "OfNat.ofNat");
slean_leanobj::static_name!(NAT = "Nat");
slean_leanobj::static_name!(NAT_ZERO = "Nat.zero");
slean_leanobj::static_name!(NAT_SUCC = "Nat.succ");
slean_leanobj::static_name!(HADD = "HAdd.hAdd");
slean_leanobj::static_name!(HSUB = "HSub.hSub");
slean_leanobj::static_name!(HMUL = "HMul.hMul");
slean_leanobj::static_name!(HDIV = "HDiv.hDiv");
slean_leanobj::static_name!(HMOD = "HMod.hMod");

fn nat(o: O) -> Nat {
    unsafe { Nat::from_raw(o) }
}

fn as_expr(e: &ObjRef) -> AExpr {
    unsafe { AExpr::from_raw(e.clone().into_raw()) }
}

/// `Offset.inc o k'`.
pub fn inc(o: &Offset, k: &Nat) -> Offset {
    match o.view() {
        OffsetView::Num { k: k0 } => Offset::num(nat_add(k0, k)),
        OffsetView::Add { e, k: k0 } => Offset::add(e.clone(), nat_add(k0, k)),
    }
}

/// `evalNat? e`: the value of a closed `Nat` term built from literals, `Nat.zero`, `Nat.succ`
/// and `+ - * / %` (assuming the standard instances).
fn eval_nat(e: &ObjRef) -> Option<Nat> {
    unsafe {
        match lean_obj_tag(e.raw()) {
            // `.lit (.natVal n)`
            9 => lit_nat(e),
            // `.mdata _ e`
            10 => eval_nat(e.field(1)),
            // `.const Nat.zero ..`
            4 => is_const_of(e, NAT_ZERO.get()).then(|| nat_of(0)),
            // `.app ..` and `.mvar ..`
            5 | 2 => eval_nat_visit(e),
            _ => None,
        }
    }
}

/// `evalNat?.visit e`.
fn eval_nat_visit(e: &ObjRef) -> Option<Nat> {
    let (head, args) = spine(e);
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return eval_nat(n);
    }
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return Some(nat_add(&eval_nat(a)?, &nat_of(1)));
    }
    let ops: [(O, unsafe fn(O, O) -> O); 5] = [
        (HADD.get(), lean_nat_add),
        (HSUB.get(), lean_nat_sub),
        (HMUL.get(), lean_nat_mul),
        (HDIV.get(), lean_nat_div),
        (HMOD.get(), lean_nat_mod),
    ];
    for (c, op) in ops {
        if let Some([_, _, _, _, a, b]) = app_of(&head, &args, c, 6) {
            let a = eval_nat(a)?;
            let b = eval_nat(b)?;
            return Some(nat(unsafe { op(a.as_raw(), b.as_raw()) }));
        }
    }
    None
}

/// `isOffset? e`: `Nat.succ a` or `a + k` over `Nat` with `k` a numeral.
pub fn is_offset_opt(e: &ObjRef) -> Option<Offset> {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return Some(inc(&is_offset_get(a), &nat_of(1)));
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
fn is_offset_get(e: &ObjRef) -> Offset {
    is_offset_opt(e).unwrap_or_else(|| Offset::add(as_expr(e), nat_of(0)))
}

fn is_succ_or_add(decl_name: O) -> bool {
    unsafe {
        lean_name_eq(decl_name, NAT_SUCC.get()) != 0 || lean_name_eq(decl_name, HADD.get()) != 0
    }
}

/// `isOffset?' declName p`.
pub fn is_offset_opt2(decl_name: O, p: &ObjRef) -> Option<Offset> {
    if !is_succ_or_add(decl_name) {
        return None;
    }
    is_offset_opt(p)
}

fn is_nat_type(e: &ObjRef) -> bool {
    is_const_of(e, NAT.get())
}

/// `isOffset e`.
pub fn is_offset(e: &ObjRef) -> bool {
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
pub fn is_quasi_offset(p: &ObjRef) -> bool {
    let (head, args) = spine(p);
    match app_of(&head, &args, HADD.get(), 6) {
        Some([ty, _, _, _, _, k]) => {
            is_nat_type(ty) && unsafe { l_Lean_Expr_hasLooseBVars(k.raw()) != 0 }
        }
        _ => false,
    }
}

/// `isOffset' declName p`.
pub fn is_offset2(decl_name: O, p: &ObjRef) -> bool {
    is_succ_or_add(decl_name) && is_offset(p)
}

/// `toOffset e`.
pub fn to_offset(e: &ObjRef) -> Offset {
    let (head, args) = spine(e);
    if let Some([a]) = app_of(&head, &args, NAT_SUCC.get(), 1) {
        return inc(&to_offset(a), &nat_of(1));
    }
    if let Some([_, _, _, _, a, b]) = app_of(&head, &args, HADD.get(), 6) {
        return match get_nat_value(b) {
            Some(n) => inc(&to_offset(a), &n),
            None => Offset::add(as_expr(e), nat_of(0)),
        };
    }
    if let Some([_, n, _]) = app_of(&head, &args, OF_NAT.get(), 3) {
        return match lit_nat(n) {
            Some(n) => Offset::num(n),
            None => Offset::add(as_expr(e), nat_of(0)),
        };
    }
    Offset::add(as_expr(e), nat_of(0))
}

/// `isNatExpr e`: a numeral, `Nat.succ`, or an arithmetic operation whose result type is `Nat`.
fn is_nat_expr(e: &ObjRef) -> bool {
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
pub fn is_nat_value(e: &ObjRef) -> Option<Nat> {
    if is_nat_expr(e) { eval_nat(e) } else { None }
}

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

/// An `Option` (owned), the value owned.
fn option(v: Option<O>) -> O {
    unsafe {
        match v {
            Some(v) => {
                let o = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(o, 0, v);
                o
            }
            None => lean_box(0),
        }
    }
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.Offset.inc",
    fn l_Lean_Meta_Sym_Offset_inc(o: O, k: O) -> O, owned [o],
    inc(&Offset::from_raw(o), &*(&k as *const O as *const Nat)).into_raw());
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset?",
    fn l_Lean_Meta_Sym_isOffset_x3f(e: O) -> O, owned [e], option(is_offset_opt(&own(e)).map(Offset::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset?'",
    fn l_Lean_Meta_Sym_isOffset_x3f_x27(d: O, p: O) -> O, owned [p],
    option(is_offset_opt2(d, &own(p)).map(Offset::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset",
    fn l_Lean_Meta_Sym_isOffset(e: O) -> u8, owned [e], u8::from(is_offset(&own(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isQuasiOffset",
    fn l_Lean_Meta_Sym_isQuasiOffset(e: O) -> u8, owned [e], u8::from(is_quasi_offset(&own(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isOffset'",
    fn l_Lean_Meta_Sym_isOffset_x27(d: O, p: O) -> u8, owned [p], u8::from(is_offset2(d, &own(p))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.toOffset",
    fn l_Lean_Meta_Sym_toOffset(e: O) -> O, owned [e], to_offset(&own(e)).into_raw());
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.isNatValue?",
    fn l_Lean_Meta_Sym_isNatValue_x3f(e: O) -> O, owned [e], option(is_nat_value(&own(e)).map(Nat::into_raw)));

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
            let d = Offset::num(nat_of(0)).into_raw();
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
