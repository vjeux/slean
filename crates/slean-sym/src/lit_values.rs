//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/LitValues.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the values of literals in canonical form, with no reduction.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use crate::expr_match::safe::{app_of, is_const_of, spine};
use crate::name;
use lean_obj::ffi::{borrow, into_raw};
use lean_obj::{Int, LString, Nat};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::prelude::Fin;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::meta::sym::lit_values::{BitVecValue, FinValue};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};
use slean_leanobj::compiled::O;
use slean_rt::lean::lean_dec;

const MODULE: &str = "Lean.Meta.Sym.LitValues";

use lean_calls::init::data::rat::basic::{div as rat_div, of_int as rat_of_int};
use lean_calls::init::prelude::{bit_vec_of_nat as bitvec_of_nat, char_of_nat};

name! {
    OF_NAT = "OfNat.ofNat",
    NEG_NEG = "Neg.neg",
    HDIV = "HDiv.hDiv",
    BITVEC_OF_NAT = "BitVec.ofNat",
    BITVEC_OF_NAT_LT = "BitVec.ofNatLT",
    BITVEC = "BitVec",
    FIN = "Fin",
    CHAR_OF_NAT = "Char.ofNat",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
}

/// `.lit (.natVal n)`: `n`.
pub fn lit_nat(e: &Expr) -> Option<Nat> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            LiteralView::StrVal { .. } => None,
        },
        _ => None,
    }
}

/// `getNatValue? e`: `n` for `OfNat.ofNat _ (.lit (.natVal n)) _`.
pub fn get_nat_value(e: &Expr) -> Option<Nat> {
    let (head, args) = spine(e);
    let [_, n, _] = app_of(&head, &args, OF_NAT.get(), 3)? else {
        unreachable!()
    };
    lit_nat(n)
}

/// `getIntValue? e`: a natural literal, or the negation of one.
pub fn get_int_value(e: &Expr) -> Option<Int> {
    let (head, args) = spine(e);
    match app_of(&head, &args, NEG_NEG.get(), 3) {
        Some([_, _, a]) => Some(get_nat_value(a)?.to_int().neg()),
        _ => Some(get_nat_value(e)?.to_int()),
    }
}

/// `getRatValue? e`: an integer literal, or one divided by a natural literal.
pub fn get_rat_value(e: &Expr) -> Option<Rat> {
    let (head, args) = spine(e);
    match app_of(&head, &args, HDIV.get(), 6) {
        Some([_, _, _, _, n, d]) => {
            let n = rat_of_int(get_int_value(n)?);
            let d = rat_of_int(get_nat_value(d)?.to_int());
            Some(rat_div(&n, d))
        }
        _ => Some(rat_of_int(get_int_value(e)?)),
    }
}

/// `⟨n, BitVec.ofNat n v⟩` (`BitVecValue`).
fn bitvec_value(n: Nat, v: &Nat) -> BitVecValue {
    let val = bitvec_of_nat(&n, v);
    BitVecValue::mk(n, val)
}

/// `getBitVecValue? e`.
pub fn get_bitvec_value(e: &Expr) -> Option<BitVecValue> {
    let (head, args) = spine(e);
    if let Some([n, v]) = app_of(&head, &args, BITVEC_OF_NAT.get(), 2) {
        let n = get_nat_value(n)?;
        return Some(bitvec_value(n, &get_nat_value(v)?));
    }
    if let Some([n, v, _]) = app_of(&head, &args, BITVEC_OF_NAT_LT.get(), 3) {
        let n = get_nat_value(n)?;
        return Some(bitvec_value(n, &get_nat_value(v)?));
    }
    let [ty, v, _] = app_of(&head, &args, OF_NAT.get(), 3)? else {
        unreachable!()
    };
    let (th, targs) = spine(ty);
    let [n] = app_of(&th, &targs, BITVEC.get(), 1)? else {
        unreachable!()
    };
    let n = get_nat_value(n)?;
    Some(bitvec_value(n, &lit_nat(v)?))
}

/// `n mod 2^bits` (`UIntN.ofNat`), big numbers included.
fn nat_bits(n: &Nat, bits: u32) -> u64 {
    if let Some(v) = n.to_u64() {
        return if bits == 64 {
            v
        } else {
            v & ((1u64 << bits) - 1)
        };
    }
    let m = Nat::from_u64(if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    })
    .add(&Nat::small(1));
    n.modulo(&m).to_u64().unwrap_or(0)
}

/// The low `bits` bits of `i` in two's complement (`IntN.ofInt`).
fn int_bits(i: &Int, bits: u32) -> u64 {
    if let Some(v) = i.to_i64() {
        return if bits == 64 {
            v as u64
        } else {
            v as u64 & ((1u64 << bits) - 1)
        };
    }
    // A big integer: modulo 2^bits, then the bits of the natural number.
    let m = Nat::from_u64(if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    })
    .add(&Nat::small(1))
    .to_int();
    i.emod(&m).to_nat().to_u64().unwrap_or(0)
}

/// `getFinValue? e`: `{ n, val := Fin.ofNat n v }` for `OfNat.ofNat (Fin n) (.lit (.natVal v)) _`,
/// `n ≠ 0`.
pub fn get_fin_value(e: &Expr) -> Option<FinValue> {
    let (head, args) = spine(e);
    let [ty, v, _] = app_of(&head, &args, OF_NAT.get(), 3)? else {
        unreachable!()
    };
    let (th, targs) = spine(ty);
    let [n] = app_of(&th, &targs, FIN.get(), 1)? else {
        unreachable!()
    };
    let n = get_nat_value(n)?;
    let v = lit_nat(v)?;
    if n.is_zero() {
        return None;
    }
    let val = Fin::mk(v.modulo(&n));
    Some(FinValue::mk(n, val))
}

/// `getCharValue? e`: `Char.ofNat n` for `Char.ofNat (.lit (.natVal n))`.
pub fn get_char_value(e: &Expr) -> Option<u32> {
    let (head, args) = spine(e);
    let [n] = app_of(&head, &args, CHAR_OF_NAT.get(), 1)? else {
        unreachable!()
    };
    Some(char_of_nat(&lit_nat(n)?))
}

/// `getStringValue? e`: `s` for `.lit (.strVal s)`.
pub fn get_string_value(e: &Expr) -> Option<LString> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::StrVal { val } => Some(val.clone()),
            LiteralView::NatVal { .. } => None,
        },
        _ => None,
    }
}

/// `getBoolValue? e`: `Bool.true` or `Bool.false` with no universe levels.
pub fn get_bool_value(e: &Expr) -> Option<bool> {
    let ExprView::Const { us, .. } = e.view() else {
        return None;
    };
    if !us.obj().is_scalar() {
        return None;
    }
    if is_const_of(e, BOOL_TRUE.get()) {
        Some(true)
    } else if is_const_of(e, BOOL_FALSE.get()) {
        Some(false)
    } else {
        None
    }
}

fn boxed<T: lean_types::BoxedScalar>(v: Option<T>) -> LOption<Boxed<T>> {
    LOption::from_option(v.map(Boxed::new))
}

macro_rules! lit_entry {
    ($($sym:ident, $lean:literal, $body:expr;)*) => {$(
        slean_leanobj::entry!(MODULE, $lean, fn $sym(e: O) -> O, owned [e], {
            let e: Expr = lean_obj::ffi::from_raw(e);
            into_raw(($body)(&e))
        });
    )*};
}

lit_entry! {
    l_Lean_Meta_Sym_getNatValue_x3f, "Lean.Meta.Sym.getNatValue?",
        |e: &Expr| LOption::from_option(get_nat_value(e));
    l_Lean_Meta_Sym_getIntValue_x3f, "Lean.Meta.Sym.getIntValue?",
        |e: &Expr| LOption::from_option(get_int_value(e));
    l_Lean_Meta_Sym_getRatValue_x3f, "Lean.Meta.Sym.getRatValue?",
        |e: &Expr| LOption::from_option(get_rat_value(e));
    l_Lean_Meta_Sym_getBitVecValue_x3f, "Lean.Meta.Sym.getBitVecValue?",
        |e: &Expr| LOption::from_option(get_bitvec_value(e));
    l_Lean_Meta_Sym_getUInt8Value_x3f, "Lean.Meta.Sym.getUInt8Value?",
        |e: &Expr| boxed(get_nat_value(e).map(|n| nat_bits(&n, 8) as u8));
    l_Lean_Meta_Sym_getUInt16Value_x3f, "Lean.Meta.Sym.getUInt16Value?",
        |e: &Expr| boxed(get_nat_value(e).map(|n| nat_bits(&n, 16) as u16));
    l_Lean_Meta_Sym_getUInt32Value_x3f, "Lean.Meta.Sym.getUInt32Value?",
        |e: &Expr| boxed(get_nat_value(e).map(|n| nat_bits(&n, 32) as u32));
    l_Lean_Meta_Sym_getUInt64Value_x3f, "Lean.Meta.Sym.getUInt64Value?",
        |e: &Expr| boxed(get_nat_value(e).map(|n| nat_bits(&n, 64)));
    l_Lean_Meta_Sym_getInt8Value_x3f, "Lean.Meta.Sym.getInt8Value?",
        |e: &Expr| boxed(get_int_value(e).map(|i| int_bits(&i, 8) as u8));
    l_Lean_Meta_Sym_getInt16Value_x3f, "Lean.Meta.Sym.getInt16Value?",
        |e: &Expr| boxed(get_int_value(e).map(|i| int_bits(&i, 16) as u16));
    l_Lean_Meta_Sym_getInt32Value_x3f, "Lean.Meta.Sym.getInt32Value?",
        |e: &Expr| boxed(get_int_value(e).map(|i| int_bits(&i, 32) as u32));
    l_Lean_Meta_Sym_getInt64Value_x3f, "Lean.Meta.Sym.getInt64Value?",
        |e: &Expr| boxed(get_int_value(e).map(|i| int_bits(&i, 64)));
    l_Lean_Meta_Sym_getFinValue_x3f, "Lean.Meta.Sym.getFinValue?",
        |e: &Expr| LOption::from_option(get_fin_value(e));
    l_Lean_Meta_Sym_getCharValue_x3f, "Lean.Meta.Sym.getCharValue?",
        |e: &Expr| boxed(get_char_value(e));
    l_Lean_Meta_Sym_getStringValue_x3f, "Lean.Meta.Sym.getStringValue?",
        |e: &Expr| LOption::from_option(get_string_value(e));
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getBoolValue?",
    fn l_Lean_Meta_Sym_getBoolValue_x3f(e: O) -> O, owned [],
    into_raw(boxed(get_bool_value(borrow(&e)))));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_getBoolValue_x3f___boxed(e: O) -> O {
    // SAFETY: the boxed convention owns `e`; the unboxed form borrows it.
    unsafe {
        let r = l_Lean_Meta_Sym_getBoolValue_x3f(e);
        lean_dec(e);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Meta_Sym_LitValues, meta_initialize_Lean_Meta_Sym_LitValues, initialize_Lean_Meta_Sym_LitValues;
    imports: [
        Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr,
        Init_Data_Rat: runtime_initialize_Init_Data_Rat, initialize_Init_Data_Rat,
    ];
    globals: [];
    aliases: [];
    runtime: |_| None;
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Meta_Sym_getNatValue_x3f as *const (),
        l_Lean_Meta_Sym_getIntValue_x3f as *const (),
        l_Lean_Meta_Sym_getRatValue_x3f as *const (),
        l_Lean_Meta_Sym_getBitVecValue_x3f as *const (),
        l_Lean_Meta_Sym_getUInt8Value_x3f as *const (),
        l_Lean_Meta_Sym_getUInt16Value_x3f as *const (),
        l_Lean_Meta_Sym_getUInt32Value_x3f as *const (),
        l_Lean_Meta_Sym_getUInt64Value_x3f as *const (),
        l_Lean_Meta_Sym_getInt8Value_x3f as *const (),
        l_Lean_Meta_Sym_getInt16Value_x3f as *const (),
        l_Lean_Meta_Sym_getInt32Value_x3f as *const (),
        l_Lean_Meta_Sym_getInt64Value_x3f as *const (),
        l_Lean_Meta_Sym_getFinValue_x3f as *const (),
        l_Lean_Meta_Sym_getCharValue_x3f as *const (),
        l_Lean_Meta_Sym_getStringValue_x3f as *const (),
        l_Lean_Meta_Sym_getBoolValue_x3f as *const (),
        l_Lean_Meta_Sym_getBoolValue_x3f___boxed as *const (),
        runtime_initialize_Lean_Meta_Sym_LitValues as *const (),
        meta_initialize_Lean_Meta_Sym_LitValues as *const (),
        initialize_Lean_Meta_Sym_LitValues as *const (),
    ]
}
