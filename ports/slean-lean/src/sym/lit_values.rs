//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/LitValues.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the values of literals in canonical form, with no reduction.
//!
//! On lean-types' handles (SAFETY.md); the entry points
//! below still take raw pointers until IR's `export!`.

use crate::name;
use crate::sym::expr_match::safe::{app_of, is_const_of, spine};
use lean_obj::{Int, LString, Nat, Obj};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::prelude::Fin;
use lean_types::lean::expr::{Expr, ExprView, LiteralView};
use lean_types::lean::meta::sym::lit_values::{BitVecValue, FinValue};
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

use slean_init::arith::init::data::rat::basic::{div as rat_div, of_int as rat_of_int};
use slean_init::core_data::init::prelude::char_of_nat;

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
            LiteralView::StrVal { .. } | LiteralView::ByteArrayVal { .. } => None,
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

/// `isNatValue e`: `e` is `OfNat.ofNat _ n _` with a raw literal `n`.
pub fn is_nat_value(e: &Expr) -> bool {
    let (head, args) = spine(e);
    match app_of(&head, &args, OF_NAT.get(), 3) {
        Some([_, n, _]) => lit_nat(n).is_some(),
        _ => false,
    }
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
    let val = slean_init::core_data::init::prelude::bit_vec_of_nat(&n, v);
    BitVecValue::mk(n, val)
}

/// `isSafeBitVecWidth w` (Lean/Util/SafeExponentiation.lean, v4.37): `w < UInt32.size`; v4.36 has
/// no such guard (spec 036 FR4).
fn is_safe_bitvec_width(w: &Nat) -> bool {
    w < &Nat::small(1usize << 32)
}

/// `getBitVecValue? e`.
pub fn get_bitvec_value(e: &Expr) -> Option<BitVecValue> {
    let (head, args) = spine(e);
    if let Some([n, v]) = app_of(&head, &args, BITVEC_OF_NAT.get(), 2) {
        let n = get_nat_value(n)?;
        if !is_safe_bitvec_width(&n) {
            return None;
        }
        return Some(bitvec_value(n, &get_nat_value(v)?));
    }
    if let Some([n, v, _]) = app_of(&head, &args, BITVEC_OF_NAT_LT.get(), 3) {
        let n = get_nat_value(n)?;
        if !is_safe_bitvec_width(&n) {
            return None;
        }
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
    if !is_safe_bitvec_width(&n) {
        return None;
    }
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
    Some(char_of_nat(&lit_nat(n)?) as u32)
}

/// `getStringValue? e`: `s` for `.lit (.strVal s)`.
pub fn get_string_value(e: &Expr) -> Option<LString> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::StrVal { val } => Some(val.clone()),
            LiteralView::NatVal { .. } | LiteralView::ByteArrayVal { .. } => None,
        },
        _ => None,
    }
}

/// `getByteArrayValue? e` (Lean v4.38.0-rc2): `b` for `.lit (.byteArrayVal b)`.
pub fn get_byte_array_value(e: &Expr) -> Option<lean_types::ByteArray> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::ByteArrayVal { val } => Some(val.clone()),
            LiteralView::NatVal { .. } | LiteralView::StrVal { .. } => None,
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

fn boxed<T: lean_types::BoxedScalar>(v: Option<T>) -> Obj {
    LOption::from_option(v.map(Boxed::new)).into_obj()
}

// ----- C entries' signatures (their `#[lean_export]` attributes): owned arguments by value, and the
// results whose Lean type the generator leaves as `Obj`.

#[lean_obj::lean_export("Lean.Meta.Sym.getNatValue?", boxed)]
pub fn entry_get_nat_value(e: &Expr) -> Obj {
    let e = e.clone();
    LOption::from_option(get_nat_value(&e)).into_obj()
}

/// `isNatValue e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isNatValue", boxed)]
pub fn entry_is_nat_value(e: &Expr) -> bool {
    is_nat_value(e)
}

#[lean_obj::lean_export("Lean.Meta.Sym.getIntValue?", boxed)]
pub fn entry_get_int_value(e: &Expr) -> Obj {
    let e = e.clone();
    LOption::from_option(get_int_value(&e)).into_obj()
}

#[lean_obj::lean_export("Lean.Meta.Sym.getRatValue?", boxed)]
pub fn entry_get_rat_value(e: &Expr) -> Obj {
    let e = e.clone();
    LOption::from_option(get_rat_value(&e)).into_obj()
}

/// v4.37's entry borrows `e` (spec 036 FR4).
#[lean_obj::lean_export("Lean.Meta.Sym.getBitVecValue?", boxed)]
pub fn entry_get_bitvec_value(e: &Expr) -> Obj {
    LOption::from_option(get_bitvec_value(e)).into_obj()
}

#[lean_obj::lean_export("Lean.Meta.Sym.getUInt8Value?", boxed)]
pub fn entry_get_uint8_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_nat_value(&e).map(|n| nat_bits(&n, 8) as u8))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getUInt16Value?", boxed)]
pub fn entry_get_uint16_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_nat_value(&e).map(|n| nat_bits(&n, 16) as u16))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getUInt32Value?", boxed)]
pub fn entry_get_uint32_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_nat_value(&e).map(|n| nat_bits(&n, 32) as u32))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getUInt64Value?", boxed)]
pub fn entry_get_uint64_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_nat_value(&e).map(|n| nat_bits(&n, 64)))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getInt8Value?", boxed)]
pub fn entry_get_int8_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_int_value(&e).map(|i| int_bits(&i, 8) as u8))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getInt16Value?", boxed)]
pub fn entry_get_int16_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_int_value(&e).map(|i| int_bits(&i, 16) as u16))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getInt32Value?", boxed)]
pub fn entry_get_int32_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_int_value(&e).map(|i| int_bits(&i, 32) as u32))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getInt64Value?", boxed)]
pub fn entry_get_int64_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_int_value(&e).map(|i| int_bits(&i, 64)))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getFinValue?", boxed)]
pub fn entry_get_fin_value(e: &Expr) -> Obj {
    let e = e.clone();
    LOption::from_option(get_fin_value(&e)).into_obj()
}

#[lean_obj::lean_export("Lean.Meta.Sym.getCharValue?", boxed)]
pub fn entry_get_char_value(e: &Expr) -> Obj {
    let e = e.clone();
    boxed(get_char_value(&e))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getStringValue?")]
pub fn entry_get_string_value(e: Expr) -> LOption<LString> {
    LOption::from_option(get_string_value(&e))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getByteArrayValue?")]
pub fn entry_get_byte_array_value(e: Expr) -> LOption<lean_types::ByteArray> {
    LOption::from_option(get_byte_array_value(&e))
}

#[lean_obj::lean_export("Lean.Meta.Sym.getBoolValue?", boxed)]
pub fn entry_get_bool_value(e: &Expr) -> Obj {
    boxed(get_bool_value(e))
}
