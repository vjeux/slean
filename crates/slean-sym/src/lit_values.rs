//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/LitValues.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): the values of literals in canonical form, with no reduction.

use crate::expr_match::{app_of, is_const_of, spine};
use crate::num::{int_neg, nat_to_int};
use lean_abi::{Handle, Int, Nat};
use slean_leanobj::compiled::O;
use slean_leanobj::obj::ObjRef;
use slean_rt::lean::*;

const MODULE: &str = "Lean.Meta.Sym.LitValues";

unsafe extern "C" {
    fn l_Rat_div(a: O, b: O) -> O;
    fn l_Rat_ofInt(i: O) -> O;
    fn l_Char_ofNat(n: O) -> u32;
    fn l_BitVec_ofNat(n: O, v: O) -> O;
}

slean_leanobj::static_name!(OF_NAT = "OfNat.ofNat");
slean_leanobj::static_name!(NEG_NEG = "Neg.neg");
slean_leanobj::static_name!(HDIV = "HDiv.hDiv");
slean_leanobj::static_name!(BITVEC_OF_NAT = "BitVec.ofNat");
slean_leanobj::static_name!(BITVEC_OF_NAT_LT = "BitVec.ofNatLT");
slean_leanobj::static_name!(BITVEC = "BitVec");
slean_leanobj::static_name!(FIN = "Fin");
slean_leanobj::static_name!(CHAR_OF_NAT = "Char.ofNat");
slean_leanobj::static_name!(BOOL_TRUE = "Bool.true");
slean_leanobj::static_name!(BOOL_FALSE = "Bool.false");

/// `.lit (.natVal n)`: `n`.
pub fn lit_nat(e: &ObjRef) -> Option<Nat> {
    unsafe {
        // `Expr.lit` is constructor 9, `Literal.natVal` constructor 0.
        if lean_obj_tag(e.raw()) != 9 {
            return None;
        }
        let l = e.field(0);
        (lean_obj_tag(l.raw()) == 0).then(|| Nat::from_raw(l.field(0).clone().into_raw()))
    }
}

/// `getNatValue? e`: `n` for `OfNat.ofNat _ (.lit (.natVal n)) _`.
pub fn get_nat_value(e: &ObjRef) -> Option<Nat> {
    let (head, args) = spine(e);
    let [_, n, _] = app_of(&head, &args, OF_NAT.get(), 3)? else {
        unreachable!()
    };
    lit_nat(n)
}

/// `getIntValue? e`: a natural literal, or the negation of one.
pub fn get_int_value(e: &ObjRef) -> Option<Int> {
    let (head, args) = spine(e);
    match app_of(&head, &args, NEG_NEG.get(), 3) {
        Some([_, _, a]) => Some(int_neg(&nat_to_int(&get_nat_value(a)?))),
        _ => Some(nat_to_int(&get_nat_value(e)?)),
    }
}

fn rat_of_int(i: Int) -> ObjRef {
    unsafe { ObjRef::from_owned(l_Rat_ofInt(i.into_raw())) }
}

/// `getRatValue? e`: an integer literal, or one divided by a natural literal.
pub fn get_rat_value(e: &ObjRef) -> Option<ObjRef> {
    let (head, args) = spine(e);
    match app_of(&head, &args, HDIV.get(), 6) {
        Some([_, _, _, _, n, d]) => {
            let n = rat_of_int(get_int_value(n)?);
            let d = rat_of_int(nat_to_int(&get_nat_value(d)?));
            Some(unsafe { ObjRef::from_owned(l_Rat_div(n.raw(), d.into_raw())) })
        }
        _ => Some(rat_of_int(get_int_value(e)?)),
    }
}

/// `⟨n, BitVec.ofNat n v⟩` (`BitVecValue`).
fn bitvec_value(n: Nat, v: &Nat) -> ObjRef {
    unsafe {
        let val = l_BitVec_ofNat(n.as_raw(), v.as_raw());
        ctor(0, &[n.into_raw(), val])
    }
}

/// `getBitVecValue? e`.
pub fn get_bitvec_value(e: &ObjRef) -> Option<ObjRef> {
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

/// The low `bits` bits of `i` in two's complement (`IntN.ofInt`).
fn int_bits(i: &Int, bits: u32) -> u64 {
    let mask = if bits == 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    };
    unsafe {
        if lean_is_scalar(i.as_raw()) {
            return lean_scalar_to_int64(i.as_raw()) as u64 & mask;
        }
        let max = lean_uint64_to_nat(mask);
        let m = lean_nat_add(max, lean_box(1));
        lean_dec(max);
        let m_int = lean_nat_to_int(m);
        let r = lean_int_emod(i.as_raw(), m_int);
        lean_dec(m_int);
        let n = lean_int_to_nat(r);
        let v = lean_uint64_of_nat(n);
        lean_dec(n);
        v
    }
}

fn ctor(tag: u32, fields: &[O]) -> ObjRef {
    unsafe {
        let o = lean_alloc_ctor(tag, fields.len() as u32, 0);
        for (i, &f) in fields.iter().enumerate() {
            lean_ctor_set(o, i as u32, f);
        }
        ObjRef::from_owned(o)
    }
}

/// An `Option` (owned), the value owned.
fn option(v: Option<O>) -> O {
    match v {
        Some(v) => ctor(1, &[v]).into_raw(),
        None => lean_box(0),
    }
}

/// `getFinValue? e`: `{ n, val := Fin.ofNat n v }` for `OfNat.ofNat (Fin n) (.lit (.natVal v)) _`,
/// `n ≠ 0`.
pub fn get_fin_value(e: &ObjRef) -> Option<ObjRef> {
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
    if n.small() == Some(0) {
        return None;
    }
    let val = unsafe { lean_nat_mod(v.as_raw(), n.as_raw()) };
    Some(ctor(0, &[n.into_raw(), val]))
}

/// `getCharValue? e`: `Char.ofNat n` for `Char.ofNat (.lit (.natVal n))`.
pub fn get_char_value(e: &ObjRef) -> Option<u32> {
    let (head, args) = spine(e);
    let [n] = app_of(&head, &args, CHAR_OF_NAT.get(), 1)? else {
        unreachable!()
    };
    let n = lit_nat(n)?;
    Some(unsafe { l_Char_ofNat(n.as_raw()) })
}

/// `getStringValue? e`: `s` for `.lit (.strVal s)`.
pub fn get_string_value(e: &ObjRef) -> Option<ObjRef> {
    unsafe {
        if lean_obj_tag(e.raw()) != 9 {
            return None;
        }
        let l = e.field(0);
        (lean_obj_tag(l.raw()) == 1).then(|| l.field(0).clone())
    }
}

/// `getBoolValue? e`: `Bool.true` or `Bool.false` with no universe levels.
pub fn get_bool_value(e: &ObjRef) -> Option<bool> {
    unsafe {
        if lean_obj_tag(e.raw()) != 4 || !lean_is_scalar(e.field(1).raw()) {
            return None;
        }
    }
    if is_const_of(e, BOOL_TRUE.get()) {
        Some(true)
    } else if is_const_of(e, BOOL_FALSE.get()) {
        Some(false)
    } else {
        None
    }
}

fn own(o: O) -> ObjRef {
    unsafe { ObjRef::from_owned(o) }
}

fn nat_opt(v: Option<Nat>) -> O {
    option(v.map(Nat::into_raw))
}

slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getNatValue?",
    fn l_Lean_Meta_Sym_getNatValue_x3f(e: O) -> O, owned [e], nat_opt(get_nat_value(&own(e))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getIntValue?",
    fn l_Lean_Meta_Sym_getIntValue_x3f(e: O) -> O, owned [e], option(get_int_value(&own(e)).map(Int::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getRatValue?",
    fn l_Lean_Meta_Sym_getRatValue_x3f(e: O) -> O, owned [e], option(get_rat_value(&own(e)).map(ObjRef::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getBitVecValue?",
    fn l_Lean_Meta_Sym_getBitVecValue_x3f(e: O) -> O, owned [e], option(get_bitvec_value(&own(e)).map(ObjRef::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getUInt8Value?",
    fn l_Lean_Meta_Sym_getUInt8Value_x3f(e: O) -> O, owned [e],
    option(get_nat_value(&own(e)).map(|n| lean_box(lean_uint8_of_nat(n.as_raw()) as usize))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getUInt16Value?",
    fn l_Lean_Meta_Sym_getUInt16Value_x3f(e: O) -> O, owned [e],
    option(get_nat_value(&own(e)).map(|n| lean_box(lean_uint16_of_nat(n.as_raw()) as usize))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getUInt32Value?",
    fn l_Lean_Meta_Sym_getUInt32Value_x3f(e: O) -> O, owned [e],
    option(get_nat_value(&own(e)).map(|n| lean_box_uint32(lean_uint32_of_nat(n.as_raw())))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getUInt64Value?",
    fn l_Lean_Meta_Sym_getUInt64Value_x3f(e: O) -> O, owned [e],
    option(get_nat_value(&own(e)).map(|n| lean_box_uint64(lean_uint64_of_nat(n.as_raw())))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getInt8Value?",
    fn l_Lean_Meta_Sym_getInt8Value_x3f(e: O) -> O, owned [e],
    option(get_int_value(&own(e)).map(|i| lean_box(int_bits(&i, 8) as usize))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getInt16Value?",
    fn l_Lean_Meta_Sym_getInt16Value_x3f(e: O) -> O, owned [e],
    option(get_int_value(&own(e)).map(|i| lean_box(int_bits(&i, 16) as usize))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getInt32Value?",
    fn l_Lean_Meta_Sym_getInt32Value_x3f(e: O) -> O, owned [e],
    option(get_int_value(&own(e)).map(|i| lean_box_uint32(int_bits(&i, 32) as u32))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getInt64Value?",
    fn l_Lean_Meta_Sym_getInt64Value_x3f(e: O) -> O, owned [e],
    option(get_int_value(&own(e)).map(|i| lean_box_uint64(int_bits(&i, 64)))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getFinValue?",
    fn l_Lean_Meta_Sym_getFinValue_x3f(e: O) -> O, owned [e], option(get_fin_value(&own(e)).map(ObjRef::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getCharValue?",
    fn l_Lean_Meta_Sym_getCharValue_x3f(e: O) -> O, owned [e], option(get_char_value(&own(e)).map(|c| lean_box_uint32(c))));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getStringValue?",
    fn l_Lean_Meta_Sym_getStringValue_x3f(e: O) -> O, owned [e], option(get_string_value(&own(e)).map(ObjRef::into_raw)));
slean_leanobj::entry!(MODULE, "Lean.Meta.Sym.getBoolValue?",
    fn l_Lean_Meta_Sym_getBoolValue_x3f(e: O) -> O, owned [],
    option(get_bool_value(&ObjRef::from_borrowed(e)).map(|b| lean_box(usize::from(b)))));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Meta_Sym_getBoolValue_x3f___boxed(e: O) -> O {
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
