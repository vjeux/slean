//! The builtin folder tables of `Lean.Compiler.LCNF.Simp.ConstantFold`
//! (`src/Lean/Compiler/LCNF/Simp/ConstantFold.lean`, Lean v4.35.0, Copyright Lean FRO, Apache
//! 2.0): `arithmeticFolders`, `relationFolders`, `conversionFolders`, `higherOrderLiteralFolders`,
//! `stringFolders`, `taskFolders` and `builtinFolders`. Each table is built once per process (spec
//! 002 FR16); each folder is the closure of its exported `Folder` function (the Rust ports of
//! `constant_fold.rs`) over the instances, values and operations the source names, each operation
//! the closure of its compiled symbol.

use crate::compiler::lcnf::constant_fold as cf;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::prelude::*;
use slean_base::names::NameLit;

// ----- the `Folder` functions (their boxed symbols, by full arity)

lean_obj::import! {
    pap fn p_mk_unary(t0: Obj, t1: Obj, a: Obj, b: Obj, f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkUnary___boxed" / 12;
    pap fn p_mk_binary(t0: Obj, t1: Obj, t2: Obj, a: Obj, b: Obj, c: Obj, f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkBinary___boxed" / 14;
    pap fn p_mk_binary_dec(t0: Obj, t1: Obj, a: Obj, b: Obj, r: Obj, f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkBinaryDecisionProcedure___boxed" / 13;
    pap fn p_mk_binary_usize_dec(t0: Obj, t1: Obj, f64: Obj, f32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkBinaryUSizeDecisionProcedure___boxed" / 11;
    pap fn p_mk_binary_usize(f64: Obj, f32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkBinaryUSize___boxed" / 9;
    pap fn p_right_neutral_usize(n64: Obj, n32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightNeutralUSize___boxed" / 9;
    pap fn p_right_neutral(t0: Obj, a: Obj, beq: Obj, n: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightNeutral___boxed" / 13;
    pap fn p_left_annihilator(t0: Obj, a: Obj, beq: Obj, ann: Obj, zero: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftAnnihilator___boxed" / 14;
    pap fn p_div_shift(t0: Obj, a: Obj, beq: Obj, shift: Obj, pow2: Obj, log2: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_divShift___boxed" / 13;
    pap fn p_div_shift_usize() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_divShiftUSize___boxed" / 7;
    pap fn p_left_right_neutral(t0: Obj, a: Obj, beq: Obj, n: Obj, op: Obj, h1: Obj, h2: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftRightNeutral___boxed" / 14;
    pap fn p_left_right_neutral_usize(n64: Obj, n32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftRightNeutralUSize___boxed" / 9;
    pap fn p_left_right_annihilator(t0: Obj, a: Obj, beq: Obj, ann: Obj, zero: Obj, op: Obj, h1: Obj, h2: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftRightAnnihilator___boxed" / 15;
    pap fn p_left_right_annihilator_usize(a64: Obj, a32: Obj, z64: Obj, z32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftRightAnnihilatorUSize___boxed" / 11;
    pap fn p_mul_shift(t0: Obj, a: Obj, beq: Obj, shift: Obj, pow2: Obj, log2: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mulShift___boxed" / 13;
    pap fn p_mul_shift_usize() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mulShiftUSize___boxed" / 7;
    pap fn p_first(folders: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_first___boxed" / 8;
    pap fn p_of_nat(f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_ofNat___boxed" / 8;
    pap fn p_of_nat_lt(f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_ofNatLT___boxed" / 8;
    pap fn p_to_nat() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_toNat___boxed" / 7;
    pap fn p_fold_nat_pow() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldNatPow___boxed" / 7;
    pap fn p_fold_task_get() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldTaskGet___boxed" / 7;
    pap fn p_fold_array_literal() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldArrayLiteral___boxed" / 7;
}

/// An operation: the closure of a compiled function's boxed symbol.
macro_rules! ops {
    ($($name:ident = $sym:literal / $n:literal;)*) => {
        lean_obj::import! { $( pap fn $name() -> Closure = $sym / $n; )* }
    };
}

/// An operation with one argument fixed (`Nat.pow 2`, `UInt8.shiftLeft 1 ·`).
macro_rules! ops1 {
    ($($name:ident = $sym:literal / $n:literal;)*) => {
        lean_obj::import! { $( pap fn $name(x: Obj) -> Closure = $sym / $n; )* }
    };
}

ops! {
    nat_add = "l_Nat_add___boxed" / 2; nat_sub = "l_Nat_sub___boxed" / 2;
    nat_mul = "l_Nat_mul___boxed" / 2; nat_div = "l_Nat_div___boxed" / 2;
    nat_shl = "l_Nat_shiftLeft___boxed" / 2; nat_shr = "l_Nat_shiftRight___boxed" / 2;
    nat_land = "l_Nat_land___boxed" / 2; nat_lor = "l_Nat_lor___boxed" / 2;
    nat_xor = "l_Nat_xor___boxed" / 2; nat_log2 = "l_Nat_log2___boxed" / 1;
    nat_dec_eq = "l_Nat_decEq___boxed" / 2; nat_dec_lt = "l_Nat_decLt___boxed" / 2;
    nat_dec_le = "l_Nat_decLe___boxed" / 2; nat_next_pow2 = "l_Nat_nextPowerOfTwo___boxed" / 1;
    nat_repr_fast = "l_Nat_reprFast" / 1;
    u8_add = "l_UInt8_add___boxed" / 2; u8_sub = "l_UInt8_sub___boxed" / 2;
    u8_mul = "l_UInt8_mul___boxed" / 2; u8_div = "l_UInt8_div___boxed" / 2;
    u8_shl = "l_UInt8_shiftLeft___boxed" / 2; u8_shr = "l_UInt8_shiftRight___boxed" / 2;
    u8_land = "l_UInt8_land___boxed" / 2; u8_lor = "l_UInt8_lor___boxed" / 2;
    u8_xor = "l_UInt8_xor___boxed" / 2; u8_log2 = "l_UInt8_log2___boxed" / 1;
    u8_dec_eq = "l_UInt8_decEq___boxed" / 2; u8_dec_lt = "l_UInt8_decLt___boxed" / 2;
    u8_dec_le = "l_UInt8_decLe___boxed" / 2;
    u16_add = "l_UInt16_add___boxed" / 2; u16_sub = "l_UInt16_sub___boxed" / 2;
    u16_mul = "l_UInt16_mul___boxed" / 2; u16_div = "l_UInt16_div___boxed" / 2;
    u16_shl = "l_UInt16_shiftLeft___boxed" / 2; u16_shr = "l_UInt16_shiftRight___boxed" / 2;
    u16_land = "l_UInt16_land___boxed" / 2; u16_lor = "l_UInt16_lor___boxed" / 2;
    u16_xor = "l_UInt16_xor___boxed" / 2; u16_log2 = "l_UInt16_log2___boxed" / 1;
    u16_dec_eq = "l_UInt16_decEq___boxed" / 2; u16_dec_lt = "l_UInt16_decLt___boxed" / 2;
    u16_dec_le = "l_UInt16_decLe___boxed" / 2;
    u32_add = "l_UInt32_add___boxed" / 2; u32_sub = "l_UInt32_sub___boxed" / 2;
    u32_mul = "l_UInt32_mul___boxed" / 2; u32_div = "l_UInt32_div___boxed" / 2;
    u32_shl = "l_UInt32_shiftLeft___boxed" / 2; u32_shr = "l_UInt32_shiftRight___boxed" / 2;
    u32_land = "l_UInt32_land___boxed" / 2; u32_lor = "l_UInt32_lor___boxed" / 2;
    u32_xor = "l_UInt32_xor___boxed" / 2; u32_log2 = "l_UInt32_log2___boxed" / 1;
    u32_dec_eq = "l_UInt32_decEq___boxed" / 2; u32_dec_lt = "l_UInt32_decLt___boxed" / 2;
    u32_dec_le = "l_UInt32_decLe___boxed" / 2;
    u64_add = "l_UInt64_add___boxed" / 2; u64_sub = "l_UInt64_sub___boxed" / 2;
    u64_mul = "l_UInt64_mul___boxed" / 2; u64_div = "l_UInt64_div___boxed" / 2;
    u64_shl = "l_UInt64_shiftLeft___boxed" / 2; u64_shr = "l_UInt64_shiftRight___boxed" / 2;
    u64_land = "l_UInt64_land___boxed" / 2; u64_lor = "l_UInt64_lor___boxed" / 2;
    u64_xor = "l_UInt64_xor___boxed" / 2; u64_log2 = "l_UInt64_log2___boxed" / 1;
    u64_dec_eq = "l_UInt64_decEq___boxed" / 2; u64_dec_lt = "l_UInt64_decLt___boxed" / 2;
    u64_dec_le = "l_UInt64_decLe___boxed" / 2;
    bool_dec_eq = "l_Bool_decEq___boxed" / 2;
    string_dec_eq = "l_String_decEq___boxed" / 2; string_append = "l_String_append___boxed" / 2;
    string_length = "l_String_length___boxed" / 1; string_push = "l_String_push___boxed" / 2;
}

ops1! {
    nat_pow_of = "l_Nat_pow___boxed" / 2;
    u8_shl_of = "l_UInt8_shiftLeft___boxed" / 2;
    u16_shl_of = "l_UInt16_shiftLeft___boxed" / 2;
    u32_shl_of = "l_UInt32_shiftLeft___boxed" / 2;
    u64_shl_of = "l_UInt64_shiftLeft___boxed" / 2;
}

lean_obj::import! {
    /// `arithmeticFolders._lam_0` (`Nat.succ`).
    pap fn nat_succ_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_arithmeticFolders___lam__0___boxed" / 1;
    /// `conversionFolders._lam_0` .. `_lam_5`: the `LitValue` of `UInt8.ofNat`, `UInt16.ofNat`,
    /// `UInt32.ofNat`, `UInt64.ofNat`, `USize.ofNat` and `Char.ofNat`.
    pap fn of_nat_u8_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__0___boxed" / 1;
    pap fn of_nat_u16_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__1___boxed" / 1;
    pap fn of_nat_u32_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__2___boxed" / 1;
    pap fn of_nat_u64_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__3___boxed" / 1;
    pap fn of_nat_usize_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__4___boxed" / 1;
    pap fn of_nat_char_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__5___boxed" / 1;
}

// ----- values, instances and lambdas

fn o(c: Closure) -> Obj {
    c.into_obj()
}

/// An erased argument (a type or a proof).
fn e() -> Obj {
    Obj::boxed(0)
}

fn nat(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

/// A `UInt8`/`UInt16`/`UInt32` value, boxed as its scalar.
fn sc(x: u64) -> Obj {
    Obj::boxed(x as usize)
}

/// A `UInt64` value, boxed.
fn w64(x: u64) -> Obj {
    lean_types::Boxed::new(x).into_obj()
}

fn string(s: &str) -> Obj {
    LString::new(s).into_obj()
}

/// `instBEqOfDecidableEq` over a decision procedure.
fn beq_of(dec: Closure) -> Obj {
    slean_init::core_data::init::prelude::inst_beq_of_decidable_eq(dec.into_obj()).into_obj()
}

/// A type's `Literal` and `BEq` instances.
#[derive(Clone)]
struct Ty {
    lit: Obj,
    beq: Obj,
}

/// The instances the tables use: `Bool` and `Char` appear only where no `BEq` is needed.
struct Tys {
    nat: Ty,
    u8: Ty,
    u16: Ty,
    u32: Ty,
    u64: Ty,
    string: Ty,
    bool: Obj,
    char: Obj,
}

fn tys() -> Tys {
    Tys {
        nat: Ty {
            lit: cf::inst_literal_nat(),
            beq: beq_of(nat_dec_eq()),
        },
        u8: Ty {
            lit: cf::inst_literal_uint8(),
            beq: beq_of(u8_dec_eq()),
        },
        u16: Ty {
            lit: cf::inst_literal_uint16(),
            beq: beq_of(u16_dec_eq()),
        },
        u32: Ty {
            lit: cf::inst_literal_uint32(),
            beq: beq_of(u32_dec_eq()),
        },
        u64: Ty {
            lit: cf::inst_literal_uint64(),
            beq: beq_of(u64_dec_eq()),
        },
        string: Ty {
            lit: cf::inst_literal_string(),
            beq: beq_of(string_dec_eq()),
        },
        bool: cf::inst_literal_bool(),
        char: cf::inst_literal_char(),
    }
}

// ----- the folder builders, as the source writes them (the instances implicit)

fn mk_unary(a: &Obj, b: &Obj, f: Obj) -> Obj {
    o(p_mk_unary(e(), e(), a.clone(), b.clone(), f))
}
fn mk_binary(a: &Obj, b: &Obj, c: &Obj, f: Obj) -> Obj {
    o(p_mk_binary(
        e(),
        e(),
        e(),
        a.clone(),
        b.clone(),
        c.clone(),
        f,
    ))
}
fn mk_dec(a: &Obj, f: Closure) -> Obj {
    o(p_mk_binary_dec(e(), e(), a.clone(), a.clone(), e(), o(f)))
}
fn mk_usize_dec(f64: Closure, f32: Closure) -> Obj {
    o(p_mk_binary_usize_dec(e(), e(), o(f64), o(f32)))
}
fn mk_binary_usize(f64: Closure, f32: Closure) -> Obj {
    o(p_mk_binary_usize(o(f64), o(f32)))
}
fn right_neutral(a: &Ty, n: Obj, op: Closure) -> Obj {
    o(p_right_neutral(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        n,
        o(op),
        e(),
    ))
}
fn left_annihilator(a: &Ty, ann: Obj, zero: Obj, op: Closure) -> Obj {
    o(p_left_annihilator(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        ann,
        zero,
        o(op),
        e(),
    ))
}
fn left_right_neutral(a: &Ty, n: Obj, op: Closure) -> Obj {
    o(p_left_right_neutral(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        n,
        o(op),
        e(),
        e(),
    ))
}
fn left_right_annihilator(a: &Ty, ann: Obj, zero: Obj, op: Closure) -> Obj {
    o(p_left_right_annihilator(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        ann,
        zero,
        o(op),
        e(),
        e(),
    ))
}
fn div_shift(a: &Ty, shift: Name, pow2: Closure, log2: Closure) -> Obj {
    o(p_div_shift(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        shift.into_obj(),
        o(pow2),
        o(log2),
    ))
}
fn mul_shift(a: &Ty, shift: Name, pow2: Closure, log2: Closure) -> Obj {
    o(p_mul_shift(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        shift.into_obj(),
        o(pow2),
        o(log2),
    ))
}
fn left_right_neutral_usize(n64: u64, n32: u32) -> Obj {
    o(p_left_right_neutral_usize(w64(n64), sc(n32 as u64)))
}
fn right_neutral_usize(n64: u64, n32: u32) -> Obj {
    o(p_right_neutral_usize(w64(n64), sc(n32 as u64)))
}
fn left_right_annihilator_usize(a64: u64, a32: u32, z64: u64, z32: u32) -> Obj {
    o(p_left_right_annihilator_usize(
        w64(a64),
        sc(a32 as u64),
        w64(z64),
        sc(z32 as u64),
    ))
}
fn first(folders: Vec<Obj>) -> Obj {
    o(p_first(LArray::from_vec(folders).into_obj()))
}

type Table = Vec<(Name, Obj)>;

/// Folders and what they fold, in order.
macro_rules! table {
    ($($name:literal => $folder:expr,)*) => { vec![$((lean_name!($name), $folder)),*] };
}

/// `List (Name × Folder)`, in order.
fn to_list(t: Table) -> Obj {
    let items: Vec<Obj> = t
        .into_iter()
        .map(|(n, f)| lean_types::Prod::<Name, Obj>::new(n, f).into_obj())
        .collect();
    lean_types::List::<Obj>::from_vec(items).into_obj()
}

// ----- the tables

/// `higherOrderLiteralFolders`.
fn higher_order_literal_folders() -> Table {
    table! {
        "List.toArray" => o(p_fold_array_literal()),
    }
}

/// One `UIntN`'s instances and operations.
struct UOps {
    ty: Ty,
    name: NameLit,
    add: fn() -> Closure,
    sub: fn() -> Closure,
    mul: fn() -> Closure,
    div: fn() -> Closure,
    shl: fn() -> Closure,
    shr: fn() -> Closure,
    land: fn() -> Closure,
    lor: fn() -> Closure,
    xor: fn() -> Closure,
    shl_of: fn(Obj) -> Closure,
    log2: fn() -> Closure,
    /// The type's values, boxed.
    w: fn(u64) -> Obj,
}

fn qn(ty: NameLit, op: &str) -> Name {
    Name::str(crate::data::names::of(ty), LString::new(op))
}

/// `arithmeticFolders`.
fn arithmetic_folders(t: &Tys) -> Table {
    let n = &t.nat;
    let us = [
        UOps {
            ty: t.u8.clone(),
            name: name!("UInt8"),
            add: u8_add,
            sub: u8_sub,
            mul: u8_mul,
            div: u8_div,
            shl: u8_shl,
            shr: u8_shr,
            land: u8_land,
            lor: u8_lor,
            xor: u8_xor,
            shl_of: u8_shl_of,
            log2: u8_log2,
            w: sc,
        },
        UOps {
            ty: t.u16.clone(),
            name: name!("UInt16"),
            add: u16_add,
            sub: u16_sub,
            mul: u16_mul,
            div: u16_div,
            shl: u16_shl,
            shr: u16_shr,
            land: u16_land,
            lor: u16_lor,
            xor: u16_xor,
            shl_of: u16_shl_of,
            log2: u16_log2,
            w: sc,
        },
        UOps {
            ty: t.u32.clone(),
            name: name!("UInt32"),
            add: u32_add,
            sub: u32_sub,
            mul: u32_mul,
            div: u32_div,
            shl: u32_shl,
            shr: u32_shr,
            land: u32_land,
            lor: u32_lor,
            xor: u32_xor,
            shl_of: u32_shl_of,
            log2: u32_log2,
            w: sc,
        },
        UOps {
            ty: t.u64.clone(),
            name: name!("UInt64"),
            add: u64_add,
            sub: u64_sub,
            mul: u64_mul,
            div: u64_div,
            shl: u64_shl,
            shr: u64_shr,
            land: u64_land,
            lor: u64_lor,
            xor: u64_xor,
            shl_of: u64_shl_of,
            log2: u64_log2,
            w: w64,
        },
    ];
    let mut v: Table = vec![
        (
            lean_name!("Nat.succ"),
            mk_unary(&n.lit, &n.lit, o(nat_succ_pap())),
        ),
        (
            lean_name!("Nat.reprFast"),
            mk_unary(&n.lit, &t.string.lit, o(nat_repr_fast())),
        ),
        (
            lean_name!("Nat.add"),
            first(vec![
                mk_binary(&n.lit, &n.lit, &n.lit, o(nat_add())),
                left_right_neutral(n, nat(0), nat_add()),
            ]),
        ),
    ];
    for u in &us {
        v.push((
            qn(u.name, "add"),
            first(vec![
                mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o((u.add)())),
                left_right_neutral(&u.ty, (u.w)(0), (u.add)()),
            ]),
        ));
    }
    v.push((
        lean_name!("USize.add"),
        first(vec![
            mk_binary_usize(u64_add(), u32_add()),
            left_right_neutral_usize(0, 0),
        ]),
    ));
    v.push((
        lean_name!("Nat.sub"),
        first(vec![
            mk_binary(&n.lit, &n.lit, &n.lit, o(nat_sub())),
            left_annihilator(n, nat(0), nat(0), nat_sub()),
            right_neutral(n, nat(0), nat_sub()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "sub"),
            first(vec![
                mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o((u.sub)())),
                right_neutral(&u.ty, (u.w)(0), (u.sub)()),
            ]),
        ));
    }
    v.push((
        lean_name!("USize.sub"),
        first(vec![
            mk_binary_usize(u64_sub(), u32_sub()),
            right_neutral_usize(0, 0),
        ]),
    ));
    v.push((
        lean_name!("Nat.mul"),
        first(vec![
            mk_binary(&n.lit, &n.lit, &n.lit, o(nat_mul())),
            left_right_neutral(n, nat(1), nat_mul()),
            left_right_annihilator(n, nat(0), nat(0), nat_mul()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "mul"),
            first(vec![
                mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o((u.mul)())),
                left_right_neutral(&u.ty, (u.w)(1), (u.mul)()),
                left_right_annihilator(&u.ty, (u.w)(0), (u.w)(0), (u.mul)()),
                mul_shift(
                    &u.ty,
                    qn(u.name, "shiftLeft"),
                    (u.shl_of)((u.w)(1)),
                    (u.log2)(),
                ),
            ]),
        ));
    }
    v.push((
        lean_name!("USize.mul"),
        first(vec![
            mk_binary_usize(u64_mul(), u32_mul()),
            left_right_neutral_usize(1, 1),
            left_right_annihilator_usize(0, 0, 0, 0),
            o(p_mul_shift_usize()),
        ]),
    ));
    v.push((
        lean_name!("Nat.div"),
        first(vec![
            mk_binary(&n.lit, &n.lit, &n.lit, o(nat_div())),
            right_neutral(n, nat(1), nat_div()),
            div_shift(
                n,
                lean_name!("Nat.shiftRight"),
                nat_pow_of(nat(2)),
                nat_log2(),
            ),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "div"),
            first(vec![
                mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o((u.div)())),
                right_neutral(&u.ty, (u.w)(1), (u.div)()),
                div_shift(
                    &u.ty,
                    qn(u.name, "shiftRight"),
                    (u.shl_of)((u.w)(1)),
                    (u.log2)(),
                ),
            ]),
        ));
    }
    v.push((
        lean_name!("USize.div"),
        first(vec![
            mk_binary_usize(u64_div(), u32_div()),
            right_neutral_usize(1, 1),
            o(p_div_shift_usize()),
        ]),
    ));
    for (op, nat_op, sel) in [
        ("shiftLeft", nat_shl as fn() -> Closure, 0usize),
        ("shiftRight", nat_shr, 1),
    ] {
        v.push((
            qn(name!("Nat"), op),
            first(vec![
                mk_binary(&n.lit, &n.lit, &n.lit, o(nat_op())),
                right_neutral(n, nat(0), nat_op()),
            ]),
        ));
        for u in &us {
            let f = if sel == 0 { u.shl } else { u.shr };
            v.push((
                qn(u.name, op),
                first(vec![
                    mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o(f())),
                    right_neutral(&u.ty, (u.w)(0), f()),
                ]),
            ));
        }
        let (f64, f32) = if sel == 0 {
            (u64_shl(), u32_shl())
        } else {
            (u64_shr(), u32_shr())
        };
        v.push((
            qn(name!("USize"), op),
            first(vec![mk_binary_usize(f64, f32), right_neutral_usize(0, 0)]),
        ));
    }
    v.push((
        lean_name!("Nat.land"),
        first(vec![
            mk_binary(&n.lit, &n.lit, &n.lit, o(nat_land())),
            left_right_annihilator(n, nat(0), nat(0), nat_land()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "land"),
            first(vec![
                mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o((u.land)())),
                left_right_annihilator(&u.ty, (u.w)(0), (u.w)(0), (u.land)()),
            ]),
        ));
    }
    v.push((
        lean_name!("USize.land"),
        first(vec![
            mk_binary_usize(u64_land(), u32_land()),
            left_right_annihilator_usize(0, 0, 0, 0),
        ]),
    ));
    for (op, nat_op, sel) in [
        ("lor", nat_lor as fn() -> Closure, 0usize),
        ("xor", nat_xor, 1),
    ] {
        v.push((
            qn(name!("Nat"), op),
            first(vec![
                mk_binary(&n.lit, &n.lit, &n.lit, o(nat_op())),
                left_right_neutral(n, nat(0), nat_op()),
            ]),
        ));
        for u in &us {
            let f = if sel == 0 { u.lor } else { u.xor };
            v.push((
                qn(u.name, op),
                first(vec![
                    mk_binary(&u.ty.lit, &u.ty.lit, &u.ty.lit, o(f())),
                    left_right_neutral(&u.ty, (u.w)(0), f()),
                ]),
            ));
        }
        let (f64, f32) = if sel == 0 {
            (u64_lor(), u32_lor())
        } else {
            (u64_xor(), u32_xor())
        };
        v.push((
            qn(name!("USize"), op),
            first(vec![
                mk_binary_usize(f64, f32),
                left_right_neutral_usize(0, 0),
            ]),
        ));
    }
    v.push((lean_name!("Nat.pow"), o(p_fold_nat_pow())));
    v.push((
        lean_name!("Nat.nextPowerOfTwo"),
        mk_unary(&n.lit, &n.lit, o(nat_next_pow2())),
    ));
    v
}

/// `relationFolders`.
fn relation_folders(t: &Tys) -> Table {
    vec![
        (lean_name!("Nat.decEq"), mk_dec(&t.nat.lit, nat_dec_eq())),
        (lean_name!("Nat.decLt"), mk_dec(&t.nat.lit, nat_dec_lt())),
        (lean_name!("Nat.decLe"), mk_dec(&t.nat.lit, nat_dec_le())),
        (lean_name!("UInt8.decEq"), mk_dec(&t.u8.lit, u8_dec_eq())),
        (lean_name!("UInt8.decLt"), mk_dec(&t.u8.lit, u8_dec_lt())),
        (lean_name!("UInt8.decLe"), mk_dec(&t.u8.lit, u8_dec_le())),
        (lean_name!("UInt16.decEq"), mk_dec(&t.u16.lit, u16_dec_eq())),
        (lean_name!("UInt16.decLt"), mk_dec(&t.u16.lit, u16_dec_lt())),
        (lean_name!("UInt16.decLe"), mk_dec(&t.u16.lit, u16_dec_le())),
        (lean_name!("UInt32.decEq"), mk_dec(&t.u32.lit, u32_dec_eq())),
        (lean_name!("UInt32.decLt"), mk_dec(&t.u32.lit, u32_dec_lt())),
        (lean_name!("UInt32.decLe"), mk_dec(&t.u32.lit, u32_dec_le())),
        (lean_name!("UInt64.decEq"), mk_dec(&t.u64.lit, u64_dec_eq())),
        (lean_name!("UInt64.decLt"), mk_dec(&t.u64.lit, u64_dec_lt())),
        (lean_name!("UInt64.decLe"), mk_dec(&t.u64.lit, u64_dec_le())),
        (
            lean_name!("USize.decEq"),
            mk_usize_dec(u64_dec_eq(), u32_dec_eq()),
        ),
        (
            lean_name!("USize.decLt"),
            mk_usize_dec(u64_dec_lt(), u32_dec_lt()),
        ),
        (
            lean_name!("USize.decLe"),
            mk_usize_dec(u64_dec_le(), u32_dec_le()),
        ),
        (lean_name!("Bool.decEq"), mk_dec(&t.bool, bool_dec_eq())),
        (
            lean_name!("String.decEq"),
            mk_dec(&t.string.lit, string_dec_eq()),
        ),
    ]
}

/// `conversionFolders`: each `ofNat`/`ofNatLT` pair shares its lambda, the `toNat`s one `Folder.toNat`.
fn conversion_folders() -> Table {
    let (u8f, u16f, u32f, u64f) = (
        o(of_nat_u8_pap()),
        o(of_nat_u16_pap()),
        o(of_nat_u32_pap()),
        o(of_nat_u64_pap()),
    );
    let to_nat = o(p_to_nat());
    vec![
        (lean_name!("UInt8.ofNat"), o(p_of_nat(u8f.clone()))),
        (lean_name!("UInt16.ofNat"), o(p_of_nat(u16f.clone()))),
        (lean_name!("UInt32.ofNat"), o(p_of_nat(u32f.clone()))),
        (lean_name!("UInt64.ofNat"), o(p_of_nat(u64f.clone()))),
        (
            lean_name!("USize.ofNat"),
            o(p_of_nat(o(of_nat_usize_pap()))),
        ),
        (lean_name!("Char.ofNat"), o(p_of_nat(o(of_nat_char_pap())))),
        (lean_name!("UInt8.ofNatLT"), o(p_of_nat_lt(u8f))),
        (lean_name!("UInt16.ofNatLT"), o(p_of_nat_lt(u16f))),
        (lean_name!("UInt32.ofNatLT"), o(p_of_nat_lt(u32f))),
        (lean_name!("UInt64.ofNatLT"), o(p_of_nat_lt(u64f))),
        (lean_name!("UInt8.toNat"), to_nat.clone()),
        (lean_name!("UInt16.toNat"), to_nat.clone()),
        (lean_name!("UInt32.toNat"), to_nat.clone()),
        (lean_name!("UInt64.toNat"), to_nat.clone()),
        (lean_name!("USize.toNat"), to_nat),
    ]
}

/// `stringFolders`.
fn string_folders(t: &Tys) -> Table {
    let s = &t.string;
    vec![
        (
            lean_name!("String.append"),
            first(vec![
                mk_binary(&s.lit, &s.lit, &s.lit, o(string_append())),
                left_right_neutral(s, string(""), string_append()),
            ]),
        ),
        (
            lean_name!("String.length"),
            mk_unary(&s.lit, &t.nat.lit, o(string_length())),
        ),
        (
            lean_name!("String.push"),
            mk_binary(&s.lit, &t.char, &s.lit, o(string_push())),
        ),
    ]
}

/// `taskFolders`.
fn task_folders() -> Table {
    table! {
        "Task.get" => o(p_fold_task_get()),
    }
}

/// The tables, built once (spec 002 FR16); `builtinFolders` from the same folder objects.
static TABLES: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let t = tys();
    let lists = [
        arithmetic_folders(&t),
        relation_folders(&t),
        conversion_folders(),
        higher_order_literal_folders(),
        string_folders(&t),
        task_folders(),
    ];
    let objs: Vec<Obj> = lists.iter().map(|l| to_list(l.clone())).collect();
    // `builtinFolders`: the lists concatenated, inserted in order into an empty `SMap`
    // (`List.foldl (init := {}) fun s (declName, folder) => s.insert declName folder`)
    let mut map = {
        use slean_rt::containers::smap::SMapExt as _;
        lean_types::lean::data::s_map::SMap::<Name, Obj>::empty()
    };
    for l in lists.iter() {
        for (n, f) in l {
            use slean_rt::containers::smap::SMapExt as _;
            map = map.insert(n.clone(), f.clone());
        }
    }
    let mut all = objs;
    all.push(map.into_obj());
    LArray::from_vec(all).into_obj()
});

fn table(i: usize) -> Obj {
    LArray::<Obj>::cast_ref(TABLES.get())
        .get(i)
        .cloned()
        .expect("six tables and the map")
}

/// `arithmeticFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn arithmetic_folders_entry() -> Obj {
    table(0)
}
/// `relationFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.relationFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn relation_folders_entry() -> Obj {
    table(1)
}
/// `conversionFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn conversion_folders_entry() -> Obj {
    table(2)
}
/// `higherOrderLiteralFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.higherOrderLiteralFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn higher_order_literal_folders_entry() -> Obj {
    table(3)
}
/// `stringFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.stringFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn string_folders_entry() -> Obj {
    table(4)
}
/// `taskFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.taskFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn task_folders_entry() -> Obj {
    table(5)
}
/// `builtinFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.builtinFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn builtin_folders_entry() -> Obj {
    table(6)
}

/// Port entries of the tables' scalar lambdas (`Nat.succ` and the `ofNat` conversions), which the
/// tables reach as closures of their exported symbols.
pub mod lam_entries {
    use lean_obj::Nat;
    use lean_types::lean::compiler::lcnf::basic::{LitValue, LitValueApi as _};

    /// `v` modulo `2^bits` (`UIntN.ofNat`).
    fn of_nat_bits(v: &Nat, bits: u32) -> u64 {
        let mask = if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };
        v.land(&Nat::from_u64(mask)).to_u64().unwrap_or(0)
    }

    /// `arithmeticFolders._lam_0`: `Nat.succ` (`n + 1`).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.arithmeticFolders._lam_0", boxed)]
    pub fn nat_succ(n: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        Nat::cast_ref(n).add(&Nat::small(1)).into_obj()
    }
    /// `conversionFolders._lam_0`: `.uint8 (UInt8.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_0", boxed)]
    pub fn of_nat_u8(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint8(of_nat_bits(Nat::cast_ref(v), 8) as u8).into_obj()
    }
    /// `conversionFolders._lam_1`: `.uint16 (UInt16.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_1", boxed)]
    pub fn of_nat_u16(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint16(of_nat_bits(Nat::cast_ref(v), 16) as u16).into_obj()
    }
    /// `conversionFolders._lam_2`: `.uint32 (UInt32.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_2", boxed)]
    pub fn of_nat_u32(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint32(of_nat_bits(Nat::cast_ref(v), 32) as u32).into_obj()
    }
    /// `conversionFolders._lam_3`: `.uint64 (UInt64.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_3", boxed)]
    pub fn of_nat_u64(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint64(of_nat_bits(Nat::cast_ref(v), 64)).into_obj()
    }
    /// `conversionFolders._lam_4`: `.usize (UInt64.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_4", boxed)]
    pub fn of_nat_usize(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::usize(of_nat_bits(Nat::cast_ref(v), 64)).into_obj()
    }
    /// `conversionFolders._lam_5`: `.uint32 (Char.ofNat v).val`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_5", boxed)]
    pub fn of_nat_char(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint32(crate::compiler::lcnf::constant_fold::char_of_nat(
            Nat::cast_ref(v),
        ))
        .into_obj()
    }
}

/// Port entries of the folder combinators' `autoParam` constants (`Folder.leftNeutral._auto_1`
/// and the rest): every one is the tactic sequence `simp` (`_h : … := by simp`), one syntax tree
/// built once (spec 002 FR16) as Lean's closed term builds it.
pub mod auto_entries {
    use lean_obj::{LArray, LString};
    use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};

    use crate::core::rt::names::name;

    static BY_SIMP: lean_obj::LeanLazy<Syntax> = lean_obj::LeanLazy::new(|| {
        let node = |kind: Name, args: Vec<Syntax>| {
            Syntax::node(SourceInfo::none(), kind, LArray::from_vec(args))
        };
        let tactic = |k: &str| name(&["Lean", "Parser", "Tactic", k]);
        let null_empty = node(name(&["null"]), Vec::new());
        let opt_config = node(tactic("optConfig"), vec![null_empty.clone()]);
        let simp = node(
            tactic("simp"),
            vec![
                Syntax::atom(SourceInfo::none(), LString::new("simp")),
                opt_config,
                null_empty.clone(),
                null_empty.clone(),
                null_empty.clone(),
                null_empty,
            ],
        );
        let seq1 = node(
            tactic("tacticSeq1Indented"),
            vec![node(name(&["null"]), vec![simp])],
        );
        node(tactic("tacticSeq"), vec![seq1])
    });

    fn by_simp() -> Syntax {
        BY_SIMP.get().clone()
    }

    /// `Folder.leftNeutral._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftNeutral._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_neutral_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.rightNeutral._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightNeutral._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn right_neutral_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.leftAnnihilator._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftAnnihilator._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_annihilator_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.rightAnnihilator._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightAnnihilator._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn right_annihilator_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.leftRightNeutral._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightNeutral._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_right_neutral_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.leftRightNeutral._auto_3`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightNeutral._auto_3",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_right_neutral_auto_3() -> Syntax {
        by_simp()
    }
    /// `Folder.leftRightAnnihilator._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightAnnihilator._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_right_annihilator_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.leftRightAnnihilator._auto_3`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightAnnihilator._auto_3",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn left_right_annihilator_auto_3() -> Syntax {
        by_simp()
    }
}
