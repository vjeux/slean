//! The builtin folder tables of `Lean.Compiler.LCNF.Simp.ConstantFold`
//! (`src/Lean/Compiler/LCNF/Simp/ConstantFold.lean`, Copyright Lean FRO, Apache 2.0):
//! `arithmeticFolders`, `relationFolders`, `conversionFolders`, `higherOrderLiteralFolders`,
//! `stringFolders`, `hashFolders`, `taskFolders`, `charFolders` and `builtinFolders`. Each table is
//! built once per process (spec 002 FR16); each folder is the closure of its exported `Folder`
//! function (the Rust ports of `constant_fold.rs`) over the instances, values and operations the
//! source names, each operation the closure of its compiled symbol.

use crate::compiler::lcnf::constant_fold as cf;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::prelude::*;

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
    pap fn p_left_neutral_usize(n64: Obj, n32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftNeutralUSize___boxed" / 9;
    pap fn p_right_neutral_usize(n64: Obj, n32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightNeutralUSize___boxed" / 9;
    pap fn p_left_annihilator_usize(a64: Obj, a32: Obj, z64: Obj, z32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftAnnihilatorUSize___boxed" / 11;
    pap fn p_right_annihilator_usize(a64: Obj, a32: Obj, z64: Obj, z32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightAnnihilatorUSize___boxed" / 11;
    pap fn p_right_neutral(t0: Obj, a: Obj, beq: Obj, n: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightNeutral___boxed" / 13;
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
    pap fn p_to_nat() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_toNat___boxed" / 7;
    pap fn p_fold_nat_pow() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldNatPow___boxed" / 7;
    pap fn p_fold_task_get() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldTaskGet___boxed" / 7;
    pap fn p_fold_array_literal() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_foldArrayLiteral___boxed" / 7;
}
// spec 036 FR4: `Folder.ofNatLT` was added in v4.34.

lean_obj::import! {
    pap fn p_of_nat_lt(f: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_ofNatLT___boxed" / 8;
}

lean_obj::import! {
    pap fn p_left_annihilator(t0: Obj, t1: Obj, t2: Obj, a: Obj, beq: Obj, c: Obj, ann: Obj, zero: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_leftAnnihilator___boxed" / 17;
    pap fn p_right_annihilator(t0: Obj, t1: Obj, t2: Obj, b: Obj, beq: Obj, c: Obj, ann: Obj, zero: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_rightAnnihilator___boxed" / 17;
    pap fn p_mk_unary_usize(f64: Obj, f32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkUnaryUSize___boxed" / 9;
    pap fn p_mk_unary_to_usize(t0: Obj, a: Obj, f64: Obj, f32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkUnaryToUSize___boxed" / 11;
    pap fn p_mk_unary_of_usize(t0: Obj, b: Obj, beq: Obj, f64: Obj, f32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_mkUnaryOfUSize___boxed" / 12;
    pap fn p_same_arg(t0: Obj, t1: Obj, c: Obj, zero: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_sameArg___boxed" / 13;
    pap fn p_same_arg_usize(z64: Obj, z32: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_sameArgUSize___boxed" / 9;
    pap fn p_idempotent(t0: Obj, op: Obj, h: Obj) -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_idempotent___boxed" / 10;
    pap fn p_char_of_nat() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_charOfNat___boxed" / 7;
    pap fn p_get_obj_tag_nat() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_getObjTagNat___boxed" / 7;
    pap fn p_nat_ctor_idx() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_Folder_natCtorIdx___boxed" / 7;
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
    nat_mod = "l_Nat_mod___boxed" / 2; nat_shl = "l_Nat_shiftLeft___boxed" / 2;
    nat_shr = "l_Nat_shiftRight___boxed" / 2; nat_land = "l_Nat_land___boxed" / 2;
    nat_lor = "l_Nat_lor___boxed" / 2; nat_xor = "l_Nat_xor___boxed" / 2;
    nat_pow = "l_Nat_pow___boxed" / 2; nat_log2 = "l_Nat_log2___boxed" / 1;
    nat_beq = "l_Nat_beq___boxed" / 2; nat_ble = "l_Nat_ble___boxed" / 2;
    nat_blt = "l_Nat_blt___boxed" / 2; nat_test_bit = "l_Nat_testBit___boxed" / 2;
    nat_dec_eq = "l_Nat_decEq___boxed" / 2; nat_dec_lt = "l_Nat_decLt___boxed" / 2;
    nat_dec_le = "l_Nat_decLe___boxed" / 2; nat_next_pow2 = "l_Nat_nextPowerOfTwo___boxed" / 1;
    nat_repr_fast = "l_Nat_reprFast" / 1;
    u8_add = "l_UInt8_add___boxed" / 2; u8_sub = "l_UInt8_sub___boxed" / 2;
    u8_mul = "l_UInt8_mul___boxed" / 2; u8_div = "l_UInt8_div___boxed" / 2;
    u8_mod = "l_UInt8_mod___boxed" / 2; u8_shl = "l_UInt8_shiftLeft___boxed" / 2;
    u8_shr = "l_UInt8_shiftRight___boxed" / 2; u8_land = "l_UInt8_land___boxed" / 2;
    u8_lor = "l_UInt8_lor___boxed" / 2; u8_xor = "l_UInt8_xor___boxed" / 2;
    u8_complement = "l_UInt8_complement___boxed" / 1; u8_neg = "l_UInt8_neg___boxed" / 1;
    u8_log2 = "l_UInt8_log2___boxed" / 1; u8_dec_eq = "l_UInt8_decEq___boxed" / 2;
    u8_dec_lt = "l_UInt8_decLt___boxed" / 2; u8_dec_le = "l_UInt8_decLe___boxed" / 2;
    u8_of_nat_clamp = "l_UInt8_ofNatClamp___boxed" / 1;
    u8_to_u16 = "l_UInt8_toUInt16___boxed" / 1; u8_to_u32 = "l_UInt8_toUInt32___boxed" / 1;
    u8_to_u64 = "l_UInt8_toUInt64___boxed" / 1;
    u16_add = "l_UInt16_add___boxed" / 2; u16_sub = "l_UInt16_sub___boxed" / 2;
    u16_mul = "l_UInt16_mul___boxed" / 2; u16_div = "l_UInt16_div___boxed" / 2;
    u16_mod = "l_UInt16_mod___boxed" / 2; u16_shl = "l_UInt16_shiftLeft___boxed" / 2;
    u16_shr = "l_UInt16_shiftRight___boxed" / 2; u16_land = "l_UInt16_land___boxed" / 2;
    u16_lor = "l_UInt16_lor___boxed" / 2; u16_xor = "l_UInt16_xor___boxed" / 2;
    u16_complement = "l_UInt16_complement___boxed" / 1; u16_neg = "l_UInt16_neg___boxed" / 1;
    u16_log2 = "l_UInt16_log2___boxed" / 1; u16_dec_eq = "l_UInt16_decEq___boxed" / 2;
    u16_dec_lt = "l_UInt16_decLt___boxed" / 2; u16_dec_le = "l_UInt16_decLe___boxed" / 2;
    u16_of_nat_clamp = "l_UInt16_ofNatClamp___boxed" / 1;
    u16_to_u8 = "l_UInt16_toUInt8___boxed" / 1; u16_to_u32 = "l_UInt16_toUInt32___boxed" / 1;
    u16_to_u64 = "l_UInt16_toUInt64___boxed" / 1;
    u32_add = "l_UInt32_add___boxed" / 2; u32_sub = "l_UInt32_sub___boxed" / 2;
    u32_mul = "l_UInt32_mul___boxed" / 2; u32_div = "l_UInt32_div___boxed" / 2;
    u32_mod = "l_UInt32_mod___boxed" / 2; u32_shl = "l_UInt32_shiftLeft___boxed" / 2;
    u32_shr = "l_UInt32_shiftRight___boxed" / 2; u32_land = "l_UInt32_land___boxed" / 2;
    u32_lor = "l_UInt32_lor___boxed" / 2; u32_xor = "l_UInt32_xor___boxed" / 2;
    u32_complement = "l_UInt32_complement___boxed" / 1; u32_neg = "l_UInt32_neg___boxed" / 1;
    u32_log2 = "l_UInt32_log2___boxed" / 1; u32_dec_eq = "l_UInt32_decEq___boxed" / 2;
    u32_dec_lt = "l_UInt32_decLt___boxed" / 2; u32_dec_le = "l_UInt32_decLe___boxed" / 2;
    u32_of_nat_clamp = "l_UInt32_ofNatClamp___boxed" / 1;
    u32_to_u8 = "l_UInt32_toUInt8___boxed" / 1; u32_to_u16 = "l_UInt32_toUInt16___boxed" / 1;
    u32_to_u64 = "l_UInt32_toUInt64___boxed" / 1;
    u64_add = "l_UInt64_add___boxed" / 2; u64_sub = "l_UInt64_sub___boxed" / 2;
    u64_mul = "l_UInt64_mul___boxed" / 2; u64_div = "l_UInt64_div___boxed" / 2;
    u64_mod = "l_UInt64_mod___boxed" / 2; u64_shl = "l_UInt64_shiftLeft___boxed" / 2;
    u64_shr = "l_UInt64_shiftRight___boxed" / 2; u64_land = "l_UInt64_land___boxed" / 2;
    u64_lor = "l_UInt64_lor___boxed" / 2; u64_xor = "l_UInt64_xor___boxed" / 2;
    u64_complement = "l_UInt64_complement___boxed" / 1; u64_neg = "l_UInt64_neg___boxed" / 1;
    u64_log2 = "l_UInt64_log2___boxed" / 1; u64_dec_eq = "l_UInt64_decEq___boxed" / 2;
    u64_dec_lt = "l_UInt64_decLt___boxed" / 2; u64_dec_le = "l_UInt64_decLe___boxed" / 2;
    u64_of_nat_clamp = "l_UInt64_ofNatClamp___boxed" / 1;
    u64_to_u8 = "l_UInt64_toUInt8___boxed" / 1; u64_to_u16 = "l_UInt64_toUInt16___boxed" / 1;
    u64_to_u32 = "l_UInt64_toUInt32___boxed" / 1;
    usize_land = "l_USize_land___boxed" / 2; usize_lor = "l_USize_lor___boxed" / 2;
    bool_dec_eq = "l_Bool_decEq___boxed" / 2; bool_to_nat = "l_Bool_toNat___boxed" / 1;
    bool_to_u8 = "l_Bool_toUInt8___boxed" / 1; bool_to_u16 = "l_Bool_toUInt16___boxed" / 1;
    bool_to_u32 = "l_Bool_toUInt32___boxed" / 1; bool_to_u64 = "l_Bool_toUInt64___boxed" / 1;
    string_dec_eq = "l_String_decEq___boxed" / 2; string_append = "l_String_append___boxed" / 2;
    string_length = "l_String_length___boxed" / 1; string_push = "l_String_push___boxed" / 2;
    string_hash = "l_String_hash___boxed" / 1;
    string_utf8_byte_size = "l_String_utf8ByteSize___boxed" / 1;
    char_utf8_size = "l_Char_utf8Size___boxed" / 1; mix_hash = "l_mixHash___boxed" / 2;
}

ops1! {
    nat_pow_of = "l_Nat_pow___boxed" / 2;
    u8_shl_of = "l_UInt8_shiftLeft___boxed" / 2;
    u16_shl_of = "l_UInt16_shiftLeft___boxed" / 2;
    u32_shl_of = "l_UInt32_shiftLeft___boxed" / 2;
    u64_shl_of = "l_UInt64_shiftLeft___boxed" / 2;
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

/// A `UInt8`/`UInt16`/`UInt32` or `Bool` value, boxed as its scalar.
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

fn qname(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |p, x| Name::str(p, LString::new(x)))
}

fn qname_obj(s: &str) -> Obj {
    qname(s).into_obj()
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

struct Tys {
    nat: Ty,
    u8: Ty,
    u16: Ty,
    u32: Ty,
    u64: Ty,
    bool: Ty,
    string: Ty,
    char: Ty,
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
        bool: Ty {
            lit: cf::inst_literal_bool(),
            beq: beq_of(bool_dec_eq()),
        },
        string: Ty {
            lit: cf::inst_literal_string(),
            beq: beq_of(string_dec_eq()),
        },
        char: Ty {
            lit: cf::inst_literal_char(),
            beq: e(),
        },
    }
}

lean_obj::import! {
    /// `arithmeticFolders._lam_0` (`Nat.succ`).
    pap fn nat_succ_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_arithmeticFolders___lam__0___boxed" / 1;
}

// v4.36 added conversionFolders._lam_6..37; <= v4.35 holds conversionFolders and all of its
// lambdas in ports-compat.txt (spec 036 FR4), so keep the v4.36 lambda externs off <= v4.35 to
// avoid undefined `conversionFolders___lam__6___boxed` references at link time.

lean_obj::import! {
    /// `conversionFolders._lam_0` (`id` on `UInt64`).
    pap fn id_u64_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__0___boxed" / 1;
    /// `conversionFolders._lam_1` (`id` on `UInt32`).
    pap fn id_u32_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__1___boxed" / 1;
    /// `conversionFolders._lam_2` (`fun v => .usize (UInt64.ofNat v)`).
    pap fn of_nat_usize_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__2___boxed" / 1;
    /// `conversionFolders._lam_3` (`fun v => .uint64 (UInt64.ofNat v)`).
    pap fn of_nat_u64_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__3___boxed" / 1;
    /// `conversionFolders._lam_4` (`fun v => .uint32 (UInt32.ofNat v)`).
    pap fn of_nat_u32_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__4___boxed" / 1;
    /// `conversionFolders._lam_5` (`fun v => .uint16 (UInt16.ofNat v)`).
    pap fn of_nat_u16_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__5___boxed" / 1;
    /// `conversionFolders._lam_6` (`fun v => .uint8 (UInt8.ofNat v)`).
    pap fn of_nat_u8_pap() -> Closure =
        "l_Lean_Compiler_LCNF_Simp_ConstantFold_conversionFolders___lam__6___boxed" / 1;
}

/// `id` on `UInt32`.
fn id_u32() -> Obj {
    o(id_u32_pap())
}

/// `id` on `UInt64`.
fn id_u64() -> Obj {
    o(id_u64_pap())
}

/// `fun v => .uintN (UIntN.ofNat v)` (`.usize (UInt64.ofNat v)` for `bits = 0`): the ported
/// lambda's closure.
fn of_nat_lit(bits: u32) -> Obj {
    o(match bits {
        8 => of_nat_u8_pap(),
        16 => of_nat_u16_pap(),
        32 => of_nat_u32_pap(),
        64 => of_nat_u64_pap(),
        _ => of_nat_usize_pap(),
    })
}

/// `Nat.succ` as a function: the ported lambda's closure (no native closure: the tables live in
/// an environment extension, which snapshots compact).
fn nat_succ() -> Obj {
    o(nat_succ_pap())
}

// ----- the folder builders, as the source writes them (the instances implicit)

fn mk_unary(a: &Ty, b: &Ty, f: Obj) -> Obj {
    o(p_mk_unary(e(), e(), a.lit.clone(), b.lit.clone(), f))
}
fn mk_binary(a: &Ty, b: &Ty, c: &Ty, f: Obj) -> Obj {
    o(p_mk_binary(
        e(),
        e(),
        e(),
        a.lit.clone(),
        b.lit.clone(),
        c.lit.clone(),
        f,
    ))
}
fn mk_dec(a: &Ty, f: Closure) -> Obj {
    o(p_mk_binary_dec(
        e(),
        e(),
        a.lit.clone(),
        a.lit.clone(),
        e(),
        o(f),
    ))
}
fn mk_usize_dec(f64: Closure, f32: Closure) -> Obj {
    o(p_mk_binary_usize_dec(e(), e(), o(f64), o(f32)))
}
fn mk_binary_usize(f64: Closure, f32: Closure) -> Obj {
    o(p_mk_binary_usize(o(f64), o(f32)))
}
fn mk_unary_usize(f64: Closure, f32: Closure) -> Obj {
    o(p_mk_unary_usize(o(f64), o(f32)))
}
fn mk_unary_to_usize(a: &Ty, f64: Obj, f32: Obj) -> Obj {
    o(p_mk_unary_to_usize(e(), a.lit.clone(), f64, f32))
}
fn mk_unary_of_usize(b: &Ty, f64: Obj, f32: Obj) -> Obj {
    o(p_mk_unary_of_usize(
        e(),
        b.lit.clone(),
        b.beq.clone(),
        f64,
        f32,
    ))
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
fn left_annihilator(a: &Ty, c: &Ty, ann: Obj, zero: Obj, op: Closure) -> Obj {
    // spec 036 FR4: v4.36 generalized `leftAnnihilator` across three types `(α, β, γ)` (arity 17);
    // <= v4.35 has a single type `α` (arity 14, 7 fixed args).
    let _ = c;

    o(p_left_annihilator(
        e(),
        e(),
        e(),
        a.lit.clone(),
        a.beq.clone(),
        c.lit.clone(),
        ann,
        zero,
        o(op),
        e(),
    ))
}
fn right_annihilator(b: &Ty, c: &Ty, ann: Obj, zero: Obj, op: Closure) -> Obj {
    // spec 036 FR4: v4.36 generalized `rightAnnihilator` across three types `(α, β, γ)` (arity 17);
    // <= v4.35 has a single type `α` (arity 14, 7 fixed args).
    let _ = c;

    o(p_right_annihilator(
        e(),
        e(),
        e(),
        b.lit.clone(),
        b.beq.clone(),
        c.lit.clone(),
        ann,
        zero,
        o(op),
        e(),
    ))
}
fn same_arg(c: &Ty, zero: Obj, op: Closure) -> Obj {
    o(p_same_arg(e(), e(), c.lit.clone(), zero, o(op), e()))
}
fn idempotent(op: Closure) -> Obj {
    o(p_idempotent(e(), o(op), e()))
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
fn div_shift(a: &Ty, shift: &str, pow2: Closure, log2: Closure) -> Obj {
    o(p_div_shift(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        qname_obj(shift),
        o(pow2),
        o(log2),
    ))
}
fn mul_shift(a: &Ty, shift: &str, pow2: Closure, log2: Closure) -> Obj {
    o(p_mul_shift(
        e(),
        a.lit.clone(),
        a.beq.clone(),
        qname_obj(shift),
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
fn left_annihilator_usize(a64: u64, a32: u32, z64: u64, z32: u32) -> Obj {
    o(p_left_annihilator_usize(
        w64(a64),
        sc(a32 as u64),
        w64(z64),
        sc(z32 as u64),
    ))
}
fn right_annihilator_usize(a64: u64, a32: u32, z64: u64, z32: u32) -> Obj {
    o(p_right_annihilator_usize(
        w64(a64),
        sc(a32 as u64),
        w64(z64),
        sc(z32 as u64),
    ))
}
fn left_right_annihilator_usize(a64: u64, a32: u32, z64: u64, z32: u32) -> Obj {
    o(p_left_right_annihilator_usize(
        w64(a64),
        sc(a32 as u64),
        w64(z64),
        sc(z32 as u64),
    ))
}
fn same_arg_usize(z64: u64, z32: u32) -> Obj {
    o(p_same_arg_usize(w64(z64), sc(z32 as u64)))
}
fn first(folders: Vec<Obj>) -> Obj {
    o(p_first(LArray::from_vec(folders).into_obj()))
}

type Table = Vec<(&'static str, Obj)>;

/// `List (Name × Folder)`, in order.
fn to_list(t: Table) -> Obj {
    let items: Vec<Obj> = t
        .into_iter()
        .map(|(n, f)| lean_types::Prod::<Name, Obj>::new(qname(n), f).into_obj())
        .collect();
    lean_types::List::<Obj>::from_vec(items).into_obj()
}

// ----- the tables

/// `higherOrderLiteralFolders`.
fn higher_order_literal_folders() -> Table {
    vec![("List.toArray", o(p_fold_array_literal()))]
}

/// One `UIntN`'s arithmetic folders: `(add, sub, mul, div, mod, shl, shr, land, lor, xor)`.
struct UOps {
    ty: Ty,
    name: &'static str,
    max: u64,
    add: fn() -> Closure,
    sub: fn() -> Closure,
    mul: fn() -> Closure,
    div: fn() -> Closure,
    md: fn() -> Closure,
    shl: fn() -> Closure,
    shr: fn() -> Closure,
    land: fn() -> Closure,
    lor: fn() -> Closure,
    xor: fn() -> Closure,
    shl_of: fn(Obj) -> Closure,
    log2: fn() -> Closure,
    complement: fn() -> Closure,
    neg: fn() -> Closure,
    w: fn(u64) -> Obj,
}

fn qn(ty: &'static str, op: &str) -> &'static str {
    Box::leak(format!("{ty}.{op}").into_boxed_str())
}

/// `arithmeticFolders`.
fn arithmetic_folders(t: &Tys) -> Table {
    let n = &t.nat;
    let us = [
        UOps {
            ty: t.u8.clone(),
            name: "UInt8",
            max: 0xff,
            add: u8_add,
            sub: u8_sub,
            mul: u8_mul,
            div: u8_div,
            md: u8_mod,
            shl: u8_shl,
            shr: u8_shr,
            land: u8_land,
            lor: u8_lor,
            xor: u8_xor,
            shl_of: u8_shl_of,
            log2: u8_log2,
            complement: u8_complement,
            neg: u8_neg,
            w: sc,
        },
        UOps {
            ty: t.u16.clone(),
            name: "UInt16",
            max: 0xffff,
            add: u16_add,
            sub: u16_sub,
            mul: u16_mul,
            div: u16_div,
            md: u16_mod,
            shl: u16_shl,
            shr: u16_shr,
            land: u16_land,
            lor: u16_lor,
            xor: u16_xor,
            shl_of: u16_shl_of,
            log2: u16_log2,
            complement: u16_complement,
            neg: u16_neg,
            w: sc,
        },
        UOps {
            ty: t.u32.clone(),
            name: "UInt32",
            max: 0xffff_ffff,
            add: u32_add,
            sub: u32_sub,
            mul: u32_mul,
            div: u32_div,
            md: u32_mod,
            shl: u32_shl,
            shr: u32_shr,
            land: u32_land,
            lor: u32_lor,
            xor: u32_xor,
            shl_of: u32_shl_of,
            log2: u32_log2,
            complement: u32_complement,
            neg: u32_neg,
            w: sc,
        },
        UOps {
            ty: t.u64.clone(),
            name: "UInt64",
            max: u64::MAX,
            add: u64_add,
            sub: u64_sub,
            mul: u64_mul,
            div: u64_div,
            md: u64_mod,
            shl: u64_shl,
            shr: u64_shr,
            land: u64_land,
            lor: u64_lor,
            xor: u64_xor,
            shl_of: u64_shl_of,
            log2: u64_log2,
            complement: u64_complement,
            neg: u64_neg,
            w: w64,
        },
    ];
    let mut v: Table = vec![
        ("Nat.succ", mk_unary(n, n, nat_succ())),
        ("Nat.reprFast", mk_unary(n, &t.string, o(nat_repr_fast()))),
        (
            "Nat.add",
            first(vec![
                mk_binary(n, n, n, o(nat_add())),
                left_right_neutral(n, nat(0), nat_add()),
            ]),
        ),
    ];
    for u in &us {
        v.push((
            qn(u.name, "add"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.add)())),
                left_right_neutral(&u.ty, (u.w)(0), (u.add)()),
            ]),
        ));
    }
    v.push((
        "USize.add",
        first(vec![
            mk_binary_usize(u64_add(), u32_add()),
            left_right_neutral_usize(0, 0),
        ]),
    ));
    v.push((
        "Nat.sub",
        first(vec![
            mk_binary(n, n, n, o(nat_sub())),
            left_annihilator(n, n, nat(0), nat(0), nat_sub()),
            right_neutral(n, nat(0), nat_sub()),
            same_arg(n, nat(0), nat_sub()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "sub"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.sub)())),
                right_neutral(&u.ty, (u.w)(0), (u.sub)()),
                same_arg(&u.ty, (u.w)(0), (u.sub)()),
            ]),
        ));
    }
    v.push((
        "USize.sub",
        first(vec![
            mk_binary_usize(u64_sub(), u32_sub()),
            right_neutral_usize(0, 0),
            same_arg_usize(0, 0),
        ]),
    ));
    v.push((
        "Nat.mul",
        first(vec![
            mk_binary(n, n, n, o(nat_mul())),
            left_right_neutral(n, nat(1), nat_mul()),
            left_right_annihilator(n, nat(0), nat(0), nat_mul()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "mul"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.mul)())),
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
        "USize.mul",
        first(vec![
            mk_binary_usize(u64_mul(), u32_mul()),
            left_right_neutral_usize(1, 1),
            left_right_annihilator_usize(0, 0, 0, 0),
            o(p_mul_shift_usize()),
        ]),
    ));
    v.push((
        "Nat.div",
        first(vec![
            mk_binary(n, n, n, o(nat_div())),
            right_neutral(n, nat(1), nat_div()),
            left_annihilator(n, n, nat(0), nat(0), nat_div()),
            div_shift(n, "Nat.shiftRight", nat_pow_of(nat(2)), nat_log2()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "div"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.div)())),
                right_neutral(&u.ty, (u.w)(1), (u.div)()),
                left_annihilator(&u.ty, &u.ty, (u.w)(0), (u.w)(0), (u.div)()),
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
        "USize.div",
        first(vec![
            mk_binary_usize(u64_div(), u32_div()),
            right_neutral_usize(1, 1),
            left_annihilator_usize(0, 0, 0, 0),
            o(p_div_shift_usize()),
        ]),
    ));
    v.push((
        "Nat.mod",
        first(vec![
            mk_binary(n, n, n, o(nat_mod())),
            right_neutral(n, nat(0), nat_mod()),
            left_annihilator(n, n, nat(0), nat(0), nat_mod()),
            right_annihilator(n, n, nat(1), nat(0), nat_mod()),
            same_arg(n, nat(0), nat_mod()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "mod"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.md)())),
                right_neutral(&u.ty, (u.w)(0), (u.md)()),
                left_annihilator(&u.ty, &u.ty, (u.w)(0), (u.w)(0), (u.md)()),
                right_annihilator(&u.ty, &u.ty, (u.w)(1), (u.w)(0), (u.md)()),
                same_arg(&u.ty, (u.w)(0), (u.md)()),
            ]),
        ));
    }
    v.push((
        "USize.mod",
        first(vec![
            mk_binary_usize(u64_mod(), u32_mod()),
            right_neutral_usize(0, 0),
            left_annihilator_usize(0, 0, 0, 0),
            right_annihilator_usize(1, 1, 0, 0),
            same_arg_usize(0, 0),
        ]),
    ));
    for (op, nat_op, sel) in [
        ("shiftLeft", nat_shl as fn() -> Closure, 0usize),
        ("shiftRight", nat_shr, 1),
    ] {
        // v4.37 folds `Nat.shiftLeft` with `foldNatShiftLeft` (only below `natShiftLeftThreshold`:
        // the runtime aborts on larger shift amounts).
        let fold = if sel == 0 && slean_version::TARGET.minor() >= 37 {
            fold_nat_shift_left_v4_37()
        } else {
            mk_binary(n, n, n, o(nat_op()))
        };
        v.push((
            qn("Nat", op),
            first(vec![
                fold,
                right_neutral(n, nat(0), nat_op()),
                left_annihilator(n, n, nat(0), nat(0), nat_op()),
            ]),
        ));
        for u in &us {
            let f = if sel == 0 { u.shl } else { u.shr };
            v.push((
                qn(u.name, op),
                first(vec![
                    mk_binary(&u.ty, &u.ty, &u.ty, o(f())),
                    right_neutral(&u.ty, (u.w)(0), f()),
                    left_annihilator(&u.ty, &u.ty, (u.w)(0), (u.w)(0), f()),
                ]),
            ));
        }
        let (f64, f32) = if sel == 0 {
            (u64_shl(), u32_shl())
        } else {
            (u64_shr(), u32_shr())
        };
        v.push((
            qn("USize", op),
            first(vec![
                mk_binary_usize(f64, f32),
                right_neutral_usize(0, 0),
                left_annihilator_usize(0, 0, 0, 0),
            ]),
        ));
    }
    v.push((
        "Nat.land",
        first(vec![
            mk_binary(n, n, n, o(nat_land())),
            left_right_annihilator(n, nat(0), nat(0), nat_land()),
            idempotent(nat_land()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "land"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.land)())),
                left_right_annihilator(&u.ty, (u.w)(0), (u.w)(0), (u.land)()),
                left_right_neutral(&u.ty, (u.w)(u.max), (u.land)()),
                idempotent((u.land)()),
            ]),
        ));
    }
    v.push((
        "USize.land",
        first(vec![
            mk_binary_usize(u64_land(), u32_land()),
            left_right_annihilator_usize(0, 0, 0, 0),
            left_right_neutral_usize(u64::MAX, u32::MAX),
            idempotent(usize_land()),
        ]),
    ));
    v.push((
        "Nat.lor",
        first(vec![
            mk_binary(n, n, n, o(nat_lor())),
            left_right_neutral(n, nat(0), nat_lor()),
            idempotent(nat_lor()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "lor"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.lor)())),
                left_right_neutral(&u.ty, (u.w)(0), (u.lor)()),
                left_right_annihilator(&u.ty, (u.w)(u.max), (u.w)(u.max), (u.lor)()),
                idempotent((u.lor)()),
            ]),
        ));
    }
    v.push((
        "USize.lor",
        first(vec![
            mk_binary_usize(u64_lor(), u32_lor()),
            left_right_neutral_usize(0, 0),
            left_right_annihilator_usize(u64::MAX, u32::MAX, u64::MAX, u32::MAX),
            idempotent(usize_lor()),
        ]),
    ));
    v.push((
        "Nat.xor",
        first(vec![
            mk_binary(n, n, n, o(nat_xor())),
            left_right_neutral(n, nat(0), nat_xor()),
            same_arg(n, nat(0), nat_xor()),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "xor"),
            first(vec![
                mk_binary(&u.ty, &u.ty, &u.ty, o((u.xor)())),
                left_right_neutral(&u.ty, (u.w)(0), (u.xor)()),
                same_arg(&u.ty, (u.w)(0), (u.xor)()),
            ]),
        ));
    }
    v.push((
        "USize.xor",
        first(vec![
            mk_binary_usize(u64_xor(), u32_xor()),
            left_right_neutral_usize(0, 0),
            same_arg_usize(0, 0),
        ]),
    ));
    for u in &us {
        v.push((
            qn(u.name, "complement"),
            mk_unary(&u.ty, &u.ty, o((u.complement)())),
        ));
    }
    for u in &us {
        v.push((qn(u.name, "neg"), mk_unary(&u.ty, &u.ty, o((u.neg)()))));
    }
    v.push(("USize.neg", mk_unary_usize(u64_neg(), u32_neg())));
    v.push((
        "Nat.pow",
        first(vec![
            o(p_fold_nat_pow()),
            right_neutral(n, nat(1), nat_pow()),
            right_annihilator(n, n, nat(0), nat(1), nat_pow()),
            left_annihilator(n, n, nat(1), nat(1), nat_pow()),
        ]),
    ));
    v.push(("Nat.nextPowerOfTwo", mk_unary(n, n, o(nat_next_pow2()))));
    v
}

/// `relationFolders`.
fn relation_folders(t: &Tys) -> Table {
    let n = &t.nat;
    vec![
        ("Nat.decEq", mk_dec(n, nat_dec_eq())),
        ("Nat.decLt", mk_dec(n, nat_dec_lt())),
        ("Nat.decLe", mk_dec(n, nat_dec_le())),
        ("Nat.beq", mk_binary(n, n, &t.bool, o(nat_beq()))),
        (
            "Nat.ble",
            first(vec![
                mk_binary(n, n, &t.bool, o(nat_ble())),
                left_annihilator(n, &t.bool, nat(0), sc(1), nat_ble()),
            ]),
        ),
        (
            "Nat.blt",
            first(vec![
                mk_binary(n, n, &t.bool, o(nat_blt())),
                right_annihilator(n, &t.bool, nat(0), sc(0), nat_blt()),
            ]),
        ),
        (
            "Nat.testBit",
            first(vec![
                mk_binary(n, n, &t.bool, o(nat_test_bit())),
                left_annihilator(n, &t.bool, nat(0), sc(0), nat_test_bit()),
            ]),
        ),
        ("UInt8.decEq", mk_dec(&t.u8, u8_dec_eq())),
        ("UInt8.decLt", mk_dec(&t.u8, u8_dec_lt())),
        ("UInt8.decLe", mk_dec(&t.u8, u8_dec_le())),
        ("UInt16.decEq", mk_dec(&t.u16, u16_dec_eq())),
        ("UInt16.decLt", mk_dec(&t.u16, u16_dec_lt())),
        ("UInt16.decLe", mk_dec(&t.u16, u16_dec_le())),
        ("UInt32.decEq", mk_dec(&t.u32, u32_dec_eq())),
        ("UInt32.decLt", mk_dec(&t.u32, u32_dec_lt())),
        ("UInt32.decLe", mk_dec(&t.u32, u32_dec_le())),
        ("UInt64.decEq", mk_dec(&t.u64, u64_dec_eq())),
        ("UInt64.decLt", mk_dec(&t.u64, u64_dec_lt())),
        ("UInt64.decLe", mk_dec(&t.u64, u64_dec_le())),
        ("USize.decEq", mk_usize_dec(u64_dec_eq(), u32_dec_eq())),
        ("USize.decLt", mk_usize_dec(u64_dec_lt(), u32_dec_lt())),
        ("USize.decLe", mk_usize_dec(u64_dec_le(), u32_dec_le())),
        ("Bool.decEq", mk_dec(&t.bool, bool_dec_eq())),
        ("String.decEq", mk_dec(&t.string, string_dec_eq())),
    ]
}

/// `conversionFolders` (held on `<= v4.35` in `ports-compat.txt`, spec 036 FR4).
#[allow(unused_variables)]
fn conversion_folders(t: &Tys) -> Table {
    {
        let n = &t.nat;
        vec![
            ("UInt8.ofNat", o(p_of_nat(of_nat_lit(8)))),
            ("UInt16.ofNat", o(p_of_nat(of_nat_lit(16)))),
            ("UInt32.ofNat", o(p_of_nat(of_nat_lit(32)))),
            ("UInt64.ofNat", o(p_of_nat(of_nat_lit(64)))),
            ("USize.ofNat", o(p_of_nat(of_nat_lit(0)))),
            ("Char.ofNat", o(p_char_of_nat())),
            ("UInt8.ofNatLT", o(p_of_nat_lt(of_nat_lit(8)))),
            ("UInt16.ofNatLT", o(p_of_nat_lt(of_nat_lit(16)))),
            ("UInt32.ofNatLT", o(p_of_nat_lt(of_nat_lit(32)))),
            ("UInt64.ofNatLT", o(p_of_nat_lt(of_nat_lit(64)))),
            ("UInt8.toNat", o(p_to_nat())),
            ("UInt16.toNat", o(p_to_nat())),
            ("UInt32.toNat", o(p_to_nat())),
            ("UInt64.toNat", o(p_to_nat())),
            ("USize.toNat", o(p_to_nat())),
            ("UInt8.ofNatClamp", mk_unary(n, &t.u8, o(u8_of_nat_clamp()))),
            (
                "UInt16.ofNatClamp",
                mk_unary(n, &t.u16, o(u16_of_nat_clamp())),
            ),
            (
                "UInt32.ofNatClamp",
                mk_unary(n, &t.u32, o(u32_of_nat_clamp())),
            ),
            (
                "UInt64.ofNatClamp",
                mk_unary(n, &t.u64, o(u64_of_nat_clamp())),
            ),
            (
                "USize.ofNatClamp",
                mk_unary_to_usize(n, o(u64_of_nat_clamp()), o(u32_of_nat_clamp())),
            ),
            ("UInt8.toUInt16", mk_unary(&t.u8, &t.u16, o(u8_to_u16()))),
            ("UInt8.toUInt32", mk_unary(&t.u8, &t.u32, o(u8_to_u32()))),
            ("UInt8.toUInt64", mk_unary(&t.u8, &t.u64, o(u8_to_u64()))),
            (
                "UInt8.toUSize",
                mk_unary_to_usize(&t.u8, o(u8_to_u64()), o(u8_to_u32())),
            ),
            ("UInt16.toUInt8", mk_unary(&t.u16, &t.u8, o(u16_to_u8()))),
            ("UInt16.toUInt32", mk_unary(&t.u16, &t.u32, o(u16_to_u32()))),
            ("UInt16.toUInt64", mk_unary(&t.u16, &t.u64, o(u16_to_u64()))),
            (
                "UInt16.toUSize",
                mk_unary_to_usize(&t.u16, o(u16_to_u64()), o(u16_to_u32())),
            ),
            ("UInt32.toUInt8", mk_unary(&t.u32, &t.u8, o(u32_to_u8()))),
            ("UInt32.toUInt16", mk_unary(&t.u32, &t.u16, o(u32_to_u16()))),
            ("UInt32.toUInt64", mk_unary(&t.u32, &t.u64, o(u32_to_u64()))),
            (
                "UInt32.toUSize",
                mk_unary_to_usize(&t.u32, o(u32_to_u64()), id_u32()),
            ),
            ("UInt64.toUInt8", mk_unary(&t.u64, &t.u8, o(u64_to_u8()))),
            ("UInt64.toUInt16", mk_unary(&t.u64, &t.u16, o(u64_to_u16()))),
            ("UInt64.toUInt32", mk_unary(&t.u64, &t.u32, o(u64_to_u32()))),
            (
                "UInt64.toUSize",
                mk_unary_to_usize(&t.u64, id_u64(), o(u64_to_u32())),
            ),
            (
                "USize.toUInt8",
                mk_unary_of_usize(&t.u8, o(u64_to_u8()), o(u32_to_u8())),
            ),
            (
                "USize.toUInt16",
                mk_unary_of_usize(&t.u16, o(u64_to_u16()), o(u32_to_u16())),
            ),
            (
                "USize.toUInt32",
                mk_unary_of_usize(&t.u32, o(u64_to_u32()), id_u32()),
            ),
            (
                "USize.toUInt64",
                mk_unary_of_usize(&t.u64, id_u64(), o(u32_to_u64())),
            ),
            ("Bool.toNat", mk_unary(&t.bool, n, o(bool_to_nat()))),
            ("Bool.toUInt8", mk_unary(&t.bool, &t.u8, o(bool_to_u8()))),
            ("Bool.toUInt16", mk_unary(&t.bool, &t.u16, o(bool_to_u16()))),
            ("Bool.toUInt32", mk_unary(&t.bool, &t.u32, o(bool_to_u32()))),
            ("Bool.toUInt64", mk_unary(&t.bool, &t.u64, o(bool_to_u64()))),
            (
                "Bool.toUSize",
                mk_unary_to_usize(&t.bool, o(bool_to_u64()), o(bool_to_u32())),
            ),
            ("getObjTagNat", o(p_get_obj_tag_nat())),
            ("Nat.ctorIdx", o(p_nat_ctor_idx())),
        ]
    }
}

/// `stringFolders`.
fn string_folders(t: &Tys) -> Table {
    let s = &t.string;
    vec![
        (
            "String.append",
            first(vec![
                mk_binary(s, s, s, o(string_append())),
                left_right_neutral(s, string(""), string_append()),
            ]),
        ),
        ("String.length", mk_unary(s, &t.nat, o(string_length()))),
        ("String.push", mk_binary(s, &t.char, s, o(string_push()))),
        ("String.hash", mk_unary(s, &t.u64, o(string_hash()))),
        (
            "String.utf8ByteSize",
            mk_unary(s, &t.nat, o(string_utf8_byte_size())),
        ),
    ]
}

/// `hashFolders`.
fn hash_folders(t: &Tys) -> Table {
    vec![("mixHash", mk_binary(&t.u64, &t.u64, &t.u64, o(mix_hash())))]
}

/// `taskFolders`.
fn task_folders() -> Table {
    vec![("Task.get", o(p_fold_task_get()))]
}

/// `charFolders`.
fn char_folders(t: &Tys) -> Table {
    vec![(
        "Char.utf8Size",
        mk_unary(&t.char, &t.nat, o(char_utf8_size())),
    )]
}

/// The tables, built once (spec 002 FR16); `builtinFolders` from the same folder objects.
static TABLES: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
    let t = tys();
    let lists = [
        arithmetic_folders(&t),
        relation_folders(&t),
        conversion_folders(&t),
        higher_order_literal_folders(),
        string_folders(&t),
        hash_folders(&t),
        char_folders(&t),
        task_folders(),
    ];
    let objs: Vec<Obj> = lists.iter().map(|l| to_list(l.clone())).collect();
    // `builtinFolders`: the lists concatenated, inserted in order into an empty `SMap`
    // (`List.foldl (init := {}) fun s (declName, folder) => s.insert declName folder`)
    let mut map = {
        use lean_containers::smap::SMapExt as _;
        lean_types::lean::data::s_map::SMap::<Name, Obj>::empty()
    };
    for l in lists.iter() {
        for (n, f) in l {
            use lean_containers::smap::SMapExt as _;
            map = map.insert(qname(n), f.clone());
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
        .expect("eight tables and the map")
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
/// `hashFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.hashFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn hash_folders_entry() -> Obj {
    table(5)
}
/// `charFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.charFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn char_folders_entry() -> Obj {
    table(6)
}
/// `taskFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.taskFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn task_folders_entry() -> Obj {
    table(7)
}
/// `builtinFolders`.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.Simp.ConstantFold.builtinFolders",
    module = "Lean.Compiler.LCNF.Simp.ConstantFold"
)]
pub fn builtin_folders_entry() -> Obj {
    table(8)
}

/// Port entries of the tables' scalar lambdas (the folders' operations `Nat.succ`, `id` and
/// `UIntN.ofNat`), which the tables reach as closures of their exported symbols.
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
    /// `conversionFolders._lam_0`: `id` on `UInt64`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_0", boxed)]
    pub fn id_u64(x: u64) -> u64 {
        x
    }
    /// `conversionFolders._lam_1`: `id` on `UInt32`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_1", boxed)]
    pub fn id_u32(x: u32) -> u32 {
        x
    }
    /// `conversionFolders._lam_2`: `.usize (UInt64.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_2", boxed)]
    pub fn of_nat_usize(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::usize(of_nat_bits(Nat::cast_ref(v), 64)).into_obj()
    }
    /// `conversionFolders._lam_3`: `.uint64 (UInt64.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_3", boxed)]
    pub fn of_nat_u64(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint64(of_nat_bits(Nat::cast_ref(v), 64)).into_obj()
    }
    /// `conversionFolders._lam_4`: `.uint32 (UInt32.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_4", boxed)]
    pub fn of_nat_u32(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint32(of_nat_bits(Nat::cast_ref(v), 32) as u32).into_obj()
    }
    /// `conversionFolders._lam_5`: `.uint16 (UInt16.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_5", boxed)]
    pub fn of_nat_u16(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint16(of_nat_bits(Nat::cast_ref(v), 16) as u16).into_obj()
    }
    /// `conversionFolders._lam_6`: `.uint8 (UInt8.ofNat v)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.ConstantFold.conversionFolders._lam_6", boxed)]
    pub fn of_nat_u8(v: &lean_obj::Obj) -> lean_obj::Obj {
        use lean_obj::Value as _;
        LitValue::uint8(of_nat_bits(Nat::cast_ref(v), 8) as u8).into_obj()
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
    /// `Folder.sameArg._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.sameArg._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn same_arg_auto_1() -> Syntax {
        by_simp()
    }
    /// `Folder.idempotent._auto_1`.
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.Simp.ConstantFold.Folder.idempotent._auto_1",
        module = "Lean.Compiler.LCNF.Simp.ConstantFold"
    )]
    pub fn idempotent_auto_1() -> Syntax {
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

/// v4.37's `foldNatShiftLeft` (Lean/Compiler/LCNF/Simp/ConstantFold.lean), the `Folder` of
/// `Nat.shiftLeft` on literals below `natShiftLeftThreshold` (65536).
fn fold_nat_shift_left_v4_37() -> Obj {
    unreachable!("foldNatShiftLeft is v4.37's")
}
