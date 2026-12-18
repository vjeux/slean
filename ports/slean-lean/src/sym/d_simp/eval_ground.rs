//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/EvalGround.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): `dsimp`'s evaluation of ground terms of the builtin
//! types (`Nat`, `Int`, `Rat`, `Fin n`, `BitVec n`, the fixed-width integers, `Bool`), one
//! operation on literal arguments at a time.
//!
//! The values and their operations follow the compiled code exactly: the fixed-width integers'
//! operations are lean.h's (`lean_uint8_div`, `lean_int8_shift_right`, ...), the others call
//! their ports (`Int.fdiv`, `Rat.add`, `Fin.add`,
//! `BitVec.sdiv`, ...); results are built as Lean's `ToExpr` instances build them. The
//! value layer is shared with `Simp/EvalGround.lean`'s port. Safe code over lean-types
//! handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::name;
use crate::sym::d_simp::d_simp_m::{Res, sym};
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::lit_values::{
    get_bitvec_value, get_bool_value, get_fin_value, get_int_value, get_nat_value, get_rat_value,
};
use crate::sym::sym_m::share;
use lean_obj::{Int, Nat};
use lean_types::init::data::rat::basic::Rat;
use lean_types::init::prelude::{BitVec, Fin, Name};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;
use slean_init::arith::init::data::bit_vec::basic as bv;
use slean_init::arith::init::data::bit_vec::basic_aux as bva;
use slean_init::arith::init::data::fin::basic as fin;
use slean_init::arith::init::data::rat::basic as rat;

name! {
    NAT = "Nat",
    INT = "Int",
    RAT = "Rat",
    FIN = "Fin",
    BITVEC = "BitVec",
    BOOL = "Bool",
    UINT8 = "UInt8",
    UINT16 = "UInt16",
    UINT32 = "UInt32",
    UINT64 = "UInt64",
    INT8 = "Int8",
    INT16 = "Int16",
    INT32 = "Int32",
    INT64 = "Int64",
    OF_NAT = "OfNat.ofNat",
    NEG_NEG = "Neg.neg",
    INT_INST_NEG_INT = "Int.instNegInt",
    INST_OF_NAT = "instOfNat",
    HDIV = "HDiv.hDiv",
    INST_HDIV = "instHDiv",
    RAT_INST_DIV = "Rat.instDiv",
    RAT_INST_NEG = "Rat.instNeg",
    RAT_INST_OF_NAT = "Rat.instOfNat",
    FIN_INST_OF_NAT = "Fin.instOfNat",
    NAT_INST_NE_ZERO_SUCC = "Nat.instNeZeroSucc",
    BITVEC_OF_NAT = "BitVec.ofNat",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    UINT8_INST_OF_NAT = "UInt8.instOfNat",
    UINT16_INST_OF_NAT = "UInt16.instOfNat",
    UINT32_INST_OF_NAT = "UInt32.instOfNat",
    UINT64_INST_OF_NAT = "UInt64.instOfNat",
    INT8_INST_OF_NAT = "Int8.instOfNat",
    INT16_INST_OF_NAT = "Int16.instOfNat",
    INT32_INST_OF_NAT = "Int32.instOfNat",
    INT64_INST_OF_NAT = "Int64.instOfNat",
    INT8_INST_NEG = "Int8.instNeg",
    INT16_INST_NEG = "Int16.instNeg",
    INT32_INST_NEG = "Int32.instNeg",
    INT64_INST_NEG = "Int64.instNeg",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    HAND = "HAnd.hAnd",
    HXOR = "HXor.hXor",
    HOR = "HOr.hOr",
    HSHIFT_LEFT = "HShiftLeft.hShiftLeft",
    HSHIFT_RIGHT = "HShiftRight.hShiftRight",
    INV_INV = "Inv.inv",
    COMPLEMENT = "Complement.complement",
    NAT_GCD = "Nat.gcd",
    NAT_SUCC = "Nat.succ",
    NAT_LOG2 = "Nat.log2",
    INT_GCD = "Int.gcd",
    INT_TDIV = "Int.tdiv",
    INT_FDIV = "Int.fdiv",
    INT_BDIV = "Int.bdiv",
    INT_TMOD = "Int.tmod",
    INT_FMOD = "Int.fmod",
    INT_BMOD = "Int.bmod",
    BEQ = "BEq.beq",
    BNE = "bne",
    BOOL_AND = "Bool.and",
    BOOL_OR = "Bool.or",
    BOOL_NOT = "Bool.not",
    HAPPEND = "HAppend.hAppend",
    GET_ELEM = "GetElem.getElem",
    BV_APPEND = "BitVec.append",
    BV_SHIFT_LEFT = "BitVec.shiftLeft",
    BV_USHIFT_RIGHT = "BitVec.ushiftRight",
    BV_SSHIFT_RIGHT = "BitVec.sshiftRight",
    BV_SSHIFT_RIGHT_PRIME = "BitVec.sshiftRight'",
    BV_ROTATE_LEFT = "BitVec.rotateLeft",
    BV_ROTATE_RIGHT = "BitVec.rotateRight",
    BV_UDIV = "BitVec.udiv",
    BV_UMOD = "BitVec.umod",
    BV_SDIV = "BitVec.sdiv",
    BV_SMOD = "BitVec.smod",
    BV_SREM = "BitVec.srem",
    BV_SMT_UDIV = "BitVec.smtUDiv",
    BV_SMT_SDIV = "BitVec.smtSDiv",
    BV_ABS = "BitVec.abs",
    BV_CLZ = "BitVec.clz",
    BV_CPOP = "BitVec.cpop",
    BV_ULT = "BitVec.ult",
    BV_ULE = "BitVec.ule",
    BV_SLT = "BitVec.slt",
    BV_SLE = "BitVec.sle",
    BV_GET_LSB_D = "BitVec.getLsbD",
    BV_GET_MSB_D = "BitVec.getMsbD",
    BV_SET_WIDTH = "BitVec.setWidth",
    BV_ZERO_EXTEND = "BitVec.zeroExtend",
    BV_SIGN_EXTEND = "BitVec.signExtend",
    BV_SET_WIDTH_PRIME = "BitVec.setWidth'",
    BV_CAST = "BitVec.cast",
    BV_SHIFT_LEFT_ZERO_EXTEND = "BitVec.shiftLeftZeroExtend",
    BV_EXTRACT_LSB_PRIME = "BitVec.extractLsb'",
    BV_REPLICATE = "BitVec.replicate",
    BV_ALL_ONES = "BitVec.allOnes",
    BV_TO_NAT = "BitVec.toNat",
    BV_OF_NAT_CLAMP = "BitVec.ofNatClamp",
    BV_TO_INT = "BitVec.toInt",
    BV_OF_INT = "BitVec.ofInt",
    BV_TO_FIN = "BitVec.toFin",
    BV_OF_FIN = "BitVec.ofFin",
    INT8_TO_BITVEC = "Int8.toBitVec",
    INT16_TO_BITVEC = "Int16.toBitVec",
    INT32_TO_BITVEC = "Int32.toBitVec",
    INT64_TO_BITVEC = "Int64.toBitVec",
    UINT8_TO_BITVEC = "UInt8.toBitVec",
    UINT16_TO_BITVEC = "UInt16.toBitVec",
    UINT32_TO_BITVEC = "UInt32.toBitVec",
    UINT64_TO_BITVEC = "UInt64.toBitVec",
}

// ----- Values of the builtin types (`get…Value?`, their operations, `ToExpr`)

/// A builtin type of a `match_expr α` (`Fin _` and `BitVec _` up to their argument).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Ty {
    Bool,
    Nat,
    Int,
    Rat,
    Fin,
    BitVec,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
}

/// The builtin type `α` is (`match_expr α`).
pub(crate) fn ty_of(alpha: &Expr) -> Option<Ty> {
    let (f, args) = spine(alpha);
    let ExprView::Const { decl_name, .. } = f.view() else {
        return None;
    };
    let n = decl_name;
    let k = args.len();
    let t = if n == NAT.get() && k == 0 {
        Ty::Nat
    } else if n == INT.get() && k == 0 {
        Ty::Int
    } else if n == RAT.get() && k == 0 {
        Ty::Rat
    } else if n == FIN.get() && k == 1 {
        Ty::Fin
    } else if n == BITVEC.get() && k == 1 {
        Ty::BitVec
    } else if n == BOOL.get() && k == 0 {
        Ty::Bool
    } else if n == UINT8.get() && k == 0 {
        Ty::U8
    } else if n == UINT16.get() && k == 0 {
        Ty::U16
    } else if n == UINT32.get() && k == 0 {
        Ty::U32
    } else if n == UINT64.get() && k == 0 {
        Ty::U64
    } else if n == INT8.get() && k == 0 {
        Ty::I8
    } else if n == INT16.get() && k == 0 {
        Ty::I16
    } else if n == INT32.get() && k == 0 {
        Ty::I32
    } else if n == INT64.get() && k == 0 {
        Ty::I64
    } else {
        return None;
    };
    Some(t)
}

/// A value of a builtin type.
#[derive(Clone)]
pub(crate) enum Val {
    Bool(bool),
    Nat(Nat),
    Int(Int),
    Rat(Rat),
    /// `Fin n`: `n` and the value.
    Fin(Nat, Nat),
    /// `BitVec n`: `n` and the value as a natural number.
    BitVec(Nat, Nat),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
}

/// The low `bits` bits of `n` (`UIntN.ofNat`).
fn nat_bits(n: &Nat, bits: u32) -> u64 {
    if let Some(v) = n.to_u64() {
        return if bits == 64 {
            v
        } else {
            v & ((1u64 << bits) - 1)
        };
    }
    let m = Nat::from_u64(1)
        .mul(&Nat::from_u64(1u64 << (bits - 1)))
        .mul(&Nat::small(2));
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
    let m = Int::of_nat(&Nat::from_u64(1u64 << (bits - 1)).mul(&Nat::small(2)));
    let r = i.emod(&m);
    nat_bits(&r.to_nat(), bits)
}

/// `get…Value? e` for the type `ty`.
pub(crate) fn get_val(ty: Ty, e: &Expr) -> Option<Val> {
    Some(match ty {
        Ty::Bool => Val::Bool(get_bool_value(e)?),
        Ty::Nat => Val::Nat(get_nat_value(e)?),
        Ty::Int => Val::Int(get_int_value(e)?),
        Ty::Rat => Val::Rat(get_rat_value(e)?),
        Ty::Fin => {
            let v = get_fin_value(e)?;
            Val::Fin(v.n().clone(), v.val().val().clone())
        }
        Ty::BitVec => {
            let v = get_bitvec_value(e)?;
            Val::BitVec(v.n().clone(), v.val().to_fin().val().clone())
        }
        Ty::U8 => Val::U8(nat_bits(&get_nat_value(e)?, 8) as u8),
        Ty::U16 => Val::U16(nat_bits(&get_nat_value(e)?, 16) as u16),
        Ty::U32 => Val::U32(nat_bits(&get_nat_value(e)?, 32) as u32),
        Ty::U64 => Val::U64(nat_bits(&get_nat_value(e)?, 64)),
        Ty::I8 => Val::I8(int_bits(&get_int_value(e)?, 8) as u8 as i8),
        Ty::I16 => Val::I16(int_bits(&get_int_value(e)?, 16) as u16 as i16),
        Ty::I32 => Val::I32(int_bits(&get_int_value(e)?, 32) as u32 as i32),
        Ty::I64 => Val::I64(int_bits(&get_int_value(e)?, 64) as i64),
    })
}

/// `mkConst n []`.
fn c0(n: &Name) -> Expr {
    Expr::r#const(n.clone(), lean_types::List::nil())
}

/// `.const n [0]`.
fn c_zero(n: &Name) -> Expr {
    Expr::r#const(
        n.clone(),
        lean_types::List::cons(
            lean_types::lean::level::Level::zero(),
            lean_types::List::nil(),
        ),
    )
}

/// `mkApp f a₁ … aₙ`.
fn app(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `OfNat.ofNat ty (lit n) (inst (lit n))`, the `mkNat` of the integer instances.
fn of_nat_lit(ty: Expr, inst: &Name, n: Nat) -> Expr {
    let r = crate::data::vocab::expr::mk_raw_nat_lit(n);
    app(
        c_zero(OF_NAT.get()),
        &[ty, r.clone(), Expr::app(c0(inst), r)],
    )
}

/// `ToExpr.toExpr` of a signed value (`Int`, `Int8`, …): `n` or `-n`.
fn signed_lit(ty_name: &Name, inst_of_nat: &Name, inst_neg: &Name, neg: bool, mag: Nat) -> Expr {
    let lit = of_nat_lit(c0(ty_name), inst_of_nat, mag);
    if neg {
        app(c_zero(NEG_NEG.get()), &[c0(ty_name), c0(inst_neg), lit])
    } else {
        lit
    }
}

/// The magnitude and sign of a fixed-width signed value.
fn i64_parts(v: i64) -> (bool, Nat) {
    (v < 0, Nat::from_u64(v.unsigned_abs()))
}

/// `ToExpr.toExpr v`.
pub(crate) fn to_expr(v: &Val) -> Expr {
    match v {
        Val::Bool(b) => c0(if *b {
            BOOL_TRUE.get()
        } else {
            BOOL_FALSE.get()
        }),
        Val::Nat(n) => crate::data::vocab::expr::mk_nat_lit(n.clone()),
        Val::Int(i) => {
            let neg = i < &Int::from_i64(0);
            signed_lit(
                INT.get(),
                INST_OF_NAT.get(),
                INT_INST_NEG_INT.get(),
                neg,
                i.nat_abs(),
            )
        }
        Val::Rat(q) => {
            let mk_int = |i: &Int| {
                let neg = i < &Int::from_i64(0);
                signed_lit(
                    RAT.get(),
                    RAT_INST_OF_NAT.get(),
                    RAT_INST_NEG.get(),
                    neg,
                    i.nat_abs(),
                )
            };
            if q.den() == &Nat::small(1) {
                mk_int(q.num())
            } else {
                let r = c0(RAT.get());
                let inst = app(
                    Expr::r#const(
                        INST_HDIV.get().clone(),
                        lean_types::List::cons(
                            lean_types::lean::level::Level::zero(),
                            lean_types::List::nil(),
                        ),
                    ),
                    &[r.clone(), c0(RAT_INST_DIV.get())],
                );
                let hdiv = Expr::r#const(
                    HDIV.get().clone(),
                    lean_types::List::cons(
                        lean_types::lean::level::Level::zero(),
                        lean_types::List::cons(
                            lean_types::lean::level::Level::zero(),
                            lean_types::List::cons(
                                lean_types::lean::level::Level::zero(),
                                lean_types::List::nil(),
                            ),
                        ),
                    ),
                );
                app(
                    hdiv,
                    &[
                        r.clone(),
                        r.clone(),
                        r,
                        inst,
                        mk_int(q.num()),
                        mk_int(&Int::of_nat(q.den())),
                    ],
                )
            }
        }
        Val::Fin(n, a) => {
            let r = crate::data::vocab::expr::mk_raw_nat_lit(a.clone());
            let ty = Expr::app(
                c0(FIN.get()),
                crate::data::vocab::expr::mk_nat_lit(n.clone()),
            );
            let ne_zero = Expr::app(
                c0(NAT_INST_NE_ZERO_SUCC.get()),
                crate::data::vocab::expr::mk_nat_lit(n.sub(&Nat::small(1))),
            );
            let inst = app(
                c0(FIN_INST_OF_NAT.get()),
                &[
                    crate::data::vocab::expr::mk_nat_lit(n.clone()),
                    ne_zero,
                    r.clone(),
                ],
            );
            app(c_zero(OF_NAT.get()), &[ty, r, inst])
        }
        Val::BitVec(n, a) => app(
            c0(BITVEC_OF_NAT.get()),
            &[
                crate::data::vocab::expr::mk_nat_lit(n.clone()),
                crate::data::vocab::expr::mk_nat_lit(a.clone()),
            ],
        ),
        Val::U8(a) => of_nat_lit(
            c0(UINT8.get()),
            UINT8_INST_OF_NAT.get(),
            Nat::from_u64(*a as u64),
        ),
        Val::U16(a) => of_nat_lit(
            c0(UINT16.get()),
            UINT16_INST_OF_NAT.get(),
            Nat::from_u64(*a as u64),
        ),
        Val::U32(a) => of_nat_lit(
            c0(UINT32.get()),
            UINT32_INST_OF_NAT.get(),
            Nat::from_u64(*a as u64),
        ),
        Val::U64(a) => of_nat_lit(
            c0(UINT64.get()),
            UINT64_INST_OF_NAT.get(),
            Nat::from_u64(*a),
        ),
        Val::I8(a) => {
            let (neg, m) = i64_parts(*a as i64);
            signed_lit(
                INT8.get(),
                INT8_INST_OF_NAT.get(),
                INT8_INST_NEG.get(),
                neg,
                m,
            )
        }
        Val::I16(a) => {
            let (neg, m) = i64_parts(*a as i64);
            signed_lit(
                INT16.get(),
                INT16_INST_OF_NAT.get(),
                INT16_INST_NEG.get(),
                neg,
                m,
            )
        }
        Val::I32(a) => {
            let (neg, m) = i64_parts(*a as i64);
            signed_lit(
                INT32.get(),
                INT32_INST_OF_NAT.get(),
                INT32_INST_NEG.get(),
                neg,
                m,
            )
        }
        Val::I64(a) => {
            let (neg, m) = i64_parts(*a);
            signed_lit(
                INT64.get(),
                INT64_INST_OF_NAT.get(),
                INT64_INST_NEG.get(),
                neg,
                m,
            )
        }
    }
}

/// `ToExpr.toTypeExpr` of the value's type.
pub(crate) fn type_expr(v: &Val) -> Expr {
    match v {
        Val::Bool(_) => c0(BOOL.get()),
        Val::Nat(_) => c0(NAT.get()),
        Val::Int(_) => c0(INT.get()),
        Val::Rat(_) => c0(RAT.get()),
        Val::Fin(n, _) => Expr::app(
            c0(FIN.get()),
            crate::data::vocab::expr::mk_nat_lit(n.clone()),
        ),
        Val::BitVec(n, _) => Expr::app(
            c0(BITVEC.get()),
            crate::data::vocab::expr::mk_nat_lit(n.clone()),
        ),
        Val::U8(_) => c0(UINT8.get()),
        Val::U16(_) => c0(UINT16.get()),
        Val::U32(_) => c0(UINT32.get()),
        Val::U64(_) => c0(UINT64.get()),
        Val::I8(_) => c0(INT8.get()),
        Val::I16(_) => c0(INT16.get()),
        Val::I32(_) => c0(INT32.get()),
        Val::I64(_) => c0(INT64.get()),
    }
}

/// A `BitVec` handle of the natural number `v`.
fn bvh(v: &Nat) -> BitVec {
    BitVec::mk(Fin::mk(v.clone()))
}

/// The natural number of a `BitVec` handle.
fn bvn(b: BitVec) -> Nat {
    b.to_fin().val().clone()
}

/// A `Fin` handle of `v`.
fn finh(v: &Nat) -> Fin {
    Fin::mk(v.clone())
}

/// The limbs of a natural number, least significant first.
fn limbs(n: &Nat) -> Vec<u64> {
    match n.to_u64() {
        Some(v) => vec![v],
        None => n.limbs().map(|l| l.to_vec()).unwrap_or_default(),
    }
}

/// `Nat.land`, `Nat.lor` or `Nat.xor` (lean.h's `lean_nat_land`, …).
fn nat_bitwise(a: &Nat, b: &Nat, f: fn(u64, u64) -> u64, and: bool) -> Nat {
    let (la, lb) = (limbs(a), limbs(b));
    let len = if and {
        la.len().min(lb.len())
    } else {
        la.len().max(lb.len())
    };
    let v: Vec<u64> = (0..len)
        .map(|i| {
            f(
                la.get(i).copied().unwrap_or(0),
                lb.get(i).copied().unwrap_or(0),
            )
        })
        .collect();
    Nat::from_limbs(&v)
}

/// `Nat.shiftRight a s` (`lean_nat_shiftr`).
fn nat_shiftr(a: &Nat, s: &Nat) -> Nat {
    let Some(s) = s.to_u64() else {
        return Nat::small(0);
    };
    let la = limbs(a);
    let (q, r) = ((s / 64) as usize, (s % 64) as u32);
    if q >= la.len() {
        return Nat::small(0);
    }
    let src = &la[q..];
    let mut v = Vec::with_capacity(src.len());
    for i in 0..src.len() {
        let lo = src[i] >> r;
        let hi = if r == 0 {
            0
        } else {
            src.get(i + 1).copied().unwrap_or(0) << (64 - r)
        };
        v.push(lo | hi);
    }
    Nat::from_limbs(&v)
}

/// `BitVec.clz x`: v4.37's compiled form is `BitVec.clzFast` (`clz` is noncomputable there, `@[csimp]
/// clz_eq_clzFast`): `w` on zero, else `w` minus the bit length of `x.toNat`.
pub(crate) fn bv_clz(
    w: &Nat,
    x: &lean_types::init::prelude::BitVec,
) -> lean_types::init::prelude::BitVec {
    {
        let v: Nat = lean_obj::Value::from_obj(lean_obj::Value::as_obj(x).clone());
        let bits = match v.limbs() {
            Some(l) => {
                let top = *l.last().expect("a big number has limbs");
                64 * (l.len() as u64 - 1) + u64::from(64 - top.leading_zeros())
            }
            None => u64::from(64 - v.to_u64().expect("a small number").leading_zeros()),
        };
        let r = if bits == 0 {
            w.clone()
        } else {
            w.sub(&Nat::from_u64(bits))
        };
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(r))
    }
}

/// `Nat.shiftLeft a s` (`@[extern "lean_nat_shiftl"]`: the runtime's).
fn nat_shiftl(a: &Nat, s: &Nat) -> Nat {
    a.shiftl(s)
}

/// `m ^ k` on integers (`Int.pow`).
fn int_pow(m: &Int, k: &Nat) -> Int {
    let a = Int::of_nat(&slean_rt::nat::pow(&m.nat_abs(), k));
    let odd = k.modulo(&Nat::small(2)) == Nat::small(1);
    if m < &Int::from_i64(0) && odd {
        a.neg()
    } else {
        a
    }
}

/// A binary operation of the evaluators.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRight,
}

/// The fixed-width operations, as lean.h's (`lean_uint8_add`, `lean_int8_div`, …).
macro_rules! uint_op {
    ($op:expr, $a:expr, $b:expr, $t:ty, $bits:expr) => {{
        let (a, b): ($t, $t) = ($a, $b);
        match $op {
            BinOp::Add => a.wrapping_add(b),
            BinOp::Sub => a.wrapping_sub(b),
            BinOp::Mul => a.wrapping_mul(b),
            BinOp::Div => {
                if b == 0 {
                    0
                } else {
                    a / b
                }
            }
            BinOp::Mod => {
                if b == 0 {
                    a
                } else {
                    a % b
                }
            }
            BinOp::And => a & b,
            BinOp::Or => a | b,
            BinOp::Xor => a ^ b,
            BinOp::ShiftLeft => a.wrapping_shl((b % $bits) as u32),
            BinOp::ShiftRight => a.wrapping_shr((b % $bits) as u32),
        }
    }};
}

macro_rules! sint_op {
    ($op:expr, $a:expr, $b:expr, $t:ty, $bits:expr) => {{
        let (a, b): ($t, $t) = ($a, $b);
        match $op {
            BinOp::Add => a.wrapping_add(b),
            BinOp::Sub => a.wrapping_sub(b),
            BinOp::Mul => a.wrapping_mul(b),
            BinOp::Div => {
                if b == 0 {
                    0
                } else {
                    a.wrapping_div(b)
                }
            }
            BinOp::Mod => {
                if b == 0 {
                    a
                } else {
                    a.wrapping_rem(b)
                }
            }
            BinOp::And => a & b,
            BinOp::Or => a | b,
            BinOp::Xor => a ^ b,
            // `smod N` of the shift.
            BinOp::ShiftLeft => a.wrapping_shl((((b % $bits) + $bits) % $bits) as u32),
            BinOp::ShiftRight => a.wrapping_shr((((b % $bits) + $bits) % $bits) as u32),
        }
    }};
}

/// `op a b` on two values of the same builtin type (`None`: no such operation, or `Fin` or
/// `BitVec` values of different sizes).
pub(crate) fn bin_op(op: BinOp, a: &Val, b: &Val) -> Option<Val> {
    use BinOp::*;
    Some(match (a, b) {
        (Val::Nat(a), Val::Nat(b)) => Val::Nat(match op {
            Add => a.add(b),
            Sub => a.sub(b),
            Mul => a.mul(b),
            Div => a.div(b),
            Mod => a.modulo(b),
            And => nat_bitwise(a, b, |x, y| x & y, true),
            Or => nat_bitwise(a, b, |x, y| x | y, false),
            Xor => nat_bitwise(a, b, |x, y| x ^ y, false),
            ShiftLeft => nat_shiftl(a, b),
            ShiftRight => nat_shiftr(a, b),
        }),
        (Val::Int(a), Val::Int(b)) => Val::Int(match op {
            Add => a.add(b),
            Sub => a.sub(b),
            Mul => a.mul(b),
            Div => a.ediv(b),
            Mod => a.emod(b),
            _ => return None,
        }),
        (Val::Rat(a), Val::Rat(b)) => Val::Rat(match op {
            Add => rat::add(a.clone(), b.clone()),
            Sub => rat::sub(a.clone(), b.clone()),
            Mul => rat::mul(a, b.clone()),
            Div => rat::div(a, b.clone()),
            _ => return None,
        }),
        (Val::Fin(n, a), Val::Fin(m, b)) => {
            if n != m {
                return None;
            }
            let (fa, fb) = (finh(a), finh(b));
            let r = match op {
                Add => fin::add(n, &fa, &fb),
                Sub => fin::sub(n, &fa, &fb),
                Mul => fin::mul(n, &fa, &fb),
                Div => fin::div(n, &fa, &fb),
                Mod => fin::r_mod(n, &fa, &fb),
                And => fin::land(n, &fa, &fb),
                Or => fin::lor(n, &fa, &fb),
                Xor => fin::xor(n, &fa, &fb),
                ShiftLeft => fin::shift_left(n, &fa, &fb),
                ShiftRight => fin::shift_right(n, &fa, &fb),
            };
            Val::Fin(n.clone(), r.val().clone())
        }
        (Val::BitVec(n, a), Val::BitVec(m, b)) => {
            if n != m {
                return None;
            }
            let (ba, bb) = (bvh(a), bvh(b));
            let r = match op {
                Add => bva::add(n, &ba, &bb),
                Sub => bva::sub(n, &ba, &bb),
                Mul => bv::mul(n, &ba, &bb),
                Div => bv::udiv(n, &ba, &bb),
                Mod => bv::umod(n, &ba, &bb),
                And => bv::and(n, &ba, &bb),
                Or => bv::or(n, &ba, &bb),
                Xor => bv::xor(n, &ba, &bb),
                ShiftLeft => bv::shift_left(n, &ba, b),
                ShiftRight => bv::ushift_right(n, &ba, b),
            };
            Val::BitVec(n.clone(), bvn(r))
        }
        (Val::U8(a), Val::U8(b)) => Val::U8(uint_op!(op, *a, *b, u8, 8)),
        (Val::U16(a), Val::U16(b)) => Val::U16(uint_op!(op, *a, *b, u16, 16)),
        (Val::U32(a), Val::U32(b)) => Val::U32(uint_op!(op, *a, *b, u32, 32)),
        (Val::U64(a), Val::U64(b)) => Val::U64(uint_op!(op, *a, *b, u64, 64)),
        (Val::I8(a), Val::I8(b)) => Val::I8(sint_op!(op, *a, *b, i8, 8)),
        (Val::I16(a), Val::I16(b)) => Val::I16(sint_op!(op, *a, *b, i16, 16)),
        (Val::I32(a), Val::I32(b)) => Val::I32(sint_op!(op, *a, *b, i32, 32)),
        (Val::I64(a), Val::I64(b)) => Val::I64(sint_op!(op, *a, *b, i64, 64)),
        (Val::Bool(a), Val::Bool(b)) => Val::Bool(match op {
            And => *a && *b,
            Or => *a || *b,
            Xor => *a ^ *b,
            _ => return None,
        }),
        _ => return None,
    })
}

/// `-a`.
pub(crate) fn neg(a: &Val) -> Option<Val> {
    Some(match a {
        Val::Int(i) => Val::Int(i.neg()),
        Val::Rat(q) => Val::Rat(rat::neg(q.clone())),
        Val::Fin(n, v) => Val::Fin(n.clone(), n.sub(v).modulo(n)),
        Val::BitVec(n, v) => Val::BitVec(n.clone(), bvn(bv::neg(n, &bvh(v)))),
        Val::U8(v) => Val::U8(v.wrapping_neg()),
        Val::U16(v) => Val::U16(v.wrapping_neg()),
        Val::U32(v) => Val::U32(v.wrapping_neg()),
        Val::U64(v) => Val::U64(v.wrapping_neg()),
        Val::I8(v) => Val::I8(v.wrapping_neg()),
        Val::I16(v) => Val::I16(v.wrapping_neg()),
        Val::I32(v) => Val::I32(v.wrapping_neg()),
        Val::I64(v) => Val::I64(v.wrapping_neg()),
        _ => return None,
    })
}

/// `~~~a`.
pub(crate) fn complement(a: &Val) -> Option<Val> {
    Some(match a {
        Val::Int(i) => Val::Int(slean_init::arith::init::data::int::bitwise::basic::not(i)),
        Val::BitVec(n, v) => Val::BitVec(n.clone(), bvn(bv::not(n, &bvh(v)))),
        Val::U8(v) => Val::U8(!v),
        Val::U16(v) => Val::U16(!v),
        Val::U32(v) => Val::U32(!v),
        Val::U64(v) => Val::U64(!v),
        Val::I8(v) => Val::I8(!v),
        Val::I16(v) => Val::I16(!v),
        Val::I32(v) => Val::I32(!v),
        Val::I64(v) => Val::I64(!v),
        _ => return None,
    })
}

/// `a ^ k` for a natural exponent.
pub(crate) fn pow_nat(a: &Val, k: &Nat) -> Option<Val> {
    use slean_init::arith::init::data::s_int::basic as si;
    use slean_init::arith::init::data::u_int::basic as ui;
    Some(match a {
        Val::Nat(n) => Val::Nat(slean_rt::nat::pow(n, k)),
        Val::Int(i) => Val::Int(int_pow(i, k)),
        Val::Rat(q) => Val::Rat(rat::pow(q.clone(), k)),
        Val::U8(v) => Val::U8(ui::u_int8_pow(*v, k)),
        Val::U16(v) => Val::U16(ui::u_int16_pow(*v, k)),
        Val::U32(v) => Val::U32(ui::u_int32_pow(*v, k)),
        Val::U64(v) => Val::U64(ui::u_int64_pow(*v, k)),
        Val::I8(v) => Val::I8(si::int8_pow(*v as u8, k) as i8),
        Val::I16(v) => Val::I16(si::int16_pow(*v as u16, k) as i16),
        Val::I32(v) => Val::I32(si::int32_pow(*v as u32, k) as i32),
        Val::I64(v) => Val::I64(si::int64_pow(*v as u64, k) as i64),
        _ => return None,
    })
}

/// `a == b` on two values of the same builtin type.
pub(crate) fn beq(a: &Val, b: &Val) -> Option<bool> {
    Some(match (a, b) {
        (Val::Bool(a), Val::Bool(b)) => a == b,
        (Val::Nat(a), Val::Nat(b)) => a == b,
        (Val::Int(a), Val::Int(b)) => a == b,
        (Val::Rat(a), Val::Rat(b)) => a.num() == b.num() && a.den() == b.den(),
        (Val::Fin(n, a), Val::Fin(m, b)) => {
            if n != m {
                return None;
            }
            a == b
        }
        (Val::BitVec(n, a), Val::BitVec(m, b)) => {
            if n != m {
                return None;
            }
            a == b
        }
        (Val::U8(a), Val::U8(b)) => a == b,
        (Val::U16(a), Val::U16(b)) => a == b,
        (Val::U32(a), Val::U32(b)) => a == b,
        (Val::U64(a), Val::U64(b)) => a == b,
        (Val::I8(a), Val::I8(b)) => a == b,
        (Val::I16(a), Val::I16(b)) => a == b,
        (Val::I32(a), Val::I32(b)) => a == b,
        (Val::I64(a), Val::I64(b)) => a == b,
        _ => return None,
    })
}

/// The natural number of a fixed-width unsigned value, or the two's complement bits of a
/// signed one (`toBitVec`).
fn fixed_bits(v: &Val) -> Option<(u32, u64)> {
    Some(match v {
        Val::U8(a) => (8, *a as u64),
        Val::U16(a) => (16, *a as u64),
        Val::U32(a) => (32, *a as u64),
        Val::U64(a) => (64, *a),
        Val::I8(a) => (8, *a as u8 as u64),
        Val::I16(a) => (16, *a as u16 as u64),
        Val::I32(a) => (32, *a as u32 as u64),
        Val::I64(a) => (64, *a as u64),
        _ => return None,
    })
}

// ----- `DSimp/EvalGround.lean`

/// `.step e (done := true)`, `e` shared.
fn step(d: &mut DSimpM<'_>, v: &Val) -> Res<DResult> {
    let e = share(sym(d), to_expr(v))?;
    Ok(DResult::step(e, true))
}

/// `.rfl`.
fn rfl() -> DResult {
    DResult::rfl(false)
}

/// `skipIfUnchanged e result`: `.rfl` when the result is `e` itself.
pub fn skip_if_unchanged(e: &Expr, result: DResult) -> DResult {
    match result.view() {
        ResultView::Step { e_prime, done } if is_same_expr(e, e_prime) => DResult::rfl(done),
        _ => result,
    }
}

/// `evalBin` for the types of `tys`: `op a b` on two literals of `α`. Its instances, one per
/// literal type: `evalBinNat`, `evalBinRat`, `evalBinUInt8`, `evalBinUInt16`, `evalBinUInt32`,
/// `evalBinUInt64`, `evalBinInt8`, `evalBinInt16`, `evalBinInt32`, `evalBinInt64` and
/// `evalBinFin'` (same sizes only); `evalBinBool` is [`eval_bin_bool`], `evalBinInt` of a named
/// operation [`eval_bin_int`].
fn eval_bin(
    d: &mut DSimpM<'_>,
    tys: &[Ty],
    alpha: &Expr,
    op: BinOp,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    let Some(va) = get_val(ty, a) else {
        return Ok(rfl());
    };
    let Some(vb) = get_val(ty, b) else {
        return Ok(rfl());
    };
    match bin_op(op, &va, &vb) {
        Some(r) => step(d, &r),
        None => Ok(rfl()),
    }
}

use Ty::*;

/// The types of `declare_eval_bin` (`+`, `-`, `*`).
const ARITH_TYS: &[Ty] = &[
    Nat, Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64,
];
/// The types of `evalMod`.
const MOD_TYS: &[Ty] = &[Nat, Int, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
/// The types of `declare_eval_bin_bitwise` (`&&&`, `|||`, `^^^`).
const BITWISE_TYS: &[Ty] = &[Nat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64];
/// The types of `declare_eval_bin_bool_pred` (`==`, `!=`).
const PRED_TYS: &[Ty] = &[
    Bool, Nat, Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64,
];

/// `evalAdd α a b`.
pub fn eval_add(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, ARITH_TYS, alpha, BinOp::Add, a, b)
}

/// `evalSub α a b`.
pub fn eval_sub(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, ARITH_TYS, alpha, BinOp::Sub, a, b)
}

/// `evalMul α a b`.
pub fn eval_mul(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, ARITH_TYS, alpha, BinOp::Mul, a, b)
}

/// `evalDiv e α a b` (a `Rat` quotient that is `e` itself is `.rfl`).
pub fn eval_div(d: &mut DSimpM<'_>, e: &Expr, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    if ty_of(alpha) == Some(Rat) {
        let r = eval_bin(d, &[Rat], alpha, BinOp::Div, a, b)?;
        return Ok(skip_if_unchanged(e, r));
    }
    eval_bin(d, ARITH_TYS, alpha, BinOp::Div, a, b)
}

/// `evalMod α a b`.
pub fn eval_mod(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, MOD_TYS, alpha, BinOp::Mod, a, b)
}

/// `evalUnary`: `op a` on a literal of `α`. Its instances, one per literal type: `evalUnaryNat`,
/// `evalUnaryInt`, `evalUnaryRat`, `evalUnaryUInt8`, `evalUnaryUInt16`, `evalUnaryUInt32`,
/// `evalUnaryUInt64`, `evalUnaryInt8`, `evalUnaryInt16`, `evalUnaryInt32`, `evalUnaryInt64` and
/// `evalUnaryFin'`; `evalUnaryBool` is [`eval_unary_bool`].
fn eval_unary(
    d: &mut DSimpM<'_>,
    tys: &[Ty],
    alpha: &Expr,
    a: &Expr,
    op: fn(&Val) -> Option<Val>,
) -> Res<DResult> {
    let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
        return Ok(rfl());
    };
    let Some(va) = get_val(ty, a) else {
        return Ok(rfl());
    };
    match op(&va) {
        Some(r) => step(d, &r),
        None => Ok(rfl()),
    }
}

/// `evalBinBool op a b`: `op` on two `Bool` literals.
fn eval_bin_bool(d: &mut DSimpM<'_>, op: BinOp, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, &[Bool], &c0(BOOL.get()), op, a, b)
}

/// `evalUnaryBool op a`: `op` on a `Bool` literal.
fn eval_unary_bool(d: &mut DSimpM<'_>, op: fn(bool) -> bool, a: &Expr) -> Res<DResult> {
    let Some(b) = get_bool_value(a) else {
        return Ok(rfl());
    };
    step(d, &Val::Bool(op(b)))
}

/// `evalNeg α a`.
pub fn eval_neg(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr) -> Res<DResult> {
    eval_unary(
        d,
        &[Int, Rat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64],
        alpha,
        a,
        neg,
    )
}

/// `evalComplement α a`.
pub fn eval_complement(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr) -> Res<DResult> {
    eval_unary(
        d,
        &[Int, BitVec, U8, U16, U32, U64, I8, I16, I32, I64],
        alpha,
        a,
        complement,
    )
}

/// `evalInv α a`.
pub fn eval_inv(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr) -> Res<DResult> {
    eval_unary(d, &[Rat], alpha, a, |v| match v {
        Val::Rat(q) => Some(Val::Rat(rat::inv(q.clone()))),
        _ => None,
    })
}

/// `evalAnd α a b`.
pub fn eval_and(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, BITWISE_TYS, alpha, BinOp::And, a, b)
}

/// `evalOr α a b`.
pub fn eval_or(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, BITWISE_TYS, alpha, BinOp::Or, a, b)
}

/// `evalXOr α a b`.
pub fn eval_xor(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_bin(d, BITWISE_TYS, alpha, BinOp::Xor, a, b)
}

/// `evalLog2 a maxExponent`.
pub fn eval_log2(d: &mut DSimpM<'_>, a: &Expr, max_exponent: &Nat) -> Res<DResult> {
    let Some(n) = get_nat_value(a) else {
        return Ok(rfl());
    };
    if n > slean_rt::nat::pow(&Nat::small(2), max_exponent) {
        return Ok(rfl());
    }
    step(
        d,
        &Val::Nat(slean_init::arith::init::data::nat::log2::log2(&n)),
    )
}

/// `evalPow maxExponent α β a b`: `evalPowNat` for a `Nat` exponent (any literal base),
/// `evalPowInt` for an `Int` one (a `Rat` base), both only up to `maxExponent`.
pub fn eval_pow(
    d: &mut DSimpM<'_>,
    max_exponent: &Nat,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    match ty_of(beta) {
        Some(Nat) => {
            let tys = [Nat, Int, Rat, U8, U16, U32, U64, I8, I16, I32, I64];
            let Some(ty) = ty_of(alpha).filter(|t| tys.contains(t)) else {
                return Ok(rfl());
            };
            let Some(va) = get_val(ty, a) else {
                return Ok(rfl());
            };
            let Some(k) = get_nat_value(b) else {
                return Ok(rfl());
            };
            if &k > max_exponent {
                return Ok(rfl());
            }
            match pow_nat(&va, &k) {
                Some(r) => step(d, &r),
                None => Ok(rfl()),
            }
        }
        Some(Int) => {
            if ty_of(alpha) != Some(Rat) {
                return Ok(rfl());
            }
            let Some(q) = get_rat_value(a) else {
                return Ok(rfl());
            };
            let Some(k) = get_int_value(b) else {
                return Ok(rfl());
            };
            if &k.nat_abs() > max_exponent {
                return Ok(rfl());
            }
            step(d, &Val::Rat(rat::zpow(q, &k)))
        }
        _ => Ok(rfl()),
    }
}

/// `evalShift left α β a b`, its operation `shift left` (`<<<` or `>>>`).
pub fn eval_shift(
    d: &mut DSimpM<'_>,
    left: bool,
    max_shift: &Nat,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    // v4.37 leaves an unsafe left shift of literals unevaluated (spec 036 FR4).
    if left && !safe_shift_left_lits(max_shift, alpha, beta, a, b) {
        return Ok(rfl());
    }
    let op = if left {
        BinOp::ShiftLeft
    } else {
        BinOp::ShiftRight
    };
    if is_same_expr(alpha, beta) {
        return eval_bin(
            d,
            &[Nat, Fin, BitVec, U8, U16, U32, U64, I8, I16, I32, I64],
            alpha,
            op,
            a,
            b,
        );
    }
    match ty_of(beta) {
        Some(Nat) => match ty_of(alpha) {
            Some(Int) => {
                let Some(va) = get_int_value(a) else {
                    return Ok(rfl());
                };
                let Some(vb) = get_nat_value(b) else {
                    return Ok(rfl());
                };
                let r = if left {
                    slean_init::arith::init::data::int::bitwise::basic::shift_left(&va, &vb)
                } else {
                    slean_init::arith::init::data::int::bitwise::basic::shift_right(&va, &vb)
                };
                step(d, &Val::Int(r))
            }
            Some(BitVec) => {
                let Some(va) = get_bitvec_value(a) else {
                    return Ok(rfl());
                };
                let Some(vb) = get_nat_value(b) else {
                    return Ok(rfl());
                };
                let n = va.n().clone();
                let r = if left {
                    bv::shift_left(&n, va.val(), &vb)
                } else {
                    bv::ushift_right(&n, va.val(), &vb)
                };
                step(d, &Val::BitVec(n, bvn(r)))
            }
            _ => Ok(rfl()),
        },
        Some(BitVec) => {
            if ty_of(alpha) != Some(BitVec) {
                return Ok(rfl());
            }
            let Some(va) = get_bitvec_value(a) else {
                return Ok(rfl());
            };
            let Some(vb) = get_bitvec_value(b) else {
                return Ok(rfl());
            };
            let n = va.n().clone();
            let s = vb.val().to_fin().val().clone();
            let r = if left {
                bv::shift_left(&n, va.val(), &s)
            } else {
                bv::ushift_right(&n, va.val(), &s)
            };
            step(d, &Val::BitVec(n, bvn(r)))
        }
        _ => Ok(rfl()),
    }
}

/// `evalIntGcd a b`.
pub fn eval_int_gcd(d: &mut DSimpM<'_>, a: &Expr, b: &Expr) -> Res<DResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_int_value(b)) else {
        return Ok(rfl());
    };
    step(d, &Val::Nat(a.gcd(&b)))
}

/// `evalIntBMod a b`.
pub fn eval_int_bmod(d: &mut DSimpM<'_>, a: &Expr, b: &Expr) -> Res<DResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_nat_value(b)) else {
        return Ok(rfl());
    };
    step(
        d,
        &Val::Int(slean_init::arith::init::data::int::div_mod::basic::bmod(
            &a, b,
        )),
    )
}

/// `evalIntBDiv a b`.
pub fn eval_int_bdiv(d: &mut DSimpM<'_>, a: &Expr, b: &Expr) -> Res<DResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_nat_value(b)) else {
        return Ok(rfl());
    };
    step(
        d,
        &Val::Int(slean_init::arith::init::data::int::div_mod::basic::bdiv(
            &a, b,
        )),
    )
}

/// `evalBinInt op a b` for a named `Int` operation.
fn eval_bin_int(d: &mut DSimpM<'_>, a: &Expr, b: &Expr, op: fn(Int, Int) -> Int) -> Res<DResult> {
    let (Some(a), Some(b)) = (get_int_value(a), get_int_value(b)) else {
        return Ok(rfl());
    };
    step(d, &Val::Int(op(a, b)))
}

/// `evalBEq α a b` / `evalBNe α a b`, through `evalBinBoolPred` and its instances:
/// `evalBinBoolPredBool`, `evalBinBoolPredNat`, `evalBinBoolPredInt`, `evalBinBoolPredRat`,
/// `evalBinBoolPredUInt8`, `evalBinBoolPredUInt16`, `evalBinBoolPredUInt32`,
/// `evalBinBoolPredUInt64`, `evalBinBoolPredInt8`, `evalBinBoolPredInt16`,
/// `evalBinBoolPredInt32`, `evalBinBoolPredInt64` and `evalBinBoolPredFin` (same sizes only).
fn eval_beq_core(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr, ne: bool) -> Res<DResult> {
    let Some(ty) = ty_of(alpha).filter(|t| PRED_TYS.contains(t)) else {
        return Ok(rfl());
    };
    let Some(va) = get_val(ty, a) else {
        return Ok(rfl());
    };
    let Some(vb) = get_val(ty, b) else {
        return Ok(rfl());
    };
    match beq(&va, &vb) {
        Some(r) => step(d, &Val::Bool(r != ne)),
        None => Ok(rfl()),
    }
}

/// `evalBEq α a b`.
pub fn eval_beq(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_beq_core(d, alpha, a, b, false)
}

/// `evalBNe α a b`.
pub fn eval_bne(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
    eval_beq_core(d, alpha, a, b, true)
}

/// `isSafeBitVecWidth w` (Lean/Util/SafeExponentiation.lean, v4.37): `w < UInt32.size`. v4.36 has no
/// such guard (spec 036 FR4).
pub(crate) fn safe_width(w: &Nat) -> bool {
    w < &Nat::small(1usize << 32)
}

/// `isSafeShiftLeft a n maxShift` (v4.37): `a == 0 || (n ≤ maxShift && n < UInt32.size)`; v4.36 has
/// no such guard (spec 036 FR4).
pub(crate) fn safe_shift_left(a: &Nat, n: &Nat, max_shift: &Nat) -> bool {
    a.is_zero() || (n <= max_shift && n < &Nat::small(1usize << 32))
}

/// `isSafeShiftLeftLits maxShiftLeft α β a b` (v4.37): `false` when `a <<< b` on literals is not safe
/// to evaluate; only shift amounts not bounded by a machine word are checked.
pub(crate) fn safe_shift_left_lits(
    max_shift: &Nat,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> bool {
    let amount: Option<Nat> = match ty_of(beta) {
        Some(Nat) => get_nat_value(b),
        Some(Fin) => get_fin_value(b).map(|v| v.val().val().clone()),
        Some(BitVec) => get_bitvec_value(b).map(|v| v.val().to_fin().val().clone()),
        _ => None,
    };
    let Some(amount) = amount else {
        return true;
    };
    let value: Option<Nat> = match ty_of(alpha) {
        Some(Nat) => get_nat_value(a),
        Some(Int) => get_int_value(a).map(|v| v.nat_abs()),
        Some(Fin) => get_fin_value(a).map(|v| v.val().val().clone()),
        Some(BitVec) => get_bitvec_value(a).map(|v| v.val().to_fin().val().clone()),
        _ => None,
    };
    let Some(value) = value else {
        return true;
    };
    safe_shift_left(&value, &amount, max_shift)
}
/// A `BitVec` literal's width and value.
fn bitvec_lit(e: &Expr) -> Option<(Nat, BitVec)> {
    let v = get_bitvec_value(e)?;
    Some((v.n().clone(), v.val().clone()))
}

/// `evalBinBitVec' op a b`: a binary `BitVec` operation on literals of the same width.
fn eval_bin_bitvec(
    d: &mut DSimpM<'_>,
    a: &Expr,
    b: &Expr,
    op: fn(&Nat, &BitVec, &BitVec) -> BitVec,
) -> Res<DResult> {
    let (Some((n, va)), Some((m, vb))) = (bitvec_lit(a), bitvec_lit(b)) else {
        return Ok(rfl());
    };
    if n != m {
        return Ok(rfl());
    }
    let r = op(&n, &va, &vb);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBinBoolPredBitVec op a b`.
fn eval_pred_bitvec(
    d: &mut DSimpM<'_>,
    a: &Expr,
    b: &Expr,
    op: fn(&Nat, &BitVec, &BitVec) -> bool,
) -> Res<DResult> {
    let (Some((n, va)), Some((m, vb))) = (bitvec_lit(a), bitvec_lit(b)) else {
        return Ok(rfl());
    };
    if n != m {
        return Ok(rfl());
    }
    step(d, &Val::Bool(op(&n, &va, &vb)))
}

/// `evalBitVecNatBitVec op a i`.
fn eval_bitvec_nat_bitvec(
    d: &mut DSimpM<'_>,
    a: &Expr,
    i: &Expr,
    op: fn(&Nat, &BitVec, &Nat) -> BitVec,
) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    let r = op(&n, &va, &i);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecNatBool op a i`.
fn eval_bitvec_nat_bool(
    d: &mut DSimpM<'_>,
    a: &Expr,
    i: &Expr,
    op: fn(&Nat, &BitVec, &Nat) -> bool,
) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    step(d, &Val::Bool(op(&n, &va, &i)))
}

/// `evalUnaryBitVec' op a`.
fn eval_unary_bitvec(
    d: &mut DSimpM<'_>,
    a: &Expr,
    op: fn(&Nat, &BitVec) -> BitVec,
) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    let r = op(&n, &va);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecExtend op v a`: a width change to `v`.
fn eval_bitvec_extend(
    d: &mut DSimpM<'_>,
    v: &Expr,
    a: &Expr,
    op: fn(&Nat, &Nat, &BitVec) -> BitVec,
) -> Res<DResult> {
    let Some(v) = get_nat_value(v) else {
        return Ok(rfl());
    };
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    if !safe_width(&v) {
        return Ok(rfl());
    }
    let r = op(&n, &v, &va);
    step(d, &Val::BitVec(v, bvn(r)))
}

/// `evalBitVecAppend a b`.
pub fn eval_bitvec_append(d: &mut DSimpM<'_>, a: &Expr, b: &Expr) -> Res<DResult> {
    let (Some((n, va)), Some((m, vb))) = (bitvec_lit(a), bitvec_lit(b)) else {
        return Ok(rfl());
    };
    if !safe_width(&n.add(&m)) {
        return Ok(rfl());
    }
    let r = bv::append(&n, &m, &va, &vb);
    step(d, &Val::BitVec(n.add(&m), bvn(r)))
}

/// `evalBitVecCast m a`.
pub fn eval_bitvec_cast(d: &mut DSimpM<'_>, m: &Expr, a: &Expr) -> Res<DResult> {
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    let Some((_, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    if !safe_width(&m) {
        return Ok(rfl());
    }
    let r = slean_init::core_data::init::prelude::bit_vec_of_nat(&m, va.to_fin().val());
    step(d, &Val::BitVec(m, bvn(r)))
}

/// `evalBitVecShiftLeftZeroExtend a m`.
pub fn eval_bitvec_shift_left_zero_extend(
    d: &mut DSimpM<'_>,
    max_shift: &Nat,
    a: &Expr,
    m: &Expr,
) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    let Some(m) = get_nat_value(m) else {
        return Ok(rfl());
    };
    if !safe_shift_left(va.to_fin().val(), &m, max_shift) || !safe_width(&n.add(&m)) {
        return Ok(rfl());
    }
    let r = bv::shift_left_zero_extend(&n, &va, &m);
    step(d, &Val::BitVec(n.add(&m), bvn(r)))
}

/// `evalBitVecExtractLsb' start len a`.
pub fn eval_bitvec_extract_lsb_prime(
    d: &mut DSimpM<'_>,
    start: &Expr,
    len: &Expr,
    a: &Expr,
) -> Res<DResult> {
    let Some(start) = get_nat_value(start) else {
        return Ok(rfl());
    };
    let Some(len) = get_nat_value(len) else {
        return Ok(rfl());
    };
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    if !safe_width(&len) {
        return Ok(rfl());
    }
    let r = bv::extract_lsb_prime(&n, &start, &len, &va);
    step(d, &Val::BitVec(len, bvn(r)))
}

/// `evalBitVecReplicate i a`.
pub fn eval_bitvec_replicate(d: &mut DSimpM<'_>, i: &Expr, a: &Expr) -> Res<DResult> {
    let Some(i) = get_nat_value(i) else {
        return Ok(rfl());
    };
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    if !safe_width(&n.mul(&i)) {
        return Ok(rfl());
    }
    let r = bv::replicate(&n, &i, &va);
    step(d, &Val::BitVec(n.mul(&i), bvn(r)))
}

/// `evalBitVecAllOnes n`.
pub fn eval_bitvec_all_ones(d: &mut DSimpM<'_>, n: &Expr) -> Res<DResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    if !safe_width(&n) {
        return Ok(rfl());
    }
    let r = bv::all_ones(&n);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecToNat a`.
pub fn eval_bitvec_to_nat(d: &mut DSimpM<'_>, a: &Expr) -> Res<DResult> {
    let Some((_, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    step(d, &Val::Nat(bvn(va)))
}

/// `evalBitVecToInt a`.
pub fn eval_bitvec_to_int(d: &mut DSimpM<'_>, a: &Expr) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    step(d, &Val::Int(bv::to_int(&n, va)))
}

/// `evalBitVecOfInt n i`.
pub fn eval_bitvec_of_int(d: &mut DSimpM<'_>, n: &Expr, i: &Expr) -> Res<DResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(i) = get_int_value(i) else {
        return Ok(rfl());
    };
    if !safe_width(&n) {
        return Ok(rfl());
    }
    let r = bv::of_int(&n, &i);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecToFin a`.
pub fn eval_bitvec_to_fin(d: &mut DSimpM<'_>, a: &Expr) -> Res<DResult> {
    let Some((n, va)) = bitvec_lit(a) else {
        return Ok(rfl());
    };
    let size = slean_rt::nat::pow(&Nat::small(2), &n);
    step(d, &Val::Fin(size, bvn(va)))
}

/// `evalBitVecOfFin n a`.
pub fn eval_bitvec_of_fin(d: &mut DSimpM<'_>, n: &Expr, a: &Expr) -> Res<DResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(a) = get_fin_value(a) else {
        return Ok(rfl());
    };
    if !safe_width(&n) {
        return Ok(rfl());
    }
    let r = slean_init::core_data::init::prelude::bit_vec_of_nat(&n, a.val().val());
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecOfNat n a`: `BitVec.ofNat n a` for a width that evaluates to a numeral but is not
/// one.
pub fn eval_bitvec_of_nat(d: &mut DSimpM<'_>, n: &Expr, a: &Expr) -> Res<DResult> {
    let Some(a) = get_nat_value(a) else {
        return Ok(rfl());
    };
    if get_nat_value(n).is_some() {
        return Ok(rfl());
    }
    let Some(n) =
        crate::meta::offset::exports::eval_nat(crate::sym::d_simp::d_simp_m::meta(d), n.clone())?
            .get()
            .cloned()
    else {
        return Ok(rfl());
    };
    if !safe_width(&n) {
        return Ok(rfl());
    }
    let r = slean_init::core_data::init::prelude::bit_vec_of_nat(&n, &a);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `evalBitVecOfNatClamp n a`.
pub fn eval_bitvec_of_nat_clamp(d: &mut DSimpM<'_>, n: &Expr, a: &Expr) -> Res<DResult> {
    let Some(n) = get_nat_value(n) else {
        return Ok(rfl());
    };
    let Some(a) = get_nat_value(a) else {
        return Ok(rfl());
    };
    if !safe_width(&n) {
        return Ok(rfl());
    }
    let r = bva::of_nat_clamp(&n, &a);
    step(d, &Val::BitVec(n, bvn(r)))
}

/// `eval…ToBitVec a` for a fixed-width integer literal of type `ty`.
pub(crate) fn eval_fixed_to_bitvec(d: &mut DSimpM<'_>, ty: Ty, a: &Expr) -> Res<DResult> {
    let Some(v) = get_val(ty, a) else {
        return Ok(rfl());
    };
    let Some((bits, x)) = fixed_bits(&v) else {
        return Ok(rfl());
    };
    step(
        d,
        &Val::BitVec(Nat::from_u64(bits as u64), Nat::from_u64(x)),
    )
}

/// `EvalStepConfig.maxExponent` (`255` by default).
fn max_exponent(config: &lean_types::lean::meta::sym::d_simp::eval_ground::EvalStepConfig) -> Nat {
    config.max_exponent().clone()
}

/// `EvalStepConfig.maxShiftLeft` (v4.37, `65536` by default; unused on v4.36).
fn max_shift_left(
    config: &lean_types::lean::meta::sym::d_simp::eval_ground::EvalStepConfig,
) -> Nat {
    config.max_shift_left().clone()
}

/// The `n`th argument of an application of `name` to `arity` arguments (`match_expr`).
fn args_of<const N: usize>(f: &Expr, args: &[Expr], name: &Name) -> Option<[Expr; N]> {
    let a = app_of(f, args, name, N)?;
    let v: Vec<Expr> = a.iter().cloned().collect();
    v.try_into().ok()
}

/// `evalGround config e`: one operation of a builtin type on literals, evaluated.
pub fn eval_ground(
    d: &mut DSimpM<'_>,
    config: &lean_types::lean::meta::sym::d_simp::eval_ground::EvalStepConfig,
    e: Expr,
) -> Res<DResult> {
    let (f, args) = spine(&e);
    let mx = max_exponent(config);
    macro_rules! on {
        ($name:expr, $n:literal, |$a:ident| $body:expr) => {
            if let Some($a) = args_of::<$n>(&f, &args, $name.get()) {
                return $body;
            }
        };
    }
    on!(HADD, 6, |x| eval_add(d, &x[0], &x[4], &x[5]));
    on!(HSUB, 6, |x| eval_sub(d, &x[0], &x[4], &x[5]));
    on!(HMUL, 6, |x| eval_mul(d, &x[0], &x[4], &x[5]));
    on!(HDIV, 6, |x| eval_div(d, &e, &x[0], &x[4], &x[5]));
    on!(HMOD, 6, |x| eval_mod(d, &x[0], &x[4], &x[5]));
    on!(HPOW, 6, |x| eval_pow(d, &mx, &x[0], &x[1], &x[4], &x[5]));
    on!(HAND, 6, |x| eval_and(d, &x[0], &x[4], &x[5]));
    on!(HXOR, 6, |x| eval_xor(d, &x[0], &x[4], &x[5]));
    on!(HOR, 6, |x| eval_or(d, &x[0], &x[4], &x[5]));
    let ms = max_shift_left(config);
    on!(HSHIFT_LEFT, 6, |x| eval_shift(
        d, true, &ms, &x[0], &x[1], &x[4], &x[5]
    ));
    on!(HSHIFT_RIGHT, 6, |x| eval_shift(
        d, false, &ms, &x[0], &x[1], &x[4], &x[5]
    ));
    on!(INV_INV, 3, |x| eval_inv(d, &x[0], &x[2]));
    on!(NEG_NEG, 3, |x| {
        let r = eval_neg(d, &x[0], &x[2])?;
        Ok(skip_if_unchanged(&e, r))
    });
    on!(COMPLEMENT, 3, |x| eval_complement(d, &x[0], &x[2]));
    on!(NAT_GCD, 2, |x| {
        let (Some(a), Some(b)) = (get_nat_value(&x[0]), get_nat_value(&x[1])) else {
            return Ok(rfl());
        };
        step(d, &Val::Nat(a.gcd(&b)))
    });
    on!(NAT_SUCC, 1, |x| {
        let Some(a) = get_nat_value(&x[0]) else {
            return Ok(rfl());
        };
        step(d, &Val::Nat(a.add(&Nat::small(1))))
    });
    on!(NAT_LOG2, 1, |x| eval_log2(d, &x[0], &mx));
    on!(INT_GCD, 2, |x| eval_int_gcd(d, &x[0], &x[1]));
    on!(INT_TDIV, 2, |x| eval_bin_int(d, &x[0], &x[1], |a, b| a
        .div(&b)));
    on!(INT_FDIV, 2, |x| eval_bin_int(d, &x[0], &x[1], |a, b| {
        slean_init::arith::init::data::int::div_mod::basic::fdiv(&a, &b)
    }));
    on!(INT_BDIV, 2, |x| eval_int_bdiv(d, &x[0], &x[1]));
    on!(INT_TMOD, 2, |x| eval_bin_int(d, &x[0], &x[1], |a, b| a
        .modulo(&b)));
    on!(INT_FMOD, 2, |x| eval_bin_int(d, &x[0], &x[1], |a, b| {
        slean_init::arith::init::data::int::div_mod::basic::fmod(&a, &b)
    }));
    on!(INT_BMOD, 2, |x| eval_int_bmod(d, &x[0], &x[1]));
    on!(BEQ, 4, |x| eval_beq(d, &x[0], &x[2], &x[3]));
    on!(BNE, 4, |x| eval_bne(d, &x[0], &x[2], &x[3]));
    on!(BOOL_AND, 2, |x| eval_bin_bool(d, BinOp::And, &x[0], &x[1]));
    on!(BOOL_OR, 2, |x| eval_bin_bool(d, BinOp::Or, &x[0], &x[1]));
    on!(BOOL_NOT, 1, |x| eval_unary_bool(d, |b| !b, &x[0]));
    on!(HAPPEND, 6, |x| {
        if ty_of(&x[0]) == Some(BitVec) {
            eval_bitvec_append(d, &x[4], &x[5])
        } else {
            Ok(rfl())
        }
    });
    on!(GET_ELEM, 8, |x| {
        if ty_of(&x[0]) == Some(BitVec) {
            eval_bitvec_nat_bool(d, &x[5], &x[6], bv::get_lsb_d)
        } else {
            Ok(rfl())
        }
    });
    on!(BV_APPEND, 4, |x| eval_bitvec_append(d, &x[2], &x[3]));
    on!(BV_SHIFT_LEFT, 3, |x| {
        // v4.37's `evalBitVecShiftLeft`: the shift checked by `isSafeShiftLeft` (spec 036 FR4).
        if let (Some((_, va)), Some(i)) = (bitvec_lit(&x[1]), get_nat_value(&x[2])) {
            if !safe_shift_left(va.to_fin().val(), &i, &ms) {
                return Ok(rfl());
            }
        }
        eval_bitvec_nat_bitvec(d, &x[1], &x[2], bv::shift_left)
    });
    on!(BV_USHIFT_RIGHT, 3, |x| eval_bitvec_nat_bitvec(
        d,
        &x[1],
        &x[2],
        bv::ushift_right
    ));
    on!(BV_SSHIFT_RIGHT, 3, |x| eval_bitvec_nat_bitvec(
        d,
        &x[1],
        &x[2],
        |n, a, i| { bv::sshift_right(n, a.clone(), i) }
    ));
    on!(BV_SSHIFT_RIGHT_PRIME, 4, |x| eval_bin_bitvec(
        d,
        &x[2],
        &x[3],
        |n, a, b| { bv::sshift_right_prime(n, n, a.clone(), b) }
    ));
    on!(BV_ROTATE_LEFT, 3, |x| eval_bitvec_nat_bitvec(
        d,
        &x[1],
        &x[2],
        bv::rotate_left
    ));
    on!(BV_ROTATE_RIGHT, 3, |x| eval_bitvec_nat_bitvec(
        d,
        &x[1],
        &x[2],
        bv::rotate_right
    ));
    on!(BV_UDIV, 3, |x| eval_bin_bitvec(d, &x[1], &x[2], bv::udiv));
    on!(BV_UMOD, 3, |x| eval_bin_bitvec(d, &x[1], &x[2], bv::umod));
    on!(BV_SDIV, 3, |x| eval_bin_bitvec(d, &x[1], &x[2], bv::sdiv));
    on!(BV_SMOD, 3, |x| eval_bin_bitvec(d, &x[1], &x[2], bv::smod));
    on!(BV_SREM, 3, |x| eval_bin_bitvec(d, &x[1], &x[2], bv::srem));
    on!(BV_SMT_UDIV, 3, |x| eval_bin_bitvec(
        d,
        &x[1],
        &x[2],
        bv::smt_u_div
    ));
    on!(BV_SMT_SDIV, 3, |x| eval_bin_bitvec(
        d,
        &x[1],
        &x[2],
        bv::smt_s_div
    ));
    on!(BV_ABS, 2, |x| eval_unary_bitvec(d, &x[1], bv::abs));
    on!(BV_CLZ, 2, |x| eval_unary_bitvec(d, &x[1], bv_clz));
    on!(BV_CPOP, 2, |x| eval_unary_bitvec(
        d,
        &x[1],
        |n, a| bv::cpop(n.clone(), a)
    ));
    on!(BV_ULT, 3, |x| eval_pred_bitvec(d, &x[1], &x[2], bv::ult));
    on!(BV_ULE, 3, |x| eval_pred_bitvec(d, &x[1], &x[2], bv::ule));
    on!(BV_SLT, 3, |x| eval_pred_bitvec(
        d,
        &x[1],
        &x[2],
        |n, a, b| bv::slt(n, a.clone(), b.clone())
    ));
    on!(BV_SLE, 3, |x| eval_pred_bitvec(
        d,
        &x[1],
        &x[2],
        |n, a, b| bv::sle(n, a.clone(), b.clone())
    ));
    on!(BV_GET_LSB_D, 3, |x| eval_bitvec_nat_bool(
        d,
        &x[1],
        &x[2],
        bv::get_lsb_d
    ));
    on!(BV_GET_MSB_D, 3, |x| eval_bitvec_nat_bool(
        d,
        &x[1],
        &x[2],
        bv::get_msb_d
    ));
    on!(BV_SET_WIDTH, 3, |x| eval_bitvec_extend(
        d,
        &x[1],
        &x[2],
        bv::set_width
    ));
    on!(BV_ZERO_EXTEND, 3, |x| eval_bitvec_extend(
        d,
        &x[1],
        &x[2],
        bv::zero_extend
    ));
    on!(BV_SIGN_EXTEND, 3, |x| eval_bitvec_extend(
        d,
        &x[1],
        &x[2],
        |w, v, a| { bv::sign_extend(w, v, a.clone()) }
    ));
    on!(BV_SET_WIDTH_PRIME, 4, |x| eval_bitvec_extend(
        d,
        &x[1],
        &x[3],
        bv::set_width
    ));
    on!(BV_CAST, 4, |x| eval_bitvec_cast(d, &x[1], &x[3]));
    on!(BV_SHIFT_LEFT_ZERO_EXTEND, 3, |x| {
        eval_bitvec_shift_left_zero_extend(d, &ms, &x[1], &x[2])
    });
    on!(BV_EXTRACT_LSB_PRIME, 4, |x| eval_bitvec_extract_lsb_prime(
        d, &x[1], &x[2], &x[3]
    ));
    on!(BV_REPLICATE, 3, |x| eval_bitvec_replicate(d, &x[1], &x[2]));
    on!(BV_ALL_ONES, 1, |x| eval_bitvec_all_ones(d, &x[0]));
    on!(BV_TO_NAT, 2, |x| eval_bitvec_to_nat(d, &x[1]));
    on!(BITVEC_OF_NAT, 2, |x| eval_bitvec_of_nat(d, &x[0], &x[1]));
    on!(BV_OF_NAT_CLAMP, 2, |x| eval_bitvec_of_nat_clamp(
        d, &x[0], &x[1]
    ));
    on!(BV_TO_INT, 2, |x| eval_bitvec_to_int(d, &x[1]));
    on!(BV_OF_INT, 2, |x| eval_bitvec_of_int(d, &x[0], &x[1]));
    on!(BV_TO_FIN, 2, |x| eval_bitvec_to_fin(d, &x[1]));
    on!(BV_OF_FIN, 2, |x| eval_bitvec_of_fin(d, &x[0], &x[1]));
    on!(INT8_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, I8, &x[0]));
    on!(INT16_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, I16, &x[0]));
    on!(INT32_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, I32, &x[0]));
    on!(INT64_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, I64, &x[0]));
    on!(UINT8_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, U8, &x[0]));
    on!(UINT16_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, U16, &x[0]));
    on!(UINT32_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, U32, &x[0]));
    on!(UINT64_TO_BITVEC, 1, |x| eval_fixed_to_bitvec(d, U64, &x[0]));
    Ok(rfl())
}

// ----- C entries (the compiled signatures' argument forms)

/// `evalGround config e`; v4.37's entry borrows `e` (spec 036 FR4).
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.evalGround", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_eval_ground(
    d: &mut DSimpM<'_>,
    config: &lean_types::lean::meta::sym::d_simp::eval_ground::EvalStepConfig,
    e: &Expr,
) -> Res<DResult> {
    eval_ground(d, config, e.clone())
}

/// `skipIfUnchanged e result`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.skipIfUnchanged",
    boxed
)]
pub fn entry_skip_if_unchanged(e: &Expr, result: &DResult) -> DResult {
    skip_if_unchanged(e, result.clone())
}

macro_rules! entry3 {
    ($(#[$name_lean:meta])* $name:ident, $f:ident) => {
        #[doc = concat!("`", stringify!($f), " α a b`.")]
        $(#[$name_lean])* pub fn $name(d: &mut DSimpM<'_>, alpha: &Expr, a: &Expr, b: &Expr) -> Res<DResult> {
            $f(d, alpha, a, b)
        }
    };
}
macro_rules! entry2 {
    ($(#[$name_lean:meta])* $name:ident, $f:ident) => {
        #[doc = concat!("`", stringify!($f), " a b`.")]
        $(#[$name_lean])* pub fn $name(d: &mut DSimpM<'_>, a: &Expr, b: &Expr) -> Res<DResult> {
            $f(d, a, b)
        }
    };
}
macro_rules! entry1 {
    ($(#[$name_lean:meta])* $name:ident, $f:ident) => {
        #[doc = concat!("`", stringify!($f), " a`.")]
        $(#[$name_lean])* pub fn $name(d: &mut DSimpM<'_>, a: &Expr) -> Res<DResult> {
            $f(d, a)
        }
    };
}
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalAdd", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_add,
    eval_add
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalSub", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_sub,
    eval_sub
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalMul", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_mul,
    eval_mul
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalMod", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_mod,
    eval_mod
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalAnd", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_and,
    eval_and
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalOr", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_or,
    eval_or
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalXOr", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_xor,
    eval_xor
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBEq", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_beq,
    eval_beq
);
entry3!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBNe", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    entry_eval_bne,
    eval_bne
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalNeg", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_neg,
    eval_neg
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalComplement", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_complement,
    eval_complement
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalInv", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_inv,
    eval_inv
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalIntGcd", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_int_gcd,
    eval_int_gcd
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalIntBMod", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_int_bmod,
    eval_int_bmod
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalIntBDiv", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_int_bdiv,
    eval_int_bdiv
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecAppend", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_append,
    eval_bitvec_append
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecCast", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_cast,
    eval_bitvec_cast
);
/// `evalBitVecShiftLeftZeroExtend maxShiftLeft a m` (v4.37: the shift bounded by
/// `maxShiftLeft`).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecShiftLeftZeroExtend", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_eval_bitvec_shift_left_zero_extend(
    d: &mut DSimpM<'_>,
    max_shift_left: &Nat,
    a: &Expr,
    m: &Expr,
) -> Res<DResult> {
    eval_bitvec_shift_left_zero_extend(d, max_shift_left, a, m)
}
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecReplicate", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_replicate,
    eval_bitvec_replicate
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecOfInt", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_of_int,
    eval_bitvec_of_int
);
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecOfFin", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_of_fin,
    eval_bitvec_of_fin
);
/// `evalBitVecOfNat n a` (v4.37: `n` owned, `a` borrowed).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecOfNat", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_eval_bitvec_of_nat(d: &mut DSimpM<'_>, n: Expr, a: &Expr) -> Res<DResult> {
    eval_bitvec_of_nat(d, &n, a)
}
entry2!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecOfNatClamp", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_of_nat_clamp,
    eval_bitvec_of_nat_clamp
);
entry1!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecAllOnes", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_all_ones,
    eval_bitvec_all_ones
);
entry1!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecToNat", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_to_nat,
    eval_bitvec_to_nat
);
entry1!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecToInt", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_to_int,
    eval_bitvec_to_int
);
entry1!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecToFin", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_bitvec_to_fin,
    eval_bitvec_to_fin
);

/// `evalDiv e α a b`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalDiv", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_eval_div(
    d: &mut DSimpM<'_>,
    e: &Expr,
    alpha: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    eval_div(d, e, alpha, a, b)
}

/// `evalPow maxExponent α β a b`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalPow", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_eval_pow(
    d: &mut DSimpM<'_>,
    max_exponent: &Nat,
    alpha: &Expr,
    beta: &Expr,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    eval_pow(d, max_exponent, alpha, beta, a, b)
}

/// `evalShift left maxShiftLeft α β a b` (v4.37: a left shift bounded by `maxShiftLeft`).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalShift", boxed, red_arg(x0, x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn entry_eval_shift(
    d: &mut DSimpM<'_>,
    left: bool,
    max_shift_left: &Nat,
    alpha: Expr,
    beta: Expr,
    a: &Expr,
    b: &Expr,
) -> Res<DResult> {
    eval_shift(d, left, max_shift_left, &alpha, &beta, a, b)
}

/// `evalLog2 a maxExponent`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalLog2", boxed, red_arg(x0 borrowed, x1 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_eval_log2(d: &mut DSimpM<'_>, a: &Expr, max_exponent: &Nat) -> Res<DResult> {
    eval_log2(d, a, max_exponent)
}

/// `evalBitVecExtractLsb' start len a`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalBitVecExtractLsb'", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_eval_bitvec_extract_lsb_prime(
    d: &mut DSimpM<'_>,
    start: &Expr,
    len: &Expr,
    a: &Expr,
) -> Res<DResult> {
    eval_bitvec_extract_lsb_prime(d, start, len, a)
}

macro_rules! entry_to_bitvec {
    ($(#[$name_lean:meta])* $name:ident, $ty:expr) => {
        #[doc = concat!("`eval", stringify!($ty), "ToBitVec a`.")]
        $(#[$name_lean])* pub fn $name(d: &mut DSimpM<'_>, a: &Expr) -> Res<DResult> {
            eval_fixed_to_bitvec(d, $ty, a)
        }
    };
}
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalInt8ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_int8_to_bitvec,
    I8
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalInt16ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_int16_to_bitvec,
    I16
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalInt32ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_int32_to_bitvec,
    I32
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalInt64ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_int64_to_bitvec,
    I64
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalUInt8ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_uint8_to_bitvec,
    U8
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalUInt16ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_uint16_to_bitvec,
    U16
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalUInt32ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_uint32_to_bitvec,
    U32
);
entry_to_bitvec!(
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.DSimp.EvalGround.0.Lean.Meta.Sym.DSimp.evalUInt64ToBitVec", boxed, red_arg(x0 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    entry_eval_uint64_to_bitvec,
    U64
);

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__", module = "Lean.Meta.Sym.DSimp.EvalGround")] pub c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_18();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_0 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_0" = {
        let x_1 = s("Lean");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_1 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_1" = {
        let x_1 = s("Meta");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_10 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_10" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_11 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_11" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_10();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_12 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_12" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_11();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_13 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_13" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_9();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_14 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_14" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_15 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_15" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_14();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_16 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_16" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_15();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_17 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_17" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_13();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_18 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_18" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_17();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_5();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_2 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_2" = {
        let x_1 = s("Sym");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_3 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_3" = {
        let x_1 = s("DSimp");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_4 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_4" = {
        let x_1 = s("commandDeclare_eval_bin__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_5 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_4();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_6 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_6" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_7" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_8 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_8" = {
        let x_1 = s("declare_eval_bin");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_9 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin__._closed_9" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_8();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__", module = "Lean.Meta.Sym.DSimp.EvalGround")] pub c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_0 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_0" = {
        let x_1 = s("commandDeclare_eval_bin_bitwise__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_1 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_0();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_2 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_2" = {
        let x_1 = s("declare_eval_bin_bitwise");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_3 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_4 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_4" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_3();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_5 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_4();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_6 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bitwise__._closed_6" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_5();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bitwise_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__", module = "Lean.Meta.Sym.DSimp.EvalGround")] pub c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_0 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_0" = {
        let x_1 = s("commandDeclare_eval_bin_bool_pred__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_1 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_1" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_0();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_3();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_2();
        let x_4 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_1();
        let x_5 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_0();
        let x_6 = f_l_lean_name_mkstr5(x_5.clone(), x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone());
        x_6
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_2 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_2" = {
        let x_1 = s("declare_eval_bin_bool_pred");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_3 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_3" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_2();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_4 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_4" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_12();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_3();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_5 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_5" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_16();
        let x_2 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_4();
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_00_closed_7();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_6 "Lean.Meta.Sym.DSimp.commandDeclare_eval_bin_bool_pred__._closed_6" = {
        let x_1 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_5();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_meta_sym_dsimp_commanddeclare_eval_bin_bool_pred_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
