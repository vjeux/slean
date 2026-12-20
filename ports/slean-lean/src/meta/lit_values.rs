//! Port of Lean v4.37.0's `src/Lean/Meta/LitValues.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the literal recognizers (`getNatValue?`, `getIntValue?`,
//! `getOfNatValue?`, `getCharValue?`, `getStringValue?`, `getUInt*Value?`, `getInt*Value?`, the
//! `Rat`, `Fin`, `BitVec` and float recognizers, `getListLit?`, `getArrayLit?`),
//! `floatLitValuesEq?`, `normLitValue`, `isLitValue` and `litToCtor`.

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;

use crate::core::rt::views::*;
use lean_obj::{Int, Nat};
use lean_types::lean::expr::LiteralView;

crate::static_name! {
    N_FLOAT = "Float";
    N_FLOAT32 = "Float32";
    N_OF_SCIENTIFIC = "OfScientific.ofScientific";
    N_BIT_VEC = "BitVec";
    N_BIT_VEC_OF_NAT = "BitVec.ofNat";
    N_BIT_VEC_OF_NAT_LT = "BitVec.ofNatLT";
    N_FIN = "Fin";
    N_OF_NAT_OF_NAT = "OfNat.ofNat";
    N_NAT = "Nat";
    N_INT = "Int";
    N_NEG_NEG = "Neg.neg";
    N_CHAR_OF_NAT = "Char.ofNat";
    N_UINT8 = "UInt8";
    N_UINT16 = "UInt16";
    N_UINT32 = "UInt32";
    N_UINT64 = "UInt64";
    N_LIST_NIL = "List.nil";
    N_LIST_CONS = "List.cons";
    N_LIST_TO_ARRAY = "List.toArray";
    N_INT8 = "Int8";
    N_INT16 = "Int16";
    N_INT32 = "Int32";
    N_INT64 = "Int64";
    N_BOOL_TRUE = "Bool.true";
    N_BOOL_FALSE = "Bool.false";
    N_NAT_ZERO = "Nat.zero";
    N_NAT_SUCC = "Nat.succ";
    N_INT_NEG_SUCC = "Int.negSucc";
    N_INT_OF_NAT = "Int.ofNat";
    N_LT_LT = "LT.lt";
    N_INST_LT_NAT = "instLTNat";
    N_OF_DECIDE_EQ_TRUE = "of_decide_eq_true";
    N_NAT_DEC_LT = "Nat.decLt";
    N_FIN_MK = "Fin.mk";
}

fn consume_mdata(e: &Expr) -> &Expr {
    crate::meta::infer_type::consume_mdata(e)
}

/// `let_expr c a₁ … aₙ ← e`: `instantiateMVarsIfMVarApp e`, then as `match_expr`.
fn let_expr_m(m: &mut MetaM<'_>, e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    if e.get_app_fn().is_mvar() {
        let e = m.instantiate_mvars(e.clone());
        let_expr(&e, c, n)
    } else {
        let_expr(e, c, n)
    }
}

/// `match_expr e with | c a₁ … aₙ => …` (`e.cleanupAnnotations`, then `e.isAppOfArity c n`): the
/// arguments.
fn let_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    crate::meta::expr_match::safe::app_args(e, c, n)
}

/// `getRawNatValue? e`.
pub fn get_raw_nat_value_q(e: &Expr) -> Option<Nat> {
    match consume_mdata(e).view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `getOfNatValue? e typeDeclName`.
pub fn get_of_nat_value_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    type_decl_name: &Name,
) -> MetaResult<Option<(Nat, Expr)>> {
    let Some(args) = let_expr_m(m, e, N_OF_NAT_OF_NAT.get(), 3) else {
        return Ok(None);
    };
    let ty = m.whnf_d(args[0].clone())?;
    if !crate::data::vocab::expr::is_const_of(&ty.get_app_fn(), type_decl_name) {
        return Ok(None);
    }
    let Some(n) = get_raw_nat_value_q(&args[1]) else {
        return Ok(None);
    };
    Ok(Some((n, ty)))
}

/// `getNatValue? e`.
pub fn get_nat_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
    let e = consume_mdata(e);
    if let Some(n) = get_raw_nat_value_q(e) {
        return Ok(Some(n));
    }
    Ok(get_of_nat_value_q(m, e, N_NAT.get())?.map(|(n, _)| n))
}

/// `isNatValue e`: `true` if `getNatValue? e` is `some _`.
pub fn is_nat_value(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    let e = consume_mdata(e);
    if crate::data::vocab::expr::is_raw_nat_lit(e) {
        return Ok(true);
    }
    let Some(args) = let_expr_m(m, e, N_OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    if !crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(&args[1])) {
        return Ok(false);
    }
    let ty = m.whnf_d(args[0].clone())?;
    Ok(crate::data::vocab::expr::is_const_of(
        &ty.get_app_fn(),
        N_NAT.get(),
    ))
}

/// `isNonZeroNatValue e`: `true` if `getNatValue? e` is `some n` with `n ≠ 0`.
pub fn is_non_zero_nat_value(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    let e = consume_mdata(e);
    if let ExprView::Lit { a0 } = e.view() {
        if let LiteralView::NatVal { val } = a0.view() {
            return Ok(*val != Nat::small(0));
        }
    }
    let Some(args) = let_expr_m(m, e, N_OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    let n = match consume_mdata(&args[1]).view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::NatVal { val } => val.clone(),
            _ => return Ok(false),
        },
        _ => return Ok(false),
    };
    if n == Nat::small(0) {
        return Ok(false);
    }
    let ty = m.whnf_d(args[0].clone())?;
    Ok(crate::data::vocab::expr::is_const_of(
        &ty.get_app_fn(),
        N_NAT.get(),
    ))
}

/// `isOfNatValue e typeDeclName` (private): `true` if `e` is an `OfNat.ofNat`-application encoding
/// a numeral of the type `typeDeclName`.
fn is_of_nat_value(m: &mut MetaM<'_>, e: &Expr, type_decl_name: &Name) -> MetaResult<bool> {
    let Some(args) = let_expr_m(m, e, N_OF_NAT_OF_NAT.get(), 3) else {
        return Ok(false);
    };
    if !crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(&args[1])) {
        return Ok(false);
    }
    let ty = m.whnf_d(args[0].clone())?;
    Ok(crate::data::vocab::expr::is_const_of(
        &ty.get_app_fn(),
        type_decl_name,
    ))
}

/// `isIntValue e`: `true` if `getIntValue? e` is `some _`.
pub fn is_int_value(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    if is_of_nat_value(m, e, N_INT.get())? {
        return Ok(true);
    }
    let Some(args) = let_expr_m(m, e, N_NEG_NEG.get(), 3) else {
        return Ok(false);
    };
    is_of_nat_value(m, &args[2], N_INT.get())
}

/// `getIntValue? e`.
pub fn get_int_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Int>> {
    if let Some((n, _)) = get_of_nat_value_q(m, e, N_INT.get())? {
        return Ok(Some(Int::of_nat(&n)));
    }
    let Some(args) = let_expr_m(m, e, N_NEG_NEG.get(), 3) else {
        return Ok(None);
    };
    let Some((n, _)) = get_of_nat_value_q(m, &args[2], N_INT.get())? else {
        return Ok(None);
    };
    Ok(Some(Int::of_nat(&n).neg()))
}

/// `Char.ofNat n`: the scalar value when `n` is a valid code point, else `'\0'`.
fn char_of_nat(n: &Nat) -> u32 {
    match n.to_u64() {
        Some(v) if v < 0xd800 || (0xdfff < v && v < 0x110000) => v as u32,
        _ => 0,
    }
}

/// `getCharValue? e`.
pub fn get_char_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<u32>> {
    let Some(args) = let_expr_m(m, e, N_CHAR_OF_NAT.get(), 1) else {
        return Ok(None);
    };
    Ok(get_nat_value_q(m, &args[0])?.map(|n| char_of_nat(&n)))
}

/// `getStringValue? e`.
pub fn get_string_value_q(e: &Expr) -> Option<LString> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::StrVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `getByteArrayValue? e`.
pub fn get_byte_array_value_q(e: &Expr) -> Option<lean_types::ByteArray> {
    match e.view() {
        ExprView::Lit { a0 } => match a0.view() {
            LiteralView::ByteArrayVal { val } => Some(val.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// The low 64 bits of a natural number (`UInt64.ofNat` and the narrower `ofNat`s truncate them).
fn low_bits(n: &Nat) -> u64 {
    match n.to_u64() {
        Some(v) => v,
        None => n.limbs().and_then(|l| l.first().copied()).unwrap_or(0),
    }
}

fn get_uint_value_q(m: &mut MetaM<'_>, e: &Expr, ty: &Name) -> MetaResult<Option<u64>> {
    Ok(get_of_nat_value_q(m, e, ty)?.map(|(n, _)| low_bits(&n)))
}

/// `getUInt8Value? e`.
pub fn get_uint8_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<u8>> {
    Ok(get_uint_value_q(m, e, N_UINT8.get())?.map(|v| v as u8))
}

/// `getUInt16Value? e`.
pub fn get_uint16_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<u16>> {
    Ok(get_uint_value_q(m, e, N_UINT16.get())?.map(|v| v as u16))
}

/// `getUInt32Value? e`.
pub fn get_uint32_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<u32>> {
    Ok(get_uint_value_q(m, e, N_UINT32.get())?.map(|v| v as u32))
}

/// `getUInt64Value? e`.
pub fn get_uint64_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<u64>> {
    get_uint_value_q(m, e, N_UINT64.get())
}

/// `getFinValue? e`: `⟨n, v⟩` when `e` is an `OfNat.ofNat` literal of type `Fin n` (`n ≠ 0`, `v`
/// reduced modulo `n`).
pub fn get_fin_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<(Nat, Nat)>> {
    let Some((v, ty)) = get_of_nat_value_q(m, e, N_FIN.get())? else {
        return Ok(None);
    };
    let arg = crate::data::vocab::expr::app_arg_bang(&ty);
    let arg = m.whnf_d(arg)?;
    let Some(n) = get_nat_value_q(m, &arg)? else {
        return Ok(None);
    };
    if n.is_zero() {
        return Ok(None);
    }
    let v = v.modulo(&n);
    Ok(Some((n, v)))
}

/// `BitVec.ofNat n v`: `v` modulo `2^n`.
pub fn bit_vec_of_nat(n: &Nat, v: &Nat) -> Nat {
    v.modulo(&slean_rt::nat::pow(&Nat::small(2), n))
}

/// `getBitVecValue? e`: `⟨n, v⟩` for `BitVec.ofNat n v`, `BitVec.ofNatLT n v _`, or an
/// `OfNat.ofNat` literal of type `BitVec n` (the value reduced modulo `2^n`).
pub fn get_bit_vec_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<(Nat, Nat)>> {
    // `none` where the width is not safe to evaluate (`isSafeBitVecWidth`).
    {
        // `match_expr e with` as a `do` element: matched after `instantiateMVarsIfMVarApp e`.
        let ei = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, e);
        let lits = if let Some(args) = let_expr(&ei, N_BIT_VEC_OF_NAT.get(), 2) {
            Some((args[0].clone(), args[1].clone()))
        } else {
            let_expr(&ei, N_BIT_VEC_OF_NAT_LT.get(), 3)
                .map(|args| (args[0].clone(), args[1].clone()))
        };
        if let Some((ne, ve)) = lits {
            let Some(n) = get_nat_value_q(m, &ne)? else {
                return Ok(None);
            };
            if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&n) {
                return Ok(None);
            }
            let Some(v) = get_nat_value_q(m, &ve)? else {
                return Ok(None);
            };
            let v = bit_vec_of_nat(&n, &v);
            return Ok(Some((n, v)));
        }
        let Some((v, ty)) = get_of_nat_value_q(m, e, N_BIT_VEC.get())? else {
            return Ok(None);
        };
        let arg = m.whnf_d(crate::data::vocab::expr::app_arg_bang(&ty))?;
        let Some(n) = get_nat_value_q(m, &arg)? else {
            return Ok(None);
        };
        if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&n) {
            return Ok(None);
        }
        let v = bit_vec_of_nat(&n, &v);
        Ok(Some((n, v)))
    }
}

fn pow2(bits: &Nat) -> Nat {
    lean_types::externs::init::prelude::pow(&Nat::small(2), bits)
}

/// `getLitValueModulus? α`: the number of values of a fixed-width literal type (`Fin n`,
/// `BitVec w`, the `UInt`s and `Int`s), as a `match_expr` in a `do` block.
pub fn get_lit_value_modulus_q(m: &mut MetaM<'_>, alpha: &Expr) -> MetaResult<Option<Nat>> {
    {
        let a = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, alpha);
        if let Some(args) = let_expr(&a, N_FIN.get(), 1) {
            return get_nat_value_q(m, &args[0]);
        }
        if let Some(args) = let_expr(&a, N_BIT_VEC.get(), 1) {
            let Some(w) = get_nat_value_q(m, &args[0])? else {
                return Ok(None);
            };
            if !crate::env::safe_exponentiation::is_safe_bit_vec_width(&w) {
                return Ok(None);
            }
            return Ok(Some(pow2(&w)));
        }
        for (n, bits) in [
            (N_UINT8.get(), 8),
            (N_UINT16.get(), 16),
            (N_UINT32.get(), 32),
            (N_UINT64.get(), 64),
            (N_INT8.get(), 8),
            (N_INT16.get(), 16),
            (N_INT32.get(), 32),
            (N_INT64.get(), 64),
        ] {
            if let_expr(&a, n, 0).is_some() {
                return Ok(Some(pow2(&Nat::small(bits))));
            }
        }
        Ok(None)
    }
}

/// `getBoolLit? e`.
pub fn get_bool_lit_q(e: &Expr) -> Option<bool> {
    match consume_mdata(e).view() {
        ExprView::Const { decl_name, .. } if decl_name == N_BOOL_TRUE.get() => Some(true),
        ExprView::Const { decl_name, .. } if decl_name == N_BOOL_FALSE.get() => Some(false),
        _ => None,
    }
}

fn cnst(n: &Name) -> Expr {
    Expr::r#const(n.clone(), List::nil())
}

/// `litToCtor e`: a `Nat`, `Int` or `Fin` literal as its constructor application, the proof of
/// `Fin.mk`'s bound built by hand (`of_decide_eq_true` over `Nat.decLt` and `eagerReflBoolTrue`).
pub fn lit_to_ctor(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let e = m.instantiate_mvars(e);
    if let Some(n) = get_nat_value_q(m, &e)? {
        if n.is_zero() {
            return Ok(cnst(N_NAT_ZERO.get()));
        }
        return Ok(Expr::app(
            cnst(N_NAT_SUCC.get()),
            crate::data::vocab::expr::mk_nat_lit(n.sub(&Nat::small(1))),
        ));
    }
    if let Some(n) = get_int_value_q(m, &e)? {
        if n < Int::from_i64(0) {
            let k = n.add(&Int::from_i64(1)).neg().to_nat();
            return Ok(Expr::app(
                cnst(N_INT_NEG_SUCC.get()),
                crate::data::vocab::expr::mk_nat_lit(k),
            ));
        }
        return Ok(Expr::app(
            cnst(N_INT_OF_NAT.get()),
            crate::data::vocab::expr::mk_nat_lit(n.to_nat()),
        ));
    }
    if let Some((n, v)) = get_fin_value_q(m, &e)? {
        let i = crate::data::vocab::expr::mk_nat_lit(v);
        let n = crate::data::vocab::expr::mk_nat_lit(n);
        let lt = Expr::r#const(
            N_LT_LT.get().clone(),
            List::cons(Level::zero(), List::nil()),
        );
        let p = [
            cnst(N_NAT.get()),
            cnst(N_INST_LT_NAT.get()),
            i.clone(),
            n.clone(),
        ]
        .into_iter()
        .fold(lt, Expr::app);
        let dec = Expr::app(Expr::app(cnst(N_NAT_DEC_LT.get()), i.clone()), n.clone());
        let h = [
            p,
            dec,
            crate::lean_globals::lean::expr::EAGER_REFL_BOOL_TRUE
                .get()
                .clone(),
        ]
        .into_iter()
        .fold(cnst(N_OF_DECIDE_EQ_TRUE.get()), Expr::app);
        return Ok([n, i, h].into_iter().fold(cnst(N_FIN_MK.get()), Expr::app));
    }
    Ok(e)
}

/// `getListLit? e` (`getListLitOf? e (return some ·)`).
pub fn get_list_lit_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Vec<Expr>>> {
    let mut e = m.instantiate_mvars(consume_mdata(e).clone());
    let mut r = Vec::new();
    loop {
        if let_expr(&e, N_LIST_NIL.get(), 1).is_some() {
            break;
        }
        let Some(args) = let_expr(&e, N_LIST_CONS.get(), 3) else {
            return Ok(None);
        };
        r.push(args[1].clone());
        e = args[2].clone();
    }
    Ok(Some(r))
}

/// `getListLitOf? e f`: the elements of a `List.cons`/`List.nil` chain (after
/// `instantiateMVars e.consumeMData`) each recognized by `f`, in order; `none` as soon as `f` gives
/// `none` or the chain is not a literal.
pub fn get_list_lit_of_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    f: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Option<lean_obj::Obj>>,
) -> MetaResult<Option<Vec<lean_obj::Obj>>> {
    let mut e = m.instantiate_mvars(consume_mdata(e).clone());
    let mut r = Vec::new();
    loop {
        if let_expr(&e, N_LIST_NIL.get(), 1).is_some() {
            break;
        }
        let Some(args) = let_expr(&e, N_LIST_CONS.get(), 3) else {
            return Ok(None);
        };
        let Some(a) = f(m, &args[1])? else {
            return Ok(None);
        };
        r.push(a);
        e = args[2].clone();
    }
    Ok(Some(r))
}

/// `getArrayLitOf? e f`: `getListLitOf?` of a `List.toArray` argument.
pub fn get_array_lit_of_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    f: &mut dyn FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Option<lean_obj::Obj>>,
) -> MetaResult<Option<Vec<lean_obj::Obj>>> {
    let e = m.instantiate_mvars(consume_mdata(e).clone());
    let Some(args) = let_expr(&e, N_LIST_TO_ARRAY.get(), 2) else {
        return Ok(None);
    };
    get_list_lit_of_q(m, &args[1], f)
}

/// `getArrayLit? e`.
pub fn get_array_lit_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Vec<Expr>>> {
    let e = m.instantiate_mvars(consume_mdata(e).clone());
    let Some(args) = let_expr(&e, N_LIST_TO_ARRAY.get(), 2) else {
        return Ok(None);
    };
    get_list_lit_q(m, &args[1])
}

lean_obj::import! {
    /// `Float.ofNat` (`@[export lean_float_of_nat]`).
    fn float_of_nat(n: &Nat) -> f64 = "lean_float_of_nat";
    fn float_of_scientific(m: Nat, s: u8, e: Nat) -> f64 = "l_Float_ofScientific";
    /// `Float32.ofNat` (`@[export lean_float32_of_nat]`).
    fn float32_of_nat(n: &Nat) -> f32 = "lean_float32_of_nat";
    fn float32_of_scientific(m: Nat, s: u8, e: Nat) -> f32 = "l_Float32_ofScientific";
}

/// `getFloatLit?`/`getFloat32Lit?` (private): an `OfScientific.ofScientific` application whose
/// type reduces (whnfD) to `ty`, with a `Bool` literal sign and natural-number mantissa and
/// exponent, or an `OfNat` literal of `ty` (`match_expr` as a `do` element: matched after
/// `instantiateMVarsIfMVarApp`).
fn get_float_lit_q<F>(
    m: &mut MetaM<'_>,
    e: &Expr,
    ty: &Name,
    of_scientific: impl FnOnce(Nat, bool, Nat) -> F,
    of_nat: impl FnOnce(Nat) -> F,
) -> MetaResult<Option<F>> {
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, e);
    if let Some(args) = let_expr(&ei, N_OF_SCIENTIFIC.get(), 5) {
        let t = m.whnf_d(args[0].clone())?;
        if !crate::data::vocab::expr::is_const_of(&t, ty) {
            return Ok(None);
        }
        let Some(s) = get_bool_lit_q(&args[3]) else {
            return Ok(None);
        };
        let Some(mant) = get_nat_value_q(m, &args[2])? else {
            return Ok(None);
        };
        let Some(exp) = get_nat_value_q(m, &args[4])? else {
            return Ok(None);
        };
        return Ok(Some(of_scientific(mant, s, exp)));
    }
    Ok(get_of_nat_value_q(m, e, ty)?.map(|(n, _)| of_nat(n)))
}

crate::static_name! {
    N_RAT = "Rat";
    N_HDIV_HDIV = "HDiv.hDiv";
    N_INT8_INST_NEG = "Int8.instNeg";
    N_INT16_INST_NEG = "Int16.instNeg";
    N_INT32_INST_NEG = "Int32.instNeg";
    N_INT64_INST_NEG = "Int64.instNeg";
    N_INT8_INST_OF_NAT = "Int8.instOfNat";
    N_INT16_INST_OF_NAT = "Int16.instOfNat";
    N_INT32_INST_OF_NAT = "Int32.instOfNat";
    N_INT64_INST_OF_NAT = "Int64.instOfNat";
}

/// `(n : Rat)`: Rat's `NatCast` instance (the instance object is the function).
fn nat_to_rat(n: Nat) -> lean_types::init::data::rat::basic::Rat {
    let f = lean_obj::closure::Closure::from_obj(lean_obj::Value::into_obj(
        slean_init::lean_globals::init::data::rat::basic::INST_NAT_CAST
            .get()
            .clone(),
    ));
    lean_obj::Value::from_obj(f.apply1(n.into_obj()))
}

/// `getRatValue?.getRatValueNum? e`: an `OfNat` literal of `Rat`, or `Neg.neg` of one.
fn get_rat_value_num_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<lean_types::init::data::rat::basic::Rat>> {
    if let Some((n, _)) = get_of_nat_value_q(m, e, N_RAT.get())? {
        return Ok(Some(nat_to_rat(n)));
    }
    let Some(args) = let_expr_m(m, e, N_NEG_NEG.get(), 3) else {
        return Ok(None);
    };
    let Some((n, _)) = get_of_nat_value_q(m, &args[2], N_RAT.get())? else {
        return Ok(None);
    };
    Ok(Some(slean_init::arith::init::data::rat::basic::neg(
        nat_to_rat(n),
    )))
}

/// `getRatLit? e` (private): a non-negated `Rat` literal, an `OfScientific` or `OfNat`
/// application.
fn get_rat_lit_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<lean_types::init::data::rat::basic::Rat>> {
    get_float_lit_q(
        m,
        e,
        N_RAT.get(),
        |mant, s, exp| slean_init::arith::init::data::rat::basic::of_scientific(mant, s, &exp),
        nat_to_rat,
    )
}

/// `getRatValue? e`: a rational `OfNat` or `OfScientific` literal, optionally negated, or a
/// division of an optionally negated `OfNat` literal by an `OfNat` literal (`match_expr` as a
/// `do` element: matched after `instantiateMVarsIfMVarApp`).
pub fn get_rat_value_q(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<Option<lean_types::init::data::rat::basic::Rat>> {
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, e);
    if let Some(args) = let_expr(&ei, N_HDIV_HDIV.get(), 6) {
        let Some(n) = get_rat_value_num_q(m, &args[4])? else {
            return Ok(None);
        };
        let Some((d, _)) = get_of_nat_value_q(m, &args[5], N_RAT.get())? else {
            return Ok(None);
        };
        return Ok(Some(slean_init::arith::init::data::rat::basic::div(
            &n,
            nat_to_rat(d),
        )));
    }
    if let Some(args) = let_expr(&ei, N_NEG_NEG.get(), 3) {
        let Some(n) = get_rat_lit_q(m, &args[2])? else {
            return Ok(None);
        };
        return Ok(Some(slean_init::arith::init::data::rat::basic::neg(n)));
    }
    get_rat_lit_q(m, e)
}

/// `getSignedOfNatValue? e typeDeclName` (private): `i` for an `OfNat.ofNat` literal of the type
/// `typeDeclName`, or `Neg.neg` of one.
fn get_signed_of_nat_value_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    type_decl_name: &Name,
) -> MetaResult<Option<Int>> {
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, e);
    if let Some(args) = let_expr(&ei, N_NEG_NEG.get(), 3) {
        return Ok(
            get_of_nat_value_q(m, &args[2], type_decl_name)?.map(|(n, _)| Int::of_nat(&n).neg())
        );
    }
    Ok(get_of_nat_value_q(m, e, type_decl_name)?.map(|(n, _)| Int::of_nat(&n)))
}

/// `IntN.ofInt i`: `i` modulo `2^bits`, as a two's complement value.
fn int_of_int(i: &Int, bits: u32) -> i64 {
    // The low 64 bits of `i`'s two's complement, then the low `bits` sign-extended.
    let low = match i.to_small() {
        Some(v) => v as u64,
        None => {
            let (neg, mag) = i.parts().expect("a big integer");
            let m = mag.first().copied().unwrap_or(0);
            if neg { m.wrapping_neg() } else { m }
        }
    };
    let shift = 64 - bits;
    ((low << shift) as i64) >> shift
}

/// `getInt8Value? e`: `Int8.ofInt` of a signed `Int8` literal.
pub fn get_int8_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<i8>> {
    Ok(get_signed_of_nat_value_q(m, e, N_INT8.get())?.map(|i| int_of_int(&i, 8) as i8))
}

/// `getInt16Value? e`: `Int16.ofInt` of a signed `Int16` literal.
pub fn get_int16_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<i16>> {
    Ok(get_signed_of_nat_value_q(m, e, N_INT16.get())?.map(|i| int_of_int(&i, 16) as i16))
}

/// `getInt32Value? e`: `Int32.ofInt` of a signed `Int32` literal.
pub fn get_int32_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<i32>> {
    Ok(get_signed_of_nat_value_q(m, e, N_INT32.get())?.map(|i| int_of_int(&i, 32) as i32))
}

/// `getInt64Value? e`: `Int64.ofInt` of a signed `Int64` literal.
pub fn get_int64_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<i64>> {
    Ok(get_signed_of_nat_value_q(m, e, N_INT64.get())?.map(|i| int_of_int(&i, 64)))
}

/// `toExpr (i : IntN)` (Lean/ToExpr.lean): `OfNat.ofNat` of `i` when nonnegative, else
/// `Neg.neg` of the literal of `-i`.
fn int_n_to_expr(ty: &Name, inst_neg: &Name, inst_of_nat: &Name, i: i64) -> Expr {
    let mk_nat = |n: u64| {
        let r = crate::data::vocab::expr::mk_raw_nat_lit(Nat::from_u64(n));
        let lvl0 = List::cons(Level::zero(), List::nil());
        mk_app_n_l(
            Expr::r#const(N_OF_NAT_OF_NAT.get().clone(), lvl0),
            &[cnst(ty), r.clone(), Expr::app(cnst(inst_of_nat), r)],
        )
    };
    if i >= 0 {
        mk_nat(i.unsigned_abs())
    } else {
        let lvl0 = List::cons(Level::zero(), List::nil());
        mk_app_n_l(
            Expr::r#const(N_NEG_NEG.get().clone(), lvl0),
            &[cnst(ty), cnst(inst_neg), mk_nat(i.unsigned_abs())],
        )
    }
}

fn mk_app_n_l(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `getFloatValue? e`: a `Float` literal, or `Neg.neg` of one.
pub fn get_float_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<f64>> {
    let lit = |m: &mut MetaM<'_>, e: &Expr| {
        get_float_lit_q(
            m,
            e,
            N_FLOAT.get(),
            |mant, s, exp| float_of_scientific(mant, s as u8, exp),
            |n| float_of_nat(&n),
        )
    };
    if let Some(v) = lit(m, e)? {
        return Ok(Some(v));
    }
    let Some(args) = let_expr_m(m, e, N_NEG_NEG.get(), 3) else {
        return Ok(None);
    };
    Ok(lit(m, &args[2])?.map(|v| -v))
}

/// `getFloat32Value? e`: a `Float32` literal, or `Neg.neg` of one.
pub fn get_float32_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<f32>> {
    let lit = |m: &mut MetaM<'_>, e: &Expr| {
        get_float_lit_q(
            m,
            e,
            N_FLOAT32.get(),
            |mant, s, exp| float32_of_scientific(mant, s as u8, exp),
            |n| float32_of_nat(&n),
        )
    };
    if let Some(v) = lit(m, e)? {
        return Ok(Some(v));
    }
    let Some(args) = let_expr_m(m, e, N_NEG_NEG.get(), 3) else {
        return Ok(None);
    };
    Ok(lit(m, &args[2])?.map(|v| -v))
}

/// `floatLitValuesEq? a b`: for two `Float` or two `Float32` literals, whether they denote the same
/// value, compared by bit pattern (as the `DecidableEq` instances do).
pub fn float_lit_values_eq_q(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<Option<bool>> {
    if let Some(x) = get_float_value_q(m, a)? {
        if let Some(y) = get_float_value_q(m, b)? {
            return Ok(Some(x.to_bits() == y.to_bits()));
        }
    }
    if let Some(x) = get_float32_value_q(m, a)? {
        if let Some(y) = get_float32_value_q(m, b)? {
            return Ok(Some(x.to_bits() == y.to_bits()));
        }
    }
    Ok(None)
}

/// `toExpr v` through a `ToExpr` instance object (its `toExpr` closure).
fn to_expr_via<T: lean_obj::Value>(inst: &lean_types::lean::to_expr::ToExpr<T>, v: T) -> Expr {
    use lean_types::lean::to_expr::ToExprApi as _;
    Expr::from_obj(lean_obj::closure::Closure::cast_ref(inst.to_expr()).apply1(v.into_obj()))
}

/// `normLitValue e`: a recognized literal (after instantiating `e`) rebuilt in its standard
/// encoding by its `ToExpr` instance; anything else, `Float`/`Float32` literals included, as is.
pub fn norm_lit_value(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    {
        let e = m.instantiate_mvars(e.clone());
        if let Some(n) = get_nat_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAT.get(),
                n,
            ));
        }
        if let Some(i) = get_int_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT.get(),
                i,
            ));
        }
        if let Some((n, v)) = get_fin_value_q(m, &e)? {
            let inst = crate::data::vocab::to_expr::instances::inst_to_expr_fin(n);
            return Ok(to_expr_via(
                &inst,
                lean_types::init::prelude::Fin::from_obj(v.into_obj()),
            ));
        }
        if let Some((n, v)) = get_bit_vec_value_q(m, &e)? {
            let inst = crate::data::vocab::to_expr::instances::inst_to_expr_bit_vec(n);
            return Ok(to_expr_via(
                &inst,
                lean_types::init::prelude::BitVec::from_obj(v.into_obj()),
            ));
        }
        if let Some(s) = get_string_value_q(&e) {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_STRING.get(),
                s,
            ));
        }
        if let Some(c) = get_char_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_CHAR.get(),
                lean_types::Boxed::new(c),
            ));
        }
        if let Some(n) = get_uint8_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT8.get(),
                lean_types::Boxed::new(n),
            ));
        }
        if let Some(n) = get_uint16_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT16.get(),
                lean_types::Boxed::new(n),
            ));
        }
        if let Some(n) = get_uint32_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT32.get(),
                lean_types::Boxed::new(n),
            ));
        }
        if let Some(n) = get_uint64_value_q(m, &e)? {
            return Ok(to_expr_via(
                crate::lean_globals::lean::to_expr::INST_TO_EXPR_U_INT64.get(),
                lean_types::Boxed::new(n),
            ));
        }
        if let Some(n) = get_int8_value_q(m, &e)? {
            return Ok(int_n_to_expr(
                N_INT8.get(),
                N_INT8_INST_NEG.get(),
                N_INT8_INST_OF_NAT.get(),
                n as i64,
            ));
        }
        if let Some(n) = get_int16_value_q(m, &e)? {
            return Ok(int_n_to_expr(
                N_INT16.get(),
                N_INT16_INST_NEG.get(),
                N_INT16_INST_OF_NAT.get(),
                n as i64,
            ));
        }
        if let Some(n) = get_int32_value_q(m, &e)? {
            return Ok(int_n_to_expr(
                N_INT32.get(),
                N_INT32_INST_NEG.get(),
                N_INT32_INST_OF_NAT.get(),
                n as i64,
            ));
        }
        if let Some(n) = get_int64_value_q(m, &e)? {
            return Ok(int_n_to_expr(
                N_INT64.get(),
                N_INT64_INST_NEG.get(),
                N_INT64_INST_OF_NAT.get(),
                n,
            ));
        }
        // `Float`/`Float32` literals are left untouched: no `ToExpr` instance, and their only
        // canonical form would be `Float.ofBits`.
        Ok(e)
    }
}

/// `isOfScientificLitArgs m s exp` (private): `s` a `Bool` literal, `m` and `exp` natural
/// literals.
fn is_of_scientific_lit_args(
    m: &mut MetaM<'_>,
    mant: &Expr,
    s: &Expr,
    exp: &Expr,
) -> MetaResult<bool> {
    let s = consume_mdata(s);
    if !(crate::data::vocab::expr::is_const_of(s, N_BOOL_TRUE.get())
        || crate::data::vocab::expr::is_const_of(s, N_BOOL_FALSE.get()))
    {
        return Ok(false);
    }
    Ok(is_nat_value(m, mant)? && is_nat_value(m, exp)?)
}

/// `isOfScientificLitValue type m s exp` (private): `OfScientific.ofScientific type _ m s exp` is a
/// `Rat`, `Float` or `Float32` literal.
fn is_of_scientific_lit_value(
    m: &mut MetaM<'_>,
    ty: &Expr,
    mant: &Expr,
    s: &Expr,
    exp: &Expr,
) -> MetaResult<bool> {
    let ty = m.whnf_d(ty.clone())?;
    if !(crate::data::vocab::expr::is_const_of(&ty, N_RAT.get())
        || crate::data::vocab::expr::is_const_of(&ty, N_FLOAT.get())
        || crate::data::vocab::expr::is_const_of(&ty, N_FLOAT32.get()))
    {
        return Ok(false);
    }
    is_of_scientific_lit_args(m, mant, s, exp)
}

/// The literal types whose every raw natural literal `OfNat.ofNat` application is a value
/// (`isOfNatLitValue`).
fn is_plain_lit_type(n: &Name) -> bool {
    [
        &N_NAT, &N_INT, &N_RAT, &N_FLOAT, &N_FLOAT32, &N_UINT8, &N_UINT16, &N_UINT32, &N_UINT64,
        &N_INT8, &N_INT16, &N_INT32, &N_INT64,
    ]
    .iter()
    .any(|c| c.get() == n)
}

/// `isOfNatLitValue type n` (private): `OfNat.ofNat type n _` is a literal value (`Fin n` for a
/// nonzero literal `n`, `BitVec w` for a literal `w`).
fn is_of_nat_lit_value(m: &mut MetaM<'_>, ty: &Expr, n: &Expr) -> MetaResult<bool> {
    if !crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(n)) {
        return Ok(false);
    }
    let ty = m.whnf_d(ty.clone())?;
    let ExprView::Const { decl_name, .. } = ty.get_app_fn().view() else {
        return Ok(false);
    };
    if is_plain_lit_type(decl_name) {
        Ok(true)
    } else if decl_name == N_FIN.get() {
        let a = m.whnf_d(crate::data::vocab::expr::app_arg_bang(&ty))?;
        is_non_zero_nat_value(m, &a)
    } else if decl_name == N_BIT_VEC.get() {
        let a = m.whnf_d(crate::data::vocab::expr::app_arg_bang(&ty))?;
        is_nat_value(m, &a)
    } else {
        Ok(false)
    }
}

/// `isNegLitValue a` (private): `Neg.neg _ _ a` is an `Int`, `Int8`–`Int64`, `Rat`, `Float` or
/// `Float32` literal.
fn is_neg_lit_value(m: &mut MetaM<'_>, a: &Expr) -> MetaResult<bool> {
    let ai = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, a);
    if let Some(args) = let_expr(&ai, N_OF_NAT_OF_NAT.get(), 3) {
        if !crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(&args[1])) {
            return Ok(false);
        }
        let ty = m.whnf_d(args[0].clone())?;
        let ExprView::Const { decl_name, .. } = ty.get_app_fn().view() else {
            return Ok(false);
        };
        return Ok([
            &N_INT, &N_RAT, &N_FLOAT, &N_FLOAT32, &N_INT8, &N_INT16, &N_INT32, &N_INT64,
        ]
        .iter()
        .any(|c| c.get() == decl_name));
    }
    if let Some(args) = let_expr(&ai, N_OF_SCIENTIFIC.get(), 5) {
        return is_of_scientific_lit_value(m, &args[0], &args[2], &args[3], &args[4]);
    }
    Ok(false)
}

/// `isRatDivLitValue a b` (private): `HDiv.hDiv _ _ _ _ a b` encodes a rational literal (`a`
/// optionally negated, both `OfNat` literals of `Rat`).
fn is_rat_div_lit_value(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
    let a = match let_expr(a, N_NEG_NEG.get(), 3) {
        Some(args) => args[2].clone(),
        None => a.clone(),
    };
    let is_rat_of_nat = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<bool> {
        let Some(args) = let_expr(e, N_OF_NAT_OF_NAT.get(), 3) else {
            return Ok(false);
        };
        if !crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(&args[1])) {
            return Ok(false);
        }
        let ty = m.whnf_d(args[0].clone())?;
        Ok(crate::data::vocab::expr::is_const_of(
            &ty.get_app_fn(),
            N_RAT.get(),
        ))
    };
    Ok(is_rat_of_nat(m, &a)? && is_rat_of_nat(m, b)?)
}

/// `isLitValue e`: whether `e` (instantiated) is a literal value, i.e. one of the `get*Value?`
/// recognizers returns `some _`, decided without computing the value.
pub fn is_lit_value(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<bool> {
    let e = m.instantiate_mvars(e.clone());
    if let ExprView::Lit { a0 } = e.view()
        && matches!(a0.view(), LiteralView::StrVal { .. })
    {
        return Ok(true);
    }
    if crate::data::vocab::expr::is_raw_nat_lit(consume_mdata(&e)) {
        return Ok(true);
    }
    let ei = crate::meta::offset::instantiate_mvars_if_mvar_app_ref(m, &e);
    if let Some(args) = let_expr(&ei, N_OF_NAT_OF_NAT.get(), 3) {
        return is_of_nat_lit_value(m, &args[0], &args[1]);
    }
    if let Some(args) = let_expr(&ei, N_NEG_NEG.get(), 3) {
        return is_neg_lit_value(m, &args[2]);
    }
    if let Some(args) = let_expr(&ei, N_CHAR_OF_NAT.get(), 1) {
        return is_nat_value(m, &args[0]);
    }
    if let Some(args) = let_expr(&ei, N_BIT_VEC_OF_NAT.get(), 2) {
        return Ok(is_nat_value(m, &args[0])? && is_nat_value(m, &args[1])?);
    }
    if let Some(args) = let_expr(&ei, N_BIT_VEC_OF_NAT_LT.get(), 3) {
        return Ok(is_nat_value(m, &args[0])? && is_nat_value(m, &args[1])?);
    }
    if let Some(args) = let_expr(&ei, N_OF_SCIENTIFIC.get(), 5) {
        return is_of_scientific_lit_value(m, &args[0], &args[2], &args[3], &args[4]);
    }
    if let Some(args) = let_expr(&ei, N_HDIV_HDIV.get(), 6) {
        return is_rat_div_lit_value(m, &args[4], &args[5]);
    }
    Ok(false)
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {

    /// A Lean `Expr → MetaM (Option α)` recognizer.
    fn lean_recognizer(
        f: lean_obj::Obj,
    ) -> impl FnMut(&mut MetaM<'_>, &Expr) -> MetaResult<Option<lean_obj::Obj>> {
        move |m, e| {
            let r = <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&f)
                .call(m, vec![lean_obj::Value::into_obj(e.clone())])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(lean_types::Option::<lean_obj::Obj>::from_obj(r)
                .get()
                .cloned())
        }
    }
    /// `getListLitOf? e f`.
    #[lean_obj::lean_export("Lean.Meta.getListLitOf?", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_list_lit_of_q(
        m: &mut MetaM<'_>,
        e: &Expr,
        f: lean_obj::Obj,
    ) -> R<lean_types::Option<LArray<lean_obj::Obj>>> {
        let r = super::get_list_lit_of_q(m, e, &mut lean_recognizer(f))?;
        Ok(lean_types::Option::from_option(r.map(LArray::from_vec)))
    }
    /// `getArrayLitOf? e f`.
    #[lean_obj::lean_export("Lean.Meta.getArrayLitOf?", erased = [0], boxed, red_arg(x1 borrowed, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn get_array_lit_of_q(
        m: &mut MetaM<'_>,
        e: &Expr,
        f: lean_obj::Obj,
    ) -> R<lean_types::Option<LArray<lean_obj::Obj>>> {
        let r = super::get_array_lit_of_q(m, e, &mut lean_recognizer(f))?;
        Ok(lean_types::Option::from_option(r.map(LArray::from_vec)))
    }

    /// `getRatValue? e`.
    #[lean_obj::lean_export("Lean.Meta.getRatValue?", boxed)]
    pub fn get_rat_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::init::data::rat::basic::Rat>> {
        Ok(lean_types::Option::from_option(super::get_rat_value_q(
            m, &e,
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.normLitValue", boxed)]
    pub fn norm_lit_value(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::norm_lit_value(m, &e)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.LitValues.0.Lean.Meta.getFloatLit?", boxed)]
    pub fn get_float_lit_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<f64>>> {
        let r = super::get_float_lit_q(
            m,
            &e,
            N_FLOAT.get(),
            |mant, s, exp| super::float_of_scientific(mant, s as u8, exp),
            |n| super::float_of_nat(&n),
        )?;
        Ok(lean_types::Option::from_option(
            r.map(lean_types::Boxed::new),
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LitValues.0.Lean.Meta.getFloat32Lit?", boxed)]
    pub fn get_float32_lit_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<f32>>> {
        let r = super::get_float_lit_q(
            m,
            &e,
            N_FLOAT32.get(),
            |mant, s, exp| super::float32_of_scientific(mant, s as u8, exp),
            |n| super::float32_of_nat(&n),
        )?;
        Ok(lean_types::Option::from_option(
            r.map(lean_types::Boxed::new),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getFloatValue?", boxed)]
    pub fn get_float_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<f64>>> {
        Ok(lean_types::Option::from_option(
            super::get_float_value_q(m, &e)?.map(lean_types::Boxed::new),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getFloat32Value?", boxed)]
    pub fn get_float32_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<f32>>> {
        Ok(lean_types::Option::from_option(
            super::get_float32_value_q(m, &e)?.map(lean_types::Boxed::new),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.isLitValue", boxed)]
    pub fn is_lit_value(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_lit_value(m, &e)
    }

    // The module's sweep.

    fn sigma(
        p: Option<(Nat, Nat)>,
    ) -> lean_types::Option<lean_types::init::core::Sigma<Nat, lean_obj::Obj>> {
        use lean_types::init::core::{Sigma, SigmaApi as _};
        // `Fin n` and `BitVec n` are represented by their value.
        lean_types::Option::from_option(p.map(|(n, v)| Sigma::mk(n, lean_obj::Value::into_obj(v))))
    }
    #[lean_obj::lean_export("Lean.Meta.getRawNatValue?", boxed)]
    pub fn get_raw_nat_value_q_e(e: &Expr) -> lean_types::Option<Nat> {
        opt(super::get_raw_nat_value_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.getStringValue?")]
    pub fn get_string_value_q_e(e: Expr) -> lean_types::Option<LString> {
        opt(super::get_string_value_q(&e))
    }
    #[lean_obj::lean_export("Lean.Meta.getByteArrayValue?")]
    pub fn get_byte_array_value_q_e(e: Expr) -> lean_types::Option<lean_types::ByteArray> {
        opt(super::get_byte_array_value_q(&e))
    }
    #[lean_obj::lean_export("Lean.Meta.getFinValue?", boxed)]
    pub fn get_fin_value_q_e(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::init::core::Sigma<Nat, lean_obj::Obj>>> {
        Ok(sigma(super::get_fin_value_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getBitVecValue?", boxed)]
    pub fn get_bit_vec_value_q_e(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::init::core::Sigma<Nat, lean_obj::Obj>>> {
        Ok(sigma(super::get_bit_vec_value_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getLitValueModulus?", boxed)]
    pub fn get_lit_value_modulus_q(m: &mut MetaM<'_>, alpha: Expr) -> R<lean_types::Option<Nat>> {
        Ok(opt(super::get_lit_value_modulus_q(m, &alpha)?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.LitValues.0.Lean.Meta.getBoolLit?", boxed)]
    pub fn get_bool_lit_q(e: &Expr) -> lean_types::Option<lean_types::Boxed<bool>> {
        opt(super::get_bool_lit_q(e).map(lean_types::Boxed::new))
    }
    #[lean_obj::lean_export("Lean.Meta.litToCtor", boxed)]
    pub fn lit_to_ctor(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::lit_to_ctor(m, e)
    }
    use super::*;
    use lean_obj::LArray;
    type R<T> = MetaResult<T>;
    fn opt<T: lean_obj::Value>(v: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(v)
    }

    pub fn get_raw_nat_value_q(e: &Expr) -> lean_types::Option<Nat> {
        opt(super::get_raw_nat_value_q(e))
    }
    #[lean_obj::lean_export("Lean.Meta.getOfNatValue?", boxed)]
    pub fn get_of_nat_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
        n: &Name,
    ) -> R<lean_types::Option<lean_types::Prod<Nat, Expr>>> {
        Ok(opt(
            super::get_of_nat_value_q(m, &e, n)?.map(|(a, b)| lean_types::Prod::new(a, b))
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getNatValue?", boxed)]
    pub fn get_nat_value_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<Nat>> {
        Ok(opt(super::get_nat_value_q(m, e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getIntValue?", boxed)]
    pub fn get_int_value_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Int>> {
        Ok(opt(super::get_int_value_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isNatValue", boxed)]
    pub fn is_nat_value(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        super::is_nat_value(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.isNonZeroNatValue", boxed)]
    pub fn is_non_zero_nat_value(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
        super::is_non_zero_nat_value(m, e)
    }
    #[lean_obj::lean_export("Lean.Meta.isIntValue", boxed)]
    pub fn is_int_value(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::is_int_value(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.getCharValue?", boxed)]
    pub fn get_char_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u32>>> {
        Ok(opt(
            super::get_char_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    pub fn get_string_value_q(e: &Expr) -> lean_types::Option<LString> {
        opt(super::get_string_value_q(e))
    }
    /// `getInt8Value? e` (`Int8` is represented by its `UInt8` bits).
    #[lean_obj::lean_export("Lean.Meta.getInt8Value?", boxed)]
    pub fn get_int8_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u8>>> {
        Ok(opt(
            super::get_int8_value_q(m, &e)?.map(|v| lean_types::Boxed::new(v as u8))
        ))
    }
    /// `getInt16Value? e` (`Int16` is represented by its `UInt16` bits).
    #[lean_obj::lean_export("Lean.Meta.getInt16Value?", boxed)]
    pub fn get_int16_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u16>>> {
        Ok(opt(
            super::get_int16_value_q(m, &e)?.map(|v| lean_types::Boxed::new(v as u16))
        ))
    }
    /// `getInt32Value? e` (`Int32` is represented by its `UInt32` bits).
    #[lean_obj::lean_export("Lean.Meta.getInt32Value?", boxed)]
    pub fn get_int32_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u32>>> {
        Ok(opt(
            super::get_int32_value_q(m, &e)?.map(|v| lean_types::Boxed::new(v as u32))
        ))
    }
    /// `getInt64Value? e` (`Int64` is represented by its `UInt64` bits).
    #[lean_obj::lean_export("Lean.Meta.getInt64Value?", boxed)]
    pub fn get_int64_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u64>>> {
        Ok(opt(
            super::get_int64_value_q(m, &e)?.map(|v| lean_types::Boxed::new(v as u64))
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.floatLitValuesEq?", boxed)]
    pub fn float_lit_values_eq_q(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<bool>>> {
        Ok(opt(
            super::float_lit_values_eq_q(m, &a, &b)?.map(lean_types::Boxed::new)
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getUInt8Value?", boxed)]
    pub fn get_uint8_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u8>>> {
        Ok(opt(
            super::get_uint8_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getUInt16Value?", boxed)]
    pub fn get_uint16_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u16>>> {
        Ok(opt(
            super::get_uint16_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getUInt32Value?", boxed)]
    pub fn get_uint32_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u32>>> {
        Ok(opt(
            super::get_uint32_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getUInt64Value?", boxed)]
    pub fn get_uint64_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u64>>> {
        Ok(opt(
            super::get_uint64_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getListLit?", boxed)]
    pub fn get_list_lit_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(opt(super::get_list_lit_q(m, e)?.map(LArray::from_vec)))
    }
    #[lean_obj::lean_export("Lean.Meta.getArrayLit?", boxed)]
    pub fn get_array_lit_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(opt(super::get_array_lit_q(m, e)?.map(LArray::from_vec)))
    }
}
