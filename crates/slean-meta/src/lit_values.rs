//! Port of Lean v4.36.0's `src/Lean/Meta/LitValues.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the literal recognizers (`getNatValue?`, `getIntValue?`,
//! `getOfNatValue?`, `getCharValue?`, `getStringValue?`, `getUInt*Value?`, `getListLit?`,
//! `getArrayLit?`) the builtin simprocs call on every candidate. The `Rat`, `Fin`, `BitVec` and
//! float recognizers and `normLitValue`/`isLitValue`/`litToCtor` stay compiled.

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::{Int, Nat};
use lean_types::lean::expr::LiteralView;
use slean_core::rt::views::*;

slean_core::static_name! {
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
}

fn consume_mdata(e: &Expr) -> &Expr {
    crate::infer_type::consume_mdata(e)
}

/// `let_expr c a₁ … aₙ ← e` (`e.cleanupAnnotations`, then `e.isAppOfArity c n`): the arguments.
fn let_expr(e: &Expr, c: &Name, n: usize) -> Option<Vec<Expr>> {
    let e = lc::expr::cleanup_annotations(e.clone());
    if lc::expr::is_app_of_arity(&e, c, Nat::small(n)) {
        Some(e.get_app_args().to_vec())
    } else {
        None
    }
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
    let Some(args) = let_expr(e, N_OF_NAT_OF_NAT.get(), 3) else {
        return Ok(None);
    };
    let ty = m.whnf_d(args[0].clone())?;
    if !lc::expr::is_const_of(&ty.get_app_fn(), type_decl_name) {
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

/// `getIntValue? e`.
pub fn get_int_value_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Int>> {
    if let Some((n, _)) = get_of_nat_value_q(m, e, N_INT.get())? {
        return Ok(Some(Int::of_nat(&n)));
    }
    let Some(args) = let_expr(e, N_NEG_NEG.get(), 3) else {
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
    let Some(args) = let_expr(e, N_CHAR_OF_NAT.get(), 1) else {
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

/// `getArrayLit? e`.
pub fn get_array_lit_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Vec<Expr>>> {
    let e = m.instantiate_mvars(consume_mdata(e).clone());
    let Some(args) = let_expr(&e, N_LIST_TO_ARRAY.get(), 2) else {
        return Ok(None);
    };
    get_list_lit_q(m, &args[1])
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;
    use lean_obj::LArray;
    type R<T> = MetaResult<T>;
    fn opt<T: lean_obj::Value>(v: Option<T>) -> lean_types::Option<T> {
        lean_types::Option::from_option(v)
    }

    pub fn get_raw_nat_value_q(e: &Expr) -> lean_types::Option<Nat> {
        opt(super::get_raw_nat_value_q(e))
    }
    pub fn get_of_nat_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
        n: &Name,
    ) -> R<lean_types::Option<lean_types::Prod<Nat, Expr>>> {
        Ok(opt(
            super::get_of_nat_value_q(m, &e, n)?.map(|(a, b)| lean_types::Prod::new(a, b))
        ))
    }
    pub fn get_nat_value_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<Nat>> {
        Ok(opt(super::get_nat_value_q(m, e)?))
    }
    pub fn get_int_value_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Int>> {
        Ok(opt(super::get_int_value_q(m, &e)?))
    }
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
    pub fn get_uint8_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u8>>> {
        Ok(opt(
            super::get_uint8_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    pub fn get_uint16_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u16>>> {
        Ok(opt(
            super::get_uint16_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    pub fn get_uint32_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u32>>> {
        Ok(opt(
            super::get_uint32_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    pub fn get_uint64_value_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<lean_types::Boxed<u64>>> {
        Ok(opt(
            super::get_uint64_value_q(m, &e)?.map(lean_types::Boxed::new)
        ))
    }
    pub fn get_list_lit_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(opt(super::get_list_lit_q(m, e)?.map(LArray::from_vec)))
    }
    pub fn get_array_lit_q(m: &mut MetaM<'_>, e: &Expr) -> R<lean_types::Option<LArray<Expr>>> {
        Ok(opt(super::get_array_lit_q(m, e)?.map(LArray::from_vec)))
    }
}
