//! The literals a `match` tests by comparison (`isMatchValue`, `normLitValue` and `normMatchValue` of Lean
//! v4.37.0's `src/Lean/Meta/LitValues.lean` and `src/Lean/Meta/Match/Value.lean`; Copyright (c) 2021 Microsoft
//! Corporation, Apache 2.0), as the values they denote.

use crate::simp_arith::{from_expr, match_app_meta, raw_nat};
use crate::{ArenaCtx, Checker};
use num_bigint::{BigInt, BigUint};
use slean_kernel::R;
use slean_term::{ExprId, ExprView, NameId, StrId, Terms as _};

/// The value of a literal, with its type: two are equal where the normal forms `matchValueKey?` compares are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum MatchValue {
    Nat(BigUint),
    Int(BigInt),
    /// A `Fin n`: `n` and the value.
    Fin(BigUint, BigUint),
    /// A `BitVec w`: `w` and the value.
    BitVec(u32, BigUint),
    /// A `UInt8` to `UInt64`: its type and the value.
    UInt(NameId, BigUint),
    Char(u32),
    Str(StrId),
    /// A `Float`'s or `Float32`'s bits (`normMatchValue`).
    Float(super::FloatLit),
}

/// `matchValueKey? e`: the value of the literal `e`, none for any other term.
pub(super) fn match_value<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<MatchValue>> {
    let e = crate::inst(chk, e);
    // `getNatValue?`
    if let Some(n) = from_expr(chk, e)? {
        return Ok(Some(MatchValue::Nat(n)));
    }
    if let ExprView::Str(s) = chk.st.expr_view(e) {
        return Ok(Some(MatchValue::Str(s)));
    }
    if let Some(a) = match_app_meta(chk, e, "OfNat.ofNat", 3) {
        let n = crate::offset::consume_mdata(chk, a[1]);
        let Some(n) = raw_nat(chk, n) else {
            return Ok(None);
        };
        if let Some(v) = numeral(chk, a[0], n)? {
            return Ok(Some(v));
        }
    }
    // `getIntValue?` of a negated numeral.
    if let Some(a) = match_app_meta(chk, e, "Neg.neg", 3)
        && match_app_meta(chk, a[2], "OfNat.ofNat", 3).is_some()
        && let Some(MatchValue::Int(i)) = match_value(chk, a[2])?
    {
        return Ok(Some(MatchValue::Int(-i)));
    }
    // `getCharValue?`
    if let Some(a) = match_app_meta(chk, e, "Char.ofNat", 1) {
        return Ok(from_expr(chk, a[0])?.map(|n| {
            // `Char.ofNat`: `'A'` for a number that is no character's.
            let c = u32::try_from(&n).ok().and_then(char::from_u32);
            MatchValue::Char(c.unwrap_or('A') as u32)
        }));
    }
    // `getBitVecValue?`
    for (f, arity) in [("BitVec.ofNat", 2), ("BitVec.ofNatLT", 3)] {
        if let Some(a) = match_app_meta(chk, e, f, arity) {
            let (w, v) = (from_expr(chk, a[0])?, from_expr(chk, a[1])?);
            return Ok(w.zip(v).and_then(|(w, v)| bit_vec(&w, &v)));
        }
    }
    // `getFloatValue?`, `getFloat32Value?`
    Ok(super::float_lit(chk, e)?.map(MatchValue::Float))
}

/// `OfNat.ofNat ty n _`'s value, by the head of `whnfD ty`.
fn numeral<C: ArenaCtx>(chk: &mut Checker<'_, C>, ty: ExprId, n: BigUint) -> R<Option<MatchValue>> {
    let ty = crate::funinfo::default_whnf(chk, ty)?;
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(ty)) else {
        return Ok(None);
    };
    if c == C::static_name(chk, "Int") {
        return Ok(Some(MatchValue::Int(BigInt::from(n))));
    }
    for (name, bits) in [("UInt8", 8), ("UInt16", 16), ("UInt32", 32), ("UInt64", 64)] {
        if c == C::static_name(chk, name) {
            return Ok(Some(MatchValue::UInt(c, low_bits(&n, bits))));
        }
    }
    let fin = c == C::static_name(chk, "Fin");
    if !fin && c != C::static_name(chk, "BitVec") {
        return Ok(None);
    }
    let ExprView::App(_, size) = chk.st.expr_view(ty) else {
        return Ok(None);
    };
    let size = crate::funinfo::default_whnf(chk, size)?;
    let Some(size) = from_expr(chk, size)? else {
        return Ok(None);
    };
    if !fin {
        return Ok(bit_vec(&size, &n));
    }
    Ok((size != BigUint::ZERO).then(|| {
        let v = n % &size;
        MatchValue::Fin(size, v)
    }))
}

/// `BitVec.ofNat w v`, for a width `isSafeBitVecWidth` allows.
fn bit_vec(w: &BigUint, v: &BigUint) -> Option<MatchValue> {
    let w = u32::try_from(w).ok()?;
    Some(MatchValue::BitVec(w, low_bits(v, w)))
}

/// `v % 2 ^ bits`
fn low_bits(v: &BigUint, bits: u32) -> BigUint {
    if v.bits() <= u64::from(bits) {
        return v.clone();
    }
    v % (BigUint::from(1u32) << bits)
}
