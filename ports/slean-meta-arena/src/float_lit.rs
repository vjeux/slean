//! `isDefEqFloatLit` (Lean v4.37.0's `src/Lean/Meta/ExprDefEq.lean`) and the literals it reads
//! (`getFloatLit?`, `getFloat32Lit?`, `getFloatValue?`, `getFloat32Value?` and `floatLitValuesEq?`
//! of `src/Lean/Meta/LitValues.lean`; Copyright (c) 2024 Amazon.com, Inc. or its affiliates,
//! Apache 2.0): `Float` and `Float32` literals compared by value. Lazy delta reduction unfolds
//! Lean's float model on both sides in lockstep, which takes exponential time.

use crate::defeq::LB;
use crate::simp_arith::{consume_mdata, from_expr, match_app_meta, of_nat_value};
use crate::{ArenaCtx, Checker, Transparency};
use num_bigint::BigUint;
use slean_kernel::R;
use slean_term::{ExprId, ExprView, Terms as _};

/// The two float types: the name, and its values' sign bit.
#[derive(Clone, Copy)]
enum FloatTy {
    F64,
    F32,
}

impl FloatTy {
    fn name(self) -> &'static str {
        match self {
            FloatTy::F64 => "Float",
            FloatTy::F32 => "Float32",
        }
    }

    fn sign(self) -> u64 {
        match self {
            FloatTy::F64 => 1 << 63,
            FloatTy::F32 => 1 << 31,
        }
    }
}

/// `e.isConstOf dotted`.
fn is_const_of<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, dotted: &'static str) -> bool {
    match chk.st.expr_view(e) {
        ExprView::Const(c, _) => c == C::static_name(chk, dotted),
        _ => false,
    }
}

/// `isFloatLitCandidate e`: an `OfNat.ofNat`, `OfScientific.ofScientific` or `Neg.neg` application
/// at `Float` or `Float32`.
fn is_candidate<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> bool {
    let ExprView::App(mut f, mut ty) = chk.st.expr_view(e) else {
        return false;
    };
    while let ExprView::App(g, a) = chk.st.expr_view(f) {
        (f, ty) = (g, a);
    }
    // The type first: a constant at the first argument, almost never one of these two.
    (is_const_of(chk, ty, "Float") || is_const_of(chk, ty, "Float32"))
        && (is_const_of(chk, f, "OfNat.ofNat")
            || is_const_of(chk, f, "OfScientific.ofScientific")
            || is_const_of(chk, f, "Neg.neg"))
}

/// `getBoolLit? e`.
fn bool_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> Option<bool> {
    let e = consume_mdata(chk, e);
    if is_const_of(chk, e, "Bool.true") {
        return Some(true);
    }
    is_const_of(chk, e, "Bool.false").then_some(false)
}

/// `getFloatLit? e`/`getFloat32Lit? e`: the bits of an `OfScientific` or `OfNat` literal at `ty`.
fn float_lit<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, ty: FloatTy) -> R<Option<u64>> {
    if let Some(a) = match_app_meta(chk, e, "OfScientific.ofScientific", 5) {
        let t = crate::funinfo::default_whnf(chk, a[0])?;
        if !is_const_of(chk, t, ty.name()) {
            return Ok(None);
        }
        let Some(s) = bool_lit(chk, a[3]) else {
            return Ok(None);
        };
        let Some(m) = from_expr(chk, a[2])? else {
            return Ok(None);
        };
        let Some(exp) = from_expr(chk, a[4])? else {
            return Ok(None);
        };
        return Ok(Some(bits::<C>(&m, s, &exp, ty)));
    }
    // `Float.ofNat n` is `Float.ofScientific n false 0`.
    let n = of_nat_value(chk, e, ty.name())?;
    Ok(n.map(|(n, _)| bits::<C>(&n, false, &BigUint::ZERO, ty)))
}

/// The bits of `Float.ofScientific m s e` or `Float32.ofScientific m s e`.
fn bits<C: ArenaCtx>(m: &BigUint, s: bool, e: &BigUint, ty: FloatTy) -> u64 {
    match ty {
        FloatTy::F64 => C::float_of_scientific(m, s, e).to_bits(),
        FloatTy::F32 => u64::from(C::float32_of_scientific(m, s, e).to_bits()),
    }
}

/// `getFloatValue? e`/`getFloat32Value? e`: the bits of a literal at `ty`, or of `Neg.neg` of one.
fn float_value<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId, ty: FloatTy) -> R<Option<u64>> {
    if let Some(v) = float_lit(chk, e, ty)? {
        return Ok(Some(v));
    }
    let Some(a) = match_app_meta(chk, e, "Neg.neg", 3) else {
        return Ok(None);
    };
    Ok(float_lit(chk, a[2], ty)?.map(|v| v ^ ty.sign()))
}

/// `floatLitValuesEq? a b`: for two `Float` or two `Float32` literals, whether they denote the same
/// value, compared by bit pattern (as the `DecidableEq` instances do).
fn float_lit_values_eq<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    a: ExprId,
    b: ExprId,
) -> R<Option<bool>> {
    for ty in [FloatTy::F64, FloatTy::F32] {
        if let Some(x) = float_value(chk, a, ty)?
            && let Some(y) = float_value(chk, b, ty)?
        {
            return Ok(Some(x == y));
        }
    }
    Ok(None)
}

/// `isDefEqFloatLit s t`: literals of different values are not definitionally equal; those of one
/// value are at default transparency or above.
pub(crate) fn is_def_eq_float_lit<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    s: ExprId,
    t: ExprId,
) -> R<LB> {
    if !(is_candidate(chk, s) && is_candidate(chk, t)) {
        return Ok(LB::Undef);
    }
    Ok(match float_lit_values_eq(chk, s, t)? {
        None => LB::Undef,
        Some(false) => LB::False,
        Some(true) => match chk.ctx.config().transparency {
            Transparency::Default | Transparency::All => LB::True,
            _ => LB::Undef,
        },
    })
}
