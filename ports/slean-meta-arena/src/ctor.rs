//! Constructor applications (Lean v4.36.0's `src/Lean/Meta/CtorRecognizer.lean`).

use crate::R;
use crate::simp_arith::{from_expr, match_app_meta, of_nat_value};
use crate::{ArenaCtx, Checker, inst};
use slean_base::name;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, NameId, Natural, Terms as _};

/// `constructorApp? e`'s constructor: `litToCtor` (Lean/Meta/LitValues.lean: a `Nat`, `Int` or
/// `Fin` literal is its constructor's application), then a constructor applied to all its
/// parameters and fields.
pub fn constructor_app<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<Option<NameId>> {
    let e = inst(chk, e);
    // `getNatValue?`
    if let Some(n) = from_expr(chk, e)? {
        let c = if n == Natural::ZERO {
            name!("Nat.zero")
        } else {
            name!("Nat.succ")
        };
        return Ok(Some(C::static_name(chk, c)));
    }
    // `getIntValue?`: `OfNat.ofNat` at `Int`, or `Neg.neg` of one.
    if of_nat_value(chk, e, name!("Int"))?.is_some() {
        return Ok(Some(C::static_name(chk, name!("Int.ofNat"))));
    }
    if let Some(a) = match_app_meta(chk, e, name!("Neg.neg"), 3)
        && let Some((n, _)) = of_nat_value(chk, a[2], name!("Int"))?
    {
        let c = if n == Natural::ZERO {
            name!("Int.ofNat")
        } else {
            name!("Int.negSucc")
        };
        return Ok(Some(C::static_name(chk, c)));
    }
    if fin_value(chk, e)?.is_some() {
        return Ok(Some(C::static_name(chk, name!("Fin.mk"))));
    }
    // (A string literal stays itself: `litToCtor` has no case for it.)
    let mut args = Vec::new();
    let h = chk.st.app_spine(e, &mut args);
    let ExprView::Const(k, _) = chk.st.expr_view(h) else {
        return Ok(None);
    };
    Ok(match chk.find_or_load_const(k).as_deref() {
        Some(ConstantInfo::Ctor(cv)) if (cv.num_params + cv.num_fields) as usize == args.len() => {
            Some(k)
        }
        _ => None,
    })
}

/// `getFinValue? e` (Lean/Meta/LitValues.lean): a `Fin n` numeral (`getOfNatValue? e ``Fin`)
/// whose bound's `whnfD` is a non-zero literal: the bound, and the value modulo it
/// (`Fin.ofNat`).
pub(crate) fn fin_value<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(Natural, Natural)>> {
    let Some((v, ty)) = of_nat_value(chk, e, name!("Fin"))? else {
        return Ok(None);
    };
    let ExprView::App(_, bound) = chk.st.expr_view(ty) else {
        return Ok(None);
    };
    let bound = crate::funinfo::default_whnf(chk, bound)?;
    let Some(n) = from_expr(chk, bound)?.filter(|n| *n != Natural::ZERO) else {
        return Ok(None);
    };
    let v = v % &n;
    Ok(Some((n, v)))
}
