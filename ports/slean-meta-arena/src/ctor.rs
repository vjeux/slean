//! Constructor applications (Lean v4.36.0's `src/Lean/Meta/CtorRecognizer.lean`).

use crate::offset::{is_offset, mk_nat_add, mk_nat_lit};
use crate::simp_arith::{eager_refl_bool_true, from_expr, int_from_expr, of_nat_value};
use crate::terms::{mk_const, name};
use crate::{ArenaCtx, Checker, R, SpineArgs, inst};
use slean_base::name;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, LevelId, NameId, Natural, Terms as _, TermsMut as _};

/// `litToCtor e` (Lean/Meta/LitValues.lean): a `Nat`, `Int` or `Fin` literal as its constructor's application, any
/// other term as it is. (A string literal is one of these.)
fn lit_to_ctor<C: ArenaCtx>(chk: &mut Checker<'_, C>, e: ExprId) -> R<ExprId> {
    let e = inst(chk, e);
    let (c, n) = if let Some(n) = from_expr(chk, e)? {
        if n.is_zero() {
            return Ok(mk_const(chk, name!("Nat.zero"), &[]));
        }
        (name!("Nat.succ"), &n - &Natural::ONE)
    } else if let Some(i) = int_from_expr(chk, e)? {
        match i.is_below_zero() {
            true => (name!("Int.negSucc"), i.magnitude() - &Natural::ONE),
            false => (name!("Int.ofNat"), i.magnitude().clone()),
        }
    } else if let Some((n, i)) = fin_value(chk, e)? {
        let (n, i) = (mk_nat_lit(chk, &n), mk_nat_lit(chk, &i));
        let lt = mk_const(chk, name!("LT.lt"), &[LevelId::ZERO]);
        let (nat, inst) = (
            mk_const(chk, name!("Nat"), &[]),
            mk_const(chk, name!("instLTNat"), &[]),
        );
        let p = chk.st.mk_apps(lt, &[nat, inst, i, n]);
        let dec = mk_const(chk, name!("Nat.decLt"), &[]);
        let dec = chk.st.mk_apps(dec, &[i, n]);
        let refl = eager_refl_bool_true(chk);
        let h = mk_const(chk, name!("of_decide_eq_true"), &[]);
        let h = chk.st.mk_apps(h, &[p, dec, refl]);
        let c = mk_const(chk, name!("Fin.mk"), &[]);
        return Ok(chk.st.mk_apps(c, &[n, i, h]));
    } else {
        return Ok(e);
    };
    let (c, n) = (mk_const(chk, c, &[]), mk_nat_lit(chk, &n));
    Ok(chk.st.mk_app(c, n))
}

/// What `constructorApp?` says of a constructor.
#[derive(Clone, Copy, Debug)]
pub struct Ctor {
    /// Its name.
    pub name: NameId,
    /// Its number among those of its type.
    pub idx: u32,
    /// How many parameters it has.
    pub params: usize,
    /// How many fields.
    pub fields: usize,
}

/// `constructorApp? e`: the constructor that `e` is an application of, or the literal `e`, with all its parameters and
/// fields.
pub fn constructor_app<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(Ctor, SpineArgs)>> {
    let e = lit_to_ctor(chk, e)?;
    let ExprView::Const(c, _) = chk.st.expr_view(chk.st.app_head(e)) else {
        return Ok(None);
    };
    let Some(ctor) = ctor_info(chk, c) else {
        return Ok(None);
    };
    let args = chk.spine(e).1;
    Ok((ctor.params + ctor.fields == args.len()).then_some((ctor, args)))
}

/// The constant `c`, if it's a constructor.
fn ctor_info<C: ArenaCtx>(chk: &mut Checker<'_, C>, c: NameId) -> Option<Ctor> {
    match chk.find_or_load_const(c).as_deref() {
        Some(ConstantInfo::Ctor(v)) => Some(Ctor {
            name: c,
            idx: v.cidx,
            params: v.num_params as usize,
            fields: v.num_fields as usize,
        }),
        _ => None,
    }
}

/// `constructorApp'? e`: [`constructor_app`], of `e` reduced if need be. A term with an offset is `Nat.succ`'s; with an
/// offset of 0 (`0 + 0`) it's looked at like any other, since v4.37.0 (`src/Lean/Meta/CtorRecognizer.lean`).
pub(crate) fn constructor_app_whnf<C: ArenaCtx>(
    chk: &mut Checker<'_, C>,
    e: ExprId,
) -> R<Option<(Ctor, SpineArgs)>> {
    if let Some((e, k)) = is_offset(chk, e)?
        && !k.is_zero()
    {
        let k = &k - &Natural::ONE;
        let pred = match k.is_zero() {
            true => e,
            false => {
                let k = mk_nat_lit(chk, &k);
                mk_nat_add(chk, e, k)
            }
        };
        let succ = name(chk, name!("Nat.succ"));
        return Ok(ctor_info(chk, succ).map(|c| (c, [pred].into_iter().collect())));
    }
    if let Some(found) = constructor_app(chk, e)? {
        return Ok(Some(found));
    }
    // `try … catch _ => return none`
    let reduced = chk.whnf(e).and_then(|e| constructor_app(chk, e));
    match reduced {
        Err(e) if crate::caught(chk, &e) => Ok(None),
        r => r,
    }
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
