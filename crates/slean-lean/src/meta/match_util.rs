//! Port of Lean v4.36.0's `src/Lean/Meta/MatchUtil.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: recognizers that retry after `whnf` (`matchEq?`,
//! `matchNot?`, `matchNe?`, …). `testHelper` and `matchHelper?` are inlined.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_types::lean::declaration::ConstructorVal;

type R<T> = MetaResult<T>;
type Triple = (Expr, Expr, Expr);

/// `matchHelper? e p?`.
fn match_helper<T>(
    m: &mut MetaM<'_>,
    e: &Expr,
    mut p: impl FnMut(&mut MetaM<'_>, &Expr) -> R<Option<T>>,
) -> R<Option<T>> {
    match p(m, e)? {
        None => {
            let e = m.whnf(e.clone())?;
            p(m, &e)
        }
        s => Ok(s),
    }
}

fn eq_q(e: &Expr) -> Option<Triple> {
    crate::data::util::recognizers::eq_q(e).get().map(|p| {
        (
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().clone(),
        )
    })
}

fn ne_q(e: &Expr) -> Option<Triple> {
    crate::data::util::recognizers::ne_q(e).get().map(|p| {
        (
            p.fst().clone(),
            p.snd().fst().clone(),
            p.snd().snd().clone(),
        )
    })
}

/// `matchEq? e`.
pub fn match_eq_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Triple>> {
    match_helper(m, e, |_, e| Ok(eq_q(e)))
}

/// `matchHEq? e`.
pub fn match_heq_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr, Expr, Expr)>> {
    match_helper(m, e, |_, e| {
        Ok(crate::data::util::recognizers::heq_q(e).get().map(|p| {
            (
                p.fst().clone(),
                p.snd().fst().clone(),
                p.snd().snd().fst().clone(),
                p.snd().snd().snd().clone(),
            )
        }))
    })
}

/// `matchEqHEq? e`.
pub fn match_eq_heq_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Triple>> {
    if let Some(r) = match_eq_q(m, e)? {
        return Ok(Some(r));
    }
    if let Some((a, lhs, b, rhs)) = match_heq_q(m, e)? {
        if m.is_def_eq(a.clone(), b)? {
            return Ok(Some((a, lhs, rhs)));
        }
        return Ok(None);
    }
    Ok(None)
}

/// `matchEqHEqLHS? e`.
pub fn match_eq_heq_lhs_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<(Expr, Expr)>> {
    if let Some((a, lhs, _)) = match_eq_q(m, e)? {
        return Ok(Some((a, lhs)));
    }
    if let Some((a, lhs, _, _)) = match_heq_q(m, e)? {
        return Ok(Some((a, lhs)));
    }
    Ok(None)
}

/// `matchFalse e` (`testHelper e fun e => return e.isFalse`).
pub fn match_false(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    if crate::data::vocab::expr2::is_false(e.clone()) {
        return Ok(true);
    }
    let e = m.whnf(e.clone())?;
    Ok(crate::data::vocab::expr2::is_false(e))
}

/// `matchNot? e`.
pub fn match_not_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Expr>> {
    match_helper(m, e, |m, e| {
        if let Some(a) = crate::data::util::recognizers::not_q(e).get() {
            return Ok(Some(a.clone()));
        }
        if let Some(p) = crate::data::util::recognizers::arrow_q(e).get() {
            let (a, b) = (p.fst().clone(), p.snd().clone());
            return Ok(if match_false(m, &b)? { Some(a) } else { None });
        }
        Ok(None)
    })
}

/// `matchNe? e`.
pub fn match_ne_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<Triple>> {
    match_helper(m, e, |m, e| {
        if let Some(r) = ne_q(e) {
            return Ok(Some(r));
        }
        if let Some(e) = match_not_q(m, e)? {
            return match_eq_q(m, &e);
        }
        Ok(None)
    })
}

/// `matchConstructorApp? e`.
pub fn match_constructor_app_q(m: &mut MetaM<'_>, e: &Expr) -> R<Option<ConstructorVal>> {
    match_helper(m, e, |m, e| {
        crate::meta::dec_level::is_constructor_app_q(m, e)
    })
}

/// The compiled entries.
pub mod exports {

    /// `testHelper e p`: `p e`, else `p (← whnf e)` (`p` a Lean `Expr → MetaM Bool`).
    #[lean_obj::lean_export("Lean.Meta.testHelper", boxed)]
    pub fn test_helper(m: &mut MetaM<'_>, e: Expr, p: lean_obj::Obj) -> MetaResult<bool> {
        let call = |m: &mut MetaM<'_>, e: Expr| -> MetaResult<bool> {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&p)
                .call(m, vec![lean_obj::Value::into_obj(e)])
                .map(|b| b.unbox() == Some(1))
                .map_err(lean_types::lean::exception::Exception::from_obj)
        };
        if call(m, e.clone())? {
            return Ok(true);
        }
        let e = m.whnf(e)?;
        call(m, e)
    }
    /// `matchHelper? e p?`: `p? e`, else `p? (← whnf e)` (`p?` a Lean `Expr → MetaM (Option α)`).
    #[lean_obj::lean_export("Lean.Meta.matchHelper?", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn match_helper_q(
        m: &mut MetaM<'_>,
        e: Expr,
        p: lean_obj::Obj,
    ) -> MetaResult<lean_types::Option<lean_obj::Obj>> {
        let call = |m: &mut MetaM<'_>, e: Expr| -> MetaResult<lean_types::Option<lean_obj::Obj>> {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&p)
                .call(m, vec![lean_obj::Value::into_obj(e)])
                .map(<lean_types::Option<lean_obj::Obj> as lean_obj::Value>::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        };
        let r = call(m, e.clone())?;
        if r.get().is_some() {
            return Ok(r);
        }
        let e = m.whnf(e)?;
        call(m, e)
    }
    use super::*;
    use lean_types::Prod;

    fn triple(t: Option<Triple>) -> lean_types::Option<Prod<Expr, Prod<Expr, Expr>>> {
        lean_types::Option::from_option(t.map(|(a, b, c)| Prod::new(a, Prod::new(b, c))))
    }

    #[lean_obj::lean_export("Lean.Meta.matchEq?", boxed)]
    pub fn match_eq_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Prod<Expr, Prod<Expr, Expr>>>> {
        Ok(triple(super::match_eq_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchHEq?", boxed)]
    pub fn match_heq_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Prod<Expr, Prod<Expr, Prod<Expr, Expr>>>>> {
        Ok(lean_types::Option::from_option(
            super::match_heq_q(m, &e)?
                .map(|(a, b, c, d)| Prod::new(a, Prod::new(b, Prod::new(c, d)))),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.matchEqHEq?", boxed)]
    pub fn match_eq_heq_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Prod<Expr, Prod<Expr, Expr>>>> {
        Ok(triple(super::match_eq_heq_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchEqHEqLHS?", boxed)]
    pub fn match_eq_heq_lhs_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Prod<Expr, Expr>>> {
        Ok(lean_types::Option::from_option(
            super::match_eq_heq_lhs_q(m, &e)?.map(|(a, b)| Prod::new(a, b)),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.matchFalse", boxed)]
    pub fn match_false(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::match_false(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.matchNot?", boxed)]
    pub fn match_not_q(m: &mut MetaM<'_>, e: Expr) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::match_not_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchNe?", boxed)]
    pub fn match_ne_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<Prod<Expr, Prod<Expr, Expr>>>> {
        Ok(triple(super::match_ne_q(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchConstructorApp?", boxed)]
    pub fn match_constructor_app_q(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> R<lean_types::Option<ConstructorVal>> {
        Ok(lean_types::Option::from_option(
            super::match_constructor_app_q(m, &e)?,
        ))
    }
}
