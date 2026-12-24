//! Lean v4.36.0's `src/Lean/Meta/Offset.lean` (Copyright Microsoft Corporation, Apache 2.0) on Lean's objects: `evalNat`,
//! `isOffset?` and `matchesInstance`, which are `slean_meta_arena::offset`'s for both forms of a term, and what
//! `match_expr` does first in `MetaM`.

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::form::MetaObjects;
use crate::meta::imports::MetaResult;
use lean_obj::Nat;
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::form::MetaForm as _;

/// `instantiateMVarsIfMVarApp e`: what `let_expr … ← e` and a `match_expr e with` `do`
/// element (`meta := true`, the default) match on.
pub fn instantiate_mvars_if_mvar_app(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    instantiate_mvars_if_mvar_app_ref(m, e).into_owned()
}

/// [`instantiate_mvars_if_mvar_app`] borrowed when `e` is not a metavariable application (no new
/// reference on the common path).
pub fn instantiate_mvars_if_mvar_app_ref<'a>(
    m: &mut MetaM<'_>,
    e: &'a Expr,
) -> std::borrow::Cow<'a, Expr> {
    if e.get_app_fn().is_mvar() {
        std::borrow::Cow::Owned(m.instantiate_mvars(e.clone()))
    } else {
        std::borrow::Cow::Borrowed(e)
    }
}

/// `evalNat e`
pub fn eval_nat(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Nat>> {
    let mut kept = Kept::default();
    let f = &mut MetaObjects::new(&mut kept, m);
    let n = slean_meta_arena::offset::eval_nat(f, Term(e))?;
    Ok(n.map(|n| (&n).into()))
}

/// `isOffset? e`
pub fn is_offset_q(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<(Expr, Nat)>> {
    let mut kept = Kept::default();
    let f = &mut MetaObjects::new(&mut kept, m);
    let r = slean_meta_arena::offset::is_offset(f, Term(e))?;
    Ok(r.map(|(a, k)| (a.0.clone(), (&k).into())))
}

/// The compiled entries (signatures as the IR has them).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.evalNat", boxed)]
    pub fn eval_nat(m: &mut MetaM<'_>, e: Expr) -> MetaResult<lean_types::Option<Nat>> {
        Ok(lean_types::Option::from_option(super::eval_nat(m, &e)?))
    }
    #[lean_obj::lean_export("Lean.Meta.matchesInstance", boxed)]
    pub fn matches_instance(m: &mut MetaM<'_>, e: Expr, inst: Expr) -> MetaResult<bool> {
        let mut kept = Kept::default();
        MetaObjects::new(&mut kept, m).matches_instance(Term(&e), Term(&inst))
    }
}
