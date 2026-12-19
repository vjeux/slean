//! `Lean.Meta.Tactic.Delta` (`Lean/Meta/Tactic/Delta.lean`): `MVarId.deltaTarget` and
//! `MVarId.deltaLocalDecl`.
//! `delta?` and `deltaExpand` (a `Core.transform`) too.

use crate::meta::basic::{LocalDeclExt, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::names;
use crate::meta::meta_tactic::replace::{change, change_local_decl};
use crate::meta::tactic_util::{check_not_assigned, get_type};
use lean_obj::{LeanStatic, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_DELTA: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_DELTA.set(names::simple("delta"));
}

/// `delta? e p allowOpaque`: `e`'s head constant unfolded (its arguments beta-reduced, with
/// zeta) when it satisfies `p`, has a value and gets all its universe levels.
pub fn delta_q(
    m: &mut lean_types::monad::CoreM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
    allow_opaque: bool,
) -> crate::core::rt::CoreResult<Option<Expr>> {
    use crate::core::rt::core_m::CoreOps;
    use crate::core::rt::views::ExprExt;
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::expr::ExprView;
    let f = e.get_app_fn();
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(None);
    };
    let env = m.env();
    let Some(info) = crate::env::environment::find_q(env, decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let cval = crate::data::vocab::declaration::to_constant_val(&info);
    if p(cval.name())
        && crate::data::vocab::declaration::has_value(&info, allow_opaque)
        && cval.level_params().iter().count() == us.iter().count()
    {
        let fv = crate::env::core_m_ops::instantiate_value_level_params(
            m,
            &info,
            us.clone(),
            allow_opaque,
        )?;
        let rev_args = crate::data::vocab::expr::get_app_rev_args(e.clone());
        Ok(Some(crate::data::vocab::expr2::beta_rev(
            fv, &rev_args, true, false,
        )))
    } else {
        Ok(None)
    }
}

/// `deltaExpand e p allowOpaque`: every subterm `delta?` unfolds, unfolded (and visited again).
pub fn delta_expand(
    m: &mut lean_types::monad::CoreM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
    allow_opaque: bool,
) -> crate::core::rt::CoreResult<Expr> {
    use crate::meta::transform::Step;
    let mut pre =
        |m: &mut lean_types::monad::CoreM<'_>, e: &Expr| -> crate::core::rt::CoreResult<Step> {
            Ok(match delta_q(m, e, p, allow_opaque)? {
                Some(e2) => Step::Visit(e2),
                None => Step::Continue(None),
            })
        };
    let mut post = crate::meta::transform::core_done;
    crate::meta::transform::core_transform(m, e, &mut pre, &mut post)
}

/// A Lean closure `Name → Bool` as a Rust predicate.
fn name_pred(p: &Obj) -> impl Fn(&Name) -> bool + '_ {
    move |n: &Name| {
        use lean_obj::Value;
        let c = lean_obj::closure::Closure::from_obj(p.clone());
        c.apply1(n.clone().into_obj()).unbox() == Some(1)
    }
}

/// `mvarId.deltaTarget p`: the target delta-expanded at the constants satisfying `p` (a Lean
/// closure `Name → Bool`).
pub fn delta_target(m: &mut MetaM<'_>, mvar_id: &MVarId, p: &Obj) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_DELTA.get())?;
        let ty = get_type(m, mvar_id)?;
        let t2 = delta_expand(m.inner_mut(), &ty, &name_pred(p), false)?;
        change(m, mvar_id, t2, false)
    })
}

/// `mvarId.deltaLocalDecl fvarId p`.
pub fn delta_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    p: &Obj,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_DELTA.get())?;
        let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
        let t2 = delta_expand(m.inner_mut(), &ty, &name_pred(p), false)?;
        change_local_decl(m, mvar_id, fvar_id, t2, false)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.deltaTarget", boxed)]
    pub fn delta_target(m: &mut MetaM<'_>, mvar_id: MVarId, p: Obj) -> MetaResult<MVarId> {
        super::delta_target(m, &mvar_id, &p)
    }

    #[lean_obj::lean_export("Lean.MVarId.deltaLocalDecl", boxed)]
    pub fn delta_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        p: Obj,
    ) -> MetaResult<MVarId> {
        super::delta_local_decl(m, &mvar_id, &fvar_id, &p)
    }

    #[lean_obj::lean_export("Lean.Meta.delta?", boxed)]
    pub fn delta_q(
        m: &mut lean_types::monad::CoreM<'_>,
        e: Expr,
        p: Obj,
        allow_opaque: bool,
    ) -> crate::core::rt::CoreResult<lean_types::Option<Expr>> {
        super::delta_q(m, &e, &name_pred(&p), allow_opaque).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.deltaExpand", boxed)]
    pub fn delta_expand(
        m: &mut lean_types::monad::CoreM<'_>,
        e: Expr,
        p: Obj,
        allow_opaque: bool,
    ) -> crate::core::rt::CoreResult<Expr> {
        super::delta_expand(m, &e, &name_pred(&p), allow_opaque)
    }
}
