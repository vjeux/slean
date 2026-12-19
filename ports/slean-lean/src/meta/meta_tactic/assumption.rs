//! `Lean.Meta.Tactic.Assumption` (`Lean/Meta/Tactic/Assumption.lean`): closing a goal with a
//! hypothesis.

use crate::meta::basic::{LocalDeclExt, MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::tactic_util::{check_not_assigned, get_type, throw_tactic_ex};
use lean_obj::LeanStatic;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, FVarId, MVarId};

static NAME_ASSUMPTION: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_ASSUMPTION.set(crate::meta::meta_tactic::names::simple("assumption"));
}

/// `findLocalDeclWithType? type`: the last hypothesis (not an implementation detail) whose type
/// is definitionally equal to `type` (`findDeclRevM?`: from the end of the context).
pub fn find_local_decl_with_type(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<FVarId>> {
    for decl in calls::lctx_decls(m.lctx()).iter().rev() {
        if decl.is_implementation_detail() {
            continue;
        }
        if m.is_def_eq(ty.clone(), decl.type_().clone())? {
            return Ok(Some(decl.fvar_id().clone()));
        }
    }
    Ok(None)
}

/// `mvarId.assumptionCore`: whether a hypothesis closed the goal.
pub fn assumption_core(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<bool> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_ASSUMPTION.get())?;
        let ty = get_type(m, mvar_id)?;
        match find_local_decl_with_type(m, &ty)? {
            None => Ok(false),
            Some(fvar_id) => {
                calls::assign(m, mvar_id, Expr::fvar(fvar_id));
                Ok(true)
            }
        }
    })
}

/// `mvarId.assumption`.
pub fn assumption(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<()> {
    if !assumption_core(m, mvar_id)? {
        return throw_tactic_ex(m, NAME_ASSUMPTION.get(), mvar_id, None);
    }
    Ok(())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.Meta.findLocalDeclWithType?", boxed)]
    pub fn find_local_decl_with_type_q(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<lean_types::Option<FVarId>> {
        Ok(match super::find_local_decl_with_type(m, &ty)? {
            Some(f) => lean_types::Option::some(f),
            None => lean_types::Option::none(),
        })
    }

    #[lean_obj::lean_export("Lean.MVarId.assumptionCore", boxed)]
    pub fn assumption_core(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        super::assumption_core(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.assumption", boxed)]
    pub fn assumption(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<()> {
        super::assumption(m, &mvar_id)
    }
}
