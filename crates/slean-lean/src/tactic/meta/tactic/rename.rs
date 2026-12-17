//! `Lean.Meta.Tactic.Rename` (`Lean/Meta/Tactic/Rename.lean`): renaming a hypothesis.

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{check_not_assigned, get_tag, get_type};
use lean_obj::{LArray, LeanStatic};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{ExprView, FVarId, MVarId};
use lean_types::lean::metavar_context::MetavarKind;

static NAME_RENAME: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_RENAME.set(crate::tactic::names::simple("rename"));
}

/// `mvarId.rename fvarId userNameNew`: the goal with `fvarId` shown as `userNameNew`.
pub fn rename(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    user_name_new: Name,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_RENAME.get())?;
        let lctx = calls::lctx_set_user_name(m.lctx().clone(), fvar_id, user_name_new);
        let insts = LArray::from_vec(m.local_instances().iter().cloned().collect());
        let ty = get_type(m, mvar_id)?;
        let tag = get_tag(m, mvar_id)?;
        let g =
            calls::mk_fresh_expr_mvar_at(m, lctx, insts, ty, MetavarKind::SyntheticOpaque, tag)?;
        calls::assign(m, mvar_id, g.clone());
        match g.view() {
            ExprView::Mvar { mvar_id } => Ok(mvar_id.clone()),
            _ => unreachable!("a fresh metavariable"),
        }
    })
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;
    #[allow(unused_imports)]
    use lean_types::prelude::*;

    #[lean_obj::lean_export("Lean.MVarId.rename", boxed)]
    pub fn rename(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        user_name_new: Name,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::rename(m, &mvar_id, &fvar_id, user_name_new)
    }
}
