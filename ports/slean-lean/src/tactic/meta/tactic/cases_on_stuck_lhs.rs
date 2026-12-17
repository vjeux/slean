//! `Lean.Meta.Tactic.CasesOnStuckLHS` (`Lean/Meta/Tactic/CasesOnStuckLHS.lean`): `cases` on the
//! variable a stuck recursor application (`C.rec … x = rhs`) is waiting on.

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use lean_obj::Obj;
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

/// `casesOnStuckLHS.findFVar? e`: the variable the stuck projection or recursor application `e`
/// is waiting on.
fn find_fvar(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<FVarId>> {
    let f = e.get_app_fn();
    if let ExprView::Proj { r#struct, .. } = f.view() {
        let s = r#struct.clone();
        return find_fvar(m, &s);
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(None);
    };
    let decl_name = decl_name.clone();
    let args = e.get_app_args();
    let proj = crate::core::proj_fns::get_projection_fn_info_q(m.env().clone(), decl_name.clone())
        .get()
        .cloned();
    if let Some(info) = proj {
        let n = calls::nat_to_usize(info.num_params());
        return if n < args.len() {
            find_fvar(m, &args[n])
        } else {
            Ok(None)
        };
    }
    // `matchConstRec f (fun _ => return none) …` (MonadEnv's `matchConst`: `env.find?`).
    let Some(cinfo) = crate::env::environment::find_q(m.env().clone(), decl_name, false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ConstantInfoView::RecInfo { val } = cinfo.view() else {
        return Ok(None);
    };
    let major_idx = calls::nat_to_usize(&crate::data::vocab::declaration::get_major_idx(val));
    if major_idx >= args.len() {
        return Ok(None);
    }
    let major = crate::data::vocab::expr::consume_mdata(&args[major_idx]);
    match major.view() {
        ExprView::Fvar { fvar_id } => Ok(Some(fvar_id.clone())),
        _ => Ok(None),
    }
}

/// `casesOnStuckLHS mvarId`: `cases` on the variable the left-hand side of the goal's equation is
/// stuck on.
pub fn cases_on_stuck_lhs(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Vec<MVarId>> {
    let target = crate::tactic::meta::tactic::util::get_type(m, mvar_id)?;
    let lhs = crate::meta::match_util::exports::match_eq_heq_lhs_q(m, target)?;
    if let Some(p) = lhs.get() {
        // `some (α, lhs)`.
        let lhs = p.snd().clone();
        if let Some(fvar_id) = find_fvar(m, &lhs)? {
            // `MVarId.cases` through its export.
            let subgoals = crate::tactic::meta::tactic::cases::exports::mvar_cases(
                m,
                mvar_id.clone(),
                fvar_id,
                lean_obj::LArray::new(),
                false,
                lean_types::Option::none(),
            )?;
            return Ok(subgoals
                .iter()
                .map(|s| s.to_induction_subgoal().mvar_id().clone())
                .collect());
        }
    }
    throw_error(m, calls::string_to_message_data("'casesOnStuckLHS' failed"))
}

/// `casesOnStuckLHS? mvarId`.
pub fn cases_on_stuck_lhs_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
) -> MetaResult<Option<Vec<MVarId>>> {
    lean_obj::except::try_catch(
        m,
        |m| cases_on_stuck_lhs(m, mvar_id).map(Some),
        |_, _| Ok(None),
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.casesOnStuckLHS", boxed)]
    pub fn cases_on_stuck_lhs(
        m: &mut MetaM<'_>,
        g: MVarId,
    ) -> MetaResult<lean_obj::LArray<MVarId>> {
        crate::tactic::init_ports();
        super::cases_on_stuck_lhs(m, &g).map(lean_obj::LArray::from_vec)
    }

    #[lean_obj::lean_export("Lean.Meta.casesOnStuckLHS?", boxed)]
    pub fn cases_on_stuck_lhs_q(
        m: &mut MetaM<'_>,
        g: MVarId,
    ) -> MetaResult<lean_types::Option<lean_obj::LArray<MVarId>>> {
        crate::tactic::init_ports();
        Ok(match super::cases_on_stuck_lhs_q(m, &g)? {
            Some(v) => lean_types::Option::some(lean_obj::LArray::from_vec(v)),
            None => lean_types::Option::none(),
        })
    }

    #[allow(dead_code)]
    fn _obj(o: Obj) -> Obj {
        o
    }
}
