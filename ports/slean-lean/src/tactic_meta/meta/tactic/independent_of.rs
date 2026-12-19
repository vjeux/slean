//! `Lean.Meta.Tactic.IndependentOf` (`Lean/Meta/Tactic/IndependentOf.lean`): whether assigning a
//! goal can change the assignability of other goals.

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util;
use lean_types::List;
use lean_types::expr_data::ExprDataApi;
use lean_types::lean::expr::MVarId;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::hash_set::HashSetExt;

/// `g.isIndependentOf L`: a conservative check that `g` is independent of the goals `L`
/// (assigning it cannot change whether they can be assigned).
pub fn is_independent_of(m: &mut MetaM<'_>, l: &[MVarId], g: &MVarId) -> MetaResult<bool> {
    m.with_mvar_context(g, |m| {
        let t = util::get_type(m, g)?;
        let t = m.instantiate_mvars(t);
        if t.has_expr_mvar() {
            // If the goal's type contains other metavariables, we conservatively say that `g`
            // is not independent.
            return Ok(false);
        }
        if calls::expr_is_prop(&m.infer_type(t)?) {
            // A propositional goal is independent of any other goals by proof irrelevance.
            return Ok(true);
        }
        if util::is_subsingleton(m, g)? {
            return Ok(true);
        }
        // Finally, whether `g` appears in the type of any of the goals `L`.
        for g2 in l {
            let deps =
                crate::meta::collect_mvars::exports::get_mvar_dependencies(m, g2.clone(), false)?;
            if deps.contains(g) {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.MVarId.isIndependentOf", boxed)]
    pub fn is_independent_of(m: &mut MetaM<'_>, l: List<MVarId>, g: MVarId) -> MetaResult<bool> {
        crate::tactic_meta::init_ports();
        let l: Vec<MVarId> = l.iter().cloned().collect();
        super::is_independent_of(m, &l, &g)
    }
}
