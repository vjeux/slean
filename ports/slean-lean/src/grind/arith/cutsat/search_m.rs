//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/SearchM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's model search monad (`SearchM`: the
//! search kind and the decision stack over `GoalM`), the reordering requests of the search, and
//! `FVarIdSet`'s `Name.quickCmp` order.
//!
//! Safe code over lean-types handles and lean-containers; entries from export!.

use super::util::{get, modify};
use crate::grind::handles::{Res, config, trace};
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::FVarId;
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::{
    Case, CaseApi, CaseKind, StateApi,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, SearchM};
use lean_types::prelude::*;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::{PersistentArrayExt, PersistentHashMapExt, TreeSetExt};

names! {
    CLS_SEARCH = "grind.debug.lia.search";
}

/// `Search.Kind.rat` (constructor 0); `int` is 1.
pub const KIND_RAT: u8 = 0;

pub type FVarIdSet = TreeSet<FVarId>;
pub type Cases = PersistentArray<Case>;

/// The goal under a `SearchM` handle.
pub fn goal<'b, 'a>(m: &'b mut SearchM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

/// `isApprox`: rational assignments allowed.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.isApprox",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn is_approx(m: &mut SearchM<'_>) -> Res<bool> {
    Ok(m.val() == KIND_RAT)
}

/// `setImprecise`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.setImprecise", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn set_imprecise(m: &mut SearchM<'_>) -> Res<()> {
    m.inner_mut().state().update(|s| s.with_precise(false));
    Ok(())
}

/// `checkMaxSteps`: one more step; whether the cumulative steps exceed `liaSteps`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.checkMaxSteps", boxed, red_arg(x1 borrowed, x2 borrowed, x4 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn check_max_steps(m: &mut SearchM<'_>) -> Res<bool> {
    m.inner_mut().state().update(|s| {
        let n = s.steps().add(&Nat::small(1));
        s.with_steps(n)
    });
    let local = m.inner_mut().with_state(|s| s.steps().clone());
    let g = goal(m);
    let total = get(g)?.steps().add(&local);
    Ok(total > *config(g).lia_steps())
}

/// `saveSteps`: the search's steps added to the cutsat state's.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.saveSteps", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn save_steps(m: &mut SearchM<'_>) -> Res<()> {
    let steps = m.inner_mut().with_state(|s| s.steps().clone());
    modify(goal(m), |s| {
        let n = s.steps().add(&steps);
        s.with_steps(n)
    });
    Ok(())
}

/// `requestReorder x`: a reordering of the variables requested before splitting on `x`, unless
/// the `liaReorders` budget is exhausted.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.requestReorder", boxed)]
pub fn request_reorder(m: &mut SearchM<'_>, x: &Nat) -> Res<bool> {
    let g = goal(m);
    if get(g)?.num_reorder_requests() >= config(g).lia_reorders() {
        return Ok(false);
    }
    let e = super::util::get_var(g, x)?;
    trace(g, CLS_SEARCH.get(), |_| {
        Ok(crate::m!(
            "reordering request for ",
            crate::grind::arith::util::quote_if_arith_term(e.clone())
        ))
    })?;
    m.inner_mut()
        .state()
        .update(|s| s.with_reorder_request_q(lean_types::Option::some(e)));
    Ok(true)
}

type Penalties = PersistentHashMap<ExprPtr, Nat>;

/// `saveReorderRequest`: the penalty of a pending reordering request recorded in the cutsat state
/// (after `resetDecisionStack`, which rolls it back to the first case split); whether there was
/// one.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.saveReorderRequest", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn save_reorder_request(m: &mut SearchM<'_>) -> Res<bool> {
    let Some(e) = m
        .inner_mut()
        .with_state(|s| s.reorder_request_q().get().cloned())
    else {
        return Ok(false);
    };
    let key = ExprPtr::mk(e);
    modify(goal(m), |s| {
        let ps = Penalties::from_obj(s.penalties().clone());
        let n = ps.find(&key).cloned().unwrap_or_else(|| Nat::small(0));
        let ps = ps.insert(key, n.add(&Nat::small(1)));
        let k = s.num_reorder_requests().add(&Nat::small(1));
        s.with_penalties(ps.into_obj()).with_num_reorder_requests(k)
    });
    Ok(true)
}

/// `mkCase kind`: a decision variable for the case split, with a snapshot of the cutsat state.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.mkCase", boxed)]
pub fn mk_case(m: &mut SearchM<'_>, kind: CaseKind) -> Res<FVarId> {
    let g = goal(m);
    let fvar_id = crate::meta::basic::MetaOps::mk_fresh_fvar_id(crate::grind::handles::meta(g));
    let saved = get(g)?;
    let (f, f2) = (fvar_id.clone(), fvar_id.clone());
    // In place: `cases` (field 0) and `decVars` (field 1) taken out of the exclusive state.
    m.inner_mut().state().update(move |s| {
        use crate::core::rt::fields::modify_field;
        let s = modify_field(s, 0, |s| s.cases(), |c| {
            Cases::from_obj(c).push(Case::mk(kind, f, saved)).into_obj()
        });
        modify_field(
            s,
            1,
            |s| lean_obj::Value::as_obj(s.dec_vars()),
            |d| {
                let d = <lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId> as lean_obj::Value>::from_obj(d);
                lean_obj::Value::into_obj(d.insert(fvar_cmp, f2))
            },
        )
    });
    modify(goal(m), |s| s.with_case_splits(true));
    Ok(fvar_id)
}
