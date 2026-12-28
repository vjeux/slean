//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/SearchM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's model search monad (`SearchM`: the
//! search kind and the decision stack over `GoalM`), for a program that searches by itself; what each of its functions does of the goal's
//! is what slean's own search ([`super::search`]) does.

use super::util::{get, modify};
use crate::grind::handles::{Res, config};
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::FVarId;
use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::{
    Case, CaseApi, CaseKind, StateApi,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, SearchM};
use lean_types::prelude::*;
use slean_rt::containers::name::fvar_cmp;
use slean_rt::containers::{PersistentArrayExt, TreeSetExt};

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
    is_past_max_steps(goal(m), &local)
}

/// Whether `steps` more than those of the searches before are too many.
pub(super) fn is_past_max_steps(g: &mut GoalM<'_>, steps: &Nat) -> Res<bool> {
    let total = get(g)?.steps().add(steps);
    Ok(total > *config(g).lia_steps())
}

/// `saveSteps`: the search's steps added to the cutsat state's.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.saveSteps", boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn save_steps(m: &mut SearchM<'_>) -> Res<()> {
    let steps = m.inner_mut().with_state(|s| s.steps().clone());
    add_steps(goal(m), &steps);
    Ok(())
}

/// The steps of a search, added to those before.
pub(super) fn add_steps(g: &mut GoalM<'_>, steps: &Nat) {
    modify(g, |s| {
        let n = s.steps().add(steps);
        s.with_steps(n)
    });
}

/// The search has split.
pub(super) fn note_split(g: &mut GoalM<'_>) {
    modify(g, |s| s.with_case_splits(true));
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
    note_split(goal(m));
    Ok(fvar_id)
}
