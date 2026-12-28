//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/SearchM.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): cutsat's model search monad (`SearchM`: the
//! search kind and the decision stack over `GoalM`), for a program that searches by itself; what each of its functions does of the goal's
//! is what slean's own search ([`super::search`]) does.

use super::util::{get, modify};
use crate::grind::handles::{Res, config};
use lean_obj::Nat;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::FVarId;
use lean_types::lean::meta::tactic::grind::arith::cutsat::search_m::Case;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::{GoalM, SearchM};
use lean_types::prelude::*;

/// `Search.Kind.rat` (constructor 0); `int` is 1.
pub const KIND_RAT: u8 = 0;

pub type FVarIdSet = TreeSet<FVarId>;
pub type Cases = PersistentArray<Case>;

/// The goal under a `SearchM` handle.
pub fn goal<'b, 'a>(m: &'b mut SearchM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut().inner_mut()
}

/// `isApprox`: rational assignments allowed.
pub fn is_approx(m: &mut SearchM<'_>) -> Res<bool> {
    Ok(m.val() == KIND_RAT)
}

/// Whether `steps` more than those of the searches before are too many.
pub(super) fn is_past_max_steps(g: &mut GoalM<'_>, steps: &Nat) -> Res<bool> {
    let total = get(g)?.steps().add(steps);
    Ok(total > *config(g).lia_steps())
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
