//! Port of `Lean.Compiler.LCNF.ScopeM` (`src/Lean/Compiler/LCNF/ScopeM.lean`, Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: the scope of the `fun` declaration being processed, an
//! `FVarIdSet` held by `ScopeM := StateRefT FVarIdSet CompilerM` (the `LcnfScopeM` handle).
//! `withBackTrackingScope` and `withNewScope` take their monad's instances and stay compiled; the
//! Rust passes over `ScopeM` have their own.

use lean_containers::tree_set::TreeSetExt;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::monad::LcnfScopeM;
use lean_types::prelude::*;
use std::cmp::Ordering;

type Res<T> = Result<T, Exception>;

/// `FVarIdSet`'s order: `Name.quickCmp` of the names.
fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    lean_containers::name::quick_cmp(a.name(), b.name())
}

/// `getScope`.
pub fn get_scope(m: &mut LcnfScopeM<'_>) -> Res<TreeSet<FVarId>> {
    Ok(m.with_state(|s| s.clone()))
}

/// `setScope newScope`.
pub fn set_scope(m: &mut LcnfScopeM<'_>, new_scope: TreeSet<FVarId>) -> Res<()> {
    m.state().update(|_| new_scope);
    Ok(())
}

/// `clearScope`: `setScope {}`.
pub fn clear_scope(m: &mut LcnfScopeM<'_>) -> Res<()> {
    set_scope(m, TreeSet::empty())
}

/// `isInScope fvarId`: whether `fvarId` was declared within the current `fun` declaration.
pub fn is_in_scope(m: &mut LcnfScopeM<'_>, fvar_id: &FVarId) -> Res<bool> {
    Ok(m.with_state(|s| s.contains(fvar_cmp, fvar_id)))
}

/// `addToScope fvarId`: `modify fun scope => scope.insert fvarId`.
pub fn add_to_scope(m: &mut LcnfScopeM<'_>, fvar_id: FVarId) -> Res<()> {
    m.state().update(|s| s.insert(fvar_cmp, fvar_id));
    Ok(())
}
