//! Port of Lean v4.36.0's `src/Lean/Elab/InfoTree/Types.lean` (Copyright Wojciech Nawrocki,
//! Leonardo de Moura and Sebastian Ullrich, Apache 2.0): the info-tree data types and the
//! `MonadInfoTree` class. The types are lean-types' views (`lean_types::lean::elab::info_tree::
//! types`); the class is [`InfoTreeM`], defined with its instances next to the functions of
//! `Lean/Elab/InfoTree/Main.lean` that use it.
//!
//! The module's compiled declarations stay compiled: `setInfoState` and the lifting instance
//! `instMonadInfoTreeOfMonadLift` are `[MonadInfoTree m]`-generic and build Lean closures (the
//! constant function `fun _ => s`, the lifted fields), which a port would have to build as compiled
//! Lean's own `pap`s for check mode to compare them (lean-calls has no `pap` items); the rest are
//! derived `Inhabited`/`Repr` instances and constructor eliminators.

pub use super::main::InfoTreeM;
use lean_types::lean::elab::info_tree::types::InfoState;

/// `setInfoState s := modifyInfoState fun _ => s`, for Rust callers over [`InfoTreeM`].
pub fn set_info_state<M: InfoTreeM>(m: &mut M, s: InfoState) {
    m.modify_info_state(|_| s)
}
