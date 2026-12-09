//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/TerminationHint.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): termination hint queries. `ensureNone`, `checkVars` and
//! the `[Monad m]`-generic `elabTerminationHints` stay compiled.

use lean_calls::lean::expr::get_num_head_lambdas;
use lean_obj::Nat;
use lean_types::OptionApi;
use lean_types::lean::elab::pre_definition::termination_hint::{
    PartialFixpointType, TerminationHints, TerminationHintsApi,
};
use lean_types::lean::expr::Expr;

/// `isInductiveFixpoint p`.
pub fn is_inductive_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::InductiveFixpoint
}

/// `isCoinductiveFixpoint p`.
pub fn is_coinductive_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::CoinductiveFixpoint
}

/// `isPartialFixpoint p`.
pub fn is_partial_fixpoint(p: PartialFixpointType) -> bool {
    p == PartialFixpointType::PartialFixpoint
}

/// `isLatticeTheoretic p`: an inductive or coinductive fixpoint.
pub fn is_lattice_theoretic(p: PartialFixpointType) -> bool {
    is_inductive_fixpoint(p) || is_coinductive_fixpoint(p)
}

/// `TerminationHints.isNotNone hints`: whether any hint is given.
pub fn termination_hints_is_not_none(hints: &TerminationHints) -> bool {
    hints.termination_by_q_q().get().is_some()
        || hints.termination_by_q().get().is_some()
        || hints.decreasing_by_q().get().is_some()
        || hints.partial_fixpoint_q().get().is_some()
}

/// `TerminationHints.rememberExtraParams headerParams hints value`: the number of parameters
/// past the header (`value`'s head lambdas beyond `headerParams`, truncated at 0).
pub fn termination_hints_remember_extra_params(
    header_params: &Nat,
    hints: TerminationHints,
    value: &Expr,
) -> TerminationHints {
    let extra = get_num_head_lambdas(value).sub(header_params);
    hints.with_extra_params(extra)
}
