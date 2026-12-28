//! The functions of `grind`'s linear solver that a program calls by name with a constraint of its own, or in a monad of its own (Lean v4.36.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/`: `Den.lean`, `IneqCnstr.lean`, `LinearM.lean`, `Proof.lean`, `SearchM.lean` and `Util.lean`;
//! Copyright Amazon.com, Inc. or its affiliates, Apache 2.0). Each is the solver's own function, between Lean's constraint and the engine's,
//! which are one ([`Known`]). A program's `ProofM`, `SearchM` and `CollectDecVarsM` have their states as Lean has them.

use crate::grind::handles::Res;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::linear::proof::ContextApi;
use lean_types::monad::LinearProofM;

// ---- `SearchM` ----

// ---- `CollectDecVarsM` ----

// ---- `ProofM` ----

/// `getContext` (private)
pub fn get_context(m: &mut LinearProofM<'_>) -> Res<Expr> {
    Ok(m.ctx().ctx().clone())
}
