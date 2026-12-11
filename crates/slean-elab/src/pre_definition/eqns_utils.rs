//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/EqnsUtils.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `simpMatch?`, `simpIf?` and `tryContradiction`, helpers for proving equational
//! theorems. `tryURefl`, `deltaLHS`, `whnfAux` and `whnfReducibleLHS?` stay compiled for now.

use lean_obj::{HashEq, Nat, Value};
use lean_types::Option as LOption;
use lean_types::OptionApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::monad::MetaM;

type MetaResult<T> = Result<T, Exception>;

/// `instBEqMVarId.beq`: the names' equality.
fn mvar_id_beq(a: &MVarId, b: &MVarId) -> bool {
    use lean_types::lean::expr::MVarIdApi;
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
        a.name().as_obj(),
        b.name().as_obj(),
    )
}

/// `simpMatch? mvarId`: the goal after `Split.simpMatchTarget`, or none when it did nothing.
pub fn simp_match_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
    let mvar_id2 = lean_calls::lean::meta::tactic::split::simp_match_target(m, mvar_id.clone())?;
    Ok(if !mvar_id_beq(&mvar_id, &mvar_id2) {
        LOption::some(mvar_id2)
    } else {
        LOption::none()
    })
}

/// `simpIf? mvarId useNewSemantics`: the goal after `simpIfTarget` (with `decide`), or none when it
/// did nothing.
pub fn simp_if_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    use_new_semantics: bool,
) -> MetaResult<LOption<MVarId>> {
    let mvar_id2 = lean_calls::lean::meta::tactic::split_if::simp_if_target(
        m,
        mvar_id.clone(),
        true,
        use_new_semantics,
    )?;
    Ok(if !mvar_id_beq(&mvar_id, &mvar_id2) {
        LOption::some(mvar_id2)
    } else {
        LOption::none()
    })
}

/// `tryContradiction mvarId`: `contradictionCore` with disequality generation.
pub fn try_contradiction(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
    let config = Config::mk(true, true, Nat::from_u64(16), true);
    lean_calls::lean::meta::tactic::contradiction::contradiction_core(m, mvar_id, config)
}
