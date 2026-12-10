//! Port of `tryURefl` from Lean v4.36.0's `src/Lean/Elab/PreDefinition/EqUnfold.lean` (Copyright
//! Lean FRO, Apache 2.0). `getConstUnfoldEqnFor?` (a `realizeConst` action) stays compiled.

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::monad::MetaM;
use slean_core::rt::CoreOps;

/// `tryURefl mvarId`: whether `rfl`, with smart unfolding off, closes the goal.
pub fn try_u_refl(m: &mut MetaM<'_>, mvar_id: MVarId) -> Result<bool, Exception> {
    let f = |o: lean_types::lean::data::options::Options| {
        lean_calls::lean::data::options::set_bool(
            o,
            crate::options::name_of(&["smartUnfolding"]),
            false,
        )
    };
    let ctx = m
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    m.with_inner(
        |core| core.rebind(&ctx),
        |m| match lean_calls::lean::meta::tactic::refl::refl(m, mvar_id, true) {
            Ok(_) => Ok(true),
            Err(ex) if !slean_core::rt::trace::is_uncatchable(&ex) => Ok(false),
            Err(ex) => Err(ex),
        },
    )
}
