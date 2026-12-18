//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Epr.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the EPR theory solver of the CEGAR loop, model based
//! quantifier instantiation (MBQI) over the EPR problem's quantified facts.

use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CounterExample;
use lean_types::lean::meta::tactic::bv_decide::tactic_context::TacticContextApi;
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::CegarM;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
}

/// `Cegar.checkEpr cex`: with `epr` on, the quantified facts checked against the model (MBQI)
/// and the instances it finds queued as new, already normalized, hypotheses; whether any was.
pub fn check_epr(d: &mut CegarM<'_>, cex: &CounterExample) -> Res<bool> {
    let _ = cex;
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::bool_trace_result,
        |_, _| Ok(crate::core::rt::message::of_str("EPR MBQI")),
        |d| {
            let config = super::basic::get_tactic_context(d).config().clone();
            if !config.epr() {
                return Ok(false);
            }
            todo!("bv_decide's EPR mode (`epr := true`): MBQI, Prover/Cegar/Epr.lean")
        },
        true,
        "",
    )
}

/// `Cegar.checkEpr cex`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.checkEpr", boxed)]
pub fn entry_check_epr(d: &mut CegarM<'_>, cex: CounterExample) -> Res<bool> {
    check_epr(d, &cex)
}
