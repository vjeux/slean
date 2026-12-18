//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Lemmas.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the queue of new CEGAR lemmas drained, preprocessed
//! (unless already normalized) and added to the bitvector abstraction.

use lean_obj::{LArray, LString};
use lean_types::lean::exception::Exception;

use crate::core::rt::message::{MessageData, of_str};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::PreProcessStateApi;
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHyp, CegarHypApi, StateApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::lemmas::ProcessHypResult;
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{LemmaStateApi, SatAtBVLogical};
use lean_types::monad::CegarM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    TRUE = "True",
}

/// `Cegar.processNewHyps`: the queued lemmas preprocessed (with the caches of earlier rounds)
/// and reflected into the abstraction; `solved` when the preprocessing closes the goal.
pub fn process_new_hyps(d: &mut CegarM<'_>) -> Res<ProcessHypResult> {
    crate::core::rt::trace::with_trace_node(
        d,
        META_TACTIC_BV.get(),
        crate::core::rt::trace::default_trace_result,
        |_, _| Ok(of_str("Processing new lemmas")),
        process_new_hyps_body,
        true,
        "",
    )
}

fn process_new_hyps_body(d: &mut CegarM<'_>) -> Res<ProcessHypResult> {
    use crate::core::rt::trace::MetaStack;
    let hyp_queue = super::basic::drain_new_hyps(d);
    if hyp_queue.is_empty() {
        return Ok(ProcessHypResult::None);
    }
    // Already normalized hypotheses skip the preprocessor; the others run through it.
    let (normalized, unnormalized): (Vec<CegarHyp>, Vec<CegarHyp>) =
        hyp_queue.iter().cloned().partition(|h| h.is_normalized());
    let mut hyps: Vec<Hyp> = normalized.iter().map(|h| h.hyp().clone()).collect();
    if !unnormalized.is_empty() {
        let unnormalized: LArray<Hyp> =
            LArray::from_vec(unnormalized.iter().map(|h| h.hyp().clone()).collect());
        let (solved, new_hyps) = super::basic::lift_pre_process_m(d, |p| {
            let solved = crate::sym::bv_decide::normalize::bv_normalize(p, Some(unnormalized))?;
            let new_hyps = p.with_state(|s| s.hypotheses().clone());
            Ok((solved, new_hyps))
        })?;
        if solved {
            return Ok(ProcessHypResult::Solved);
        }
        hyps.extend(new_hyps.iter().cloned());
    }
    let mut sats: Vec<SatAtBVLogical> = Vec::new();
    for hyp in hyps.iter() {
        crate::env::core_m_ops::check_system(
            d.meta_m_mut().inner_mut(),
            LString::new("bv_decide"),
        )?;
        if crate::data::vocab::expr::is_const_of(hyp.r#type(), TRUE.get()) {
            continue;
        }
        let l = d.inner_mut();
        // `LemmaM.resetLemmas`
        l.state().update(|s| s.with_lemmas(LArray::new()));
        match crate::sym::bv_decide::reflect::reify::entry_sat_of(l, hyp.clone())?
            .get()
            .cloned()
        {
            Some(reflected) => {
                // `LemmaM.getLemmas`
                let lemmas = l.with_state(|s| s.lemmas().clone());
                sats.extend(lemmas.iter().cloned());
                sats.push(reflected);
            }
            None => {
                let msg = MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(LString::new(
                        "Failed to reify CEGAR lemma ",
                    )),
                    crate::data::vocab::message_format::of_expr_port(hyp.r#type().clone()),
                );
                return crate::meta::imports::throw_error_meta(d.meta_m_mut(), msg);
            }
        }
    }
    if sats.is_empty() {
        return Ok(ProcessHypResult::None);
    }
    let mut sat = d.with_state(|s| s.sat_expr().clone());
    for s in sats {
        sat = crate::sym::bv_decide::reflect::reify::entry_sat_and(
            d.inner_mut().inner_mut(),
            sat,
            s,
        )?;
    }
    d.state().update(|s| s.with_sat_expr(sat));
    Ok(ProcessHypResult::NewHyps)
}

/// `Cegar.processNewHyps`.
#[lean_obj::lean_export("Lean.Meta.Tactic.BVDecide.Cegar.processNewHyps", boxed, ret_repr = u8)]
pub fn entry_process_new_hyps(d: &mut CegarM<'_>) -> Res<ProcessHypResult> {
    process_new_hyps(d)
}
