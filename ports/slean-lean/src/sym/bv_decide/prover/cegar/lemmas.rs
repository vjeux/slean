//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/BVDecide/Prover/Cegar/Lemmas.lean` (Copyright
//! (c) 2026 Lean FRO, LLC, Apache 2.0): the queue of new CEGAR lemmas drained, preprocessed and
//! added to the bitvector abstraction.

use lean_obj::{LArray, LString};
use lean_types::lean::exception::Exception;

use crate::core::rt::message::{MessageData, of_str};
use lean_types::lean::meta::tactic::bv_decide::normalize::basic::{
    PreProcessContextApi, PreProcessStateApi, Target, TargetApi,
};
use lean_types::lean::meta::tactic::bv_decide::normalize::hyp::{Hyp, HypApi};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::{
    CegarHypApi, ContextApi, StateApi,
};
use lean_types::lean::meta::tactic::bv_decide::prover::cegar::lemmas::ProcessHypResult;
use lean_types::lean::meta::tactic::bv_decide::reflect::basic::{LemmaStateApi, SatAtBVLogical};
use lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfigApi;
use lean_types::monad::CegarM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    META_TACTIC_BV = "Meta.Tactic.bv",
    TRUE = "True",
}

lean_obj::import! {
    /// `CegarM.takePreProcessCaches`: the preprocessing caches, taken out of the state.
    fn take_pre_process_caches(d: &mut CegarM<'_>) -> Result<lean_types::lean::meta::tactic::grind::bv_decide::types::Caches, Exception> =
        "l_Lean_Meta_Tactic_BVDecide_CegarM_takePreProcessCaches"(d..14);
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
    use lean_obj::monad::{Layer, MonadHandle};
    let hyp_queue = super::basic::drain_new_hyps(d);
    if hyp_queue.is_empty() {
        return Ok(ProcessHypResult::None);
    }
    let target = Target::mvar_id_target(d.ctx().goal().clone());
    let ctx = crate::sym::bv_decide::normalize::basic::tactic_context_pre_process_context(
        &super::basic::get_tactic_context(d),
    );
    let cfg = ctx
        .config()
        .clone()
        .with_enums(false)
        .with_structures(false)
        .with_fixed_int(false)
        .with_short_circuit(false);
    let ctx = crate::sym::bv_decide::normalize::basic::pre_process_context_new(
        ctx.mode(),
        &cfg,
        Some(true),
    );
    let caches = take_pre_process_caches(d)?;
    let hyps: LArray<Hyp> = LArray::from_vec(hyp_queue.iter().map(|h| h.hyp().clone()).collect());
    let gm = d.inner_mut().inner_mut().inner_mut();
    let (solved, state) = Layer::run(
        &ctx,
        crate::sym::bv_decide::normalize::basic::initial_state(target),
        gm.reborrow(),
        |p| {
            let p = &mut p.reborrow();
            // `PreProcessM.setCaches caches`
            p.state().update(|s| s.with_caches(caches));
            crate::sym::bv_decide::normalize::bv_normalize(p, Some(hyps))
        },
    );
    if solved? {
        return Ok(ProcessHypResult::Solved);
    }
    super::basic::set_pre_process_caches(d, state.caches().clone());
    let mut sats: Vec<SatAtBVLogical> = Vec::new();
    for hyp in state.hypotheses().iter() {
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
