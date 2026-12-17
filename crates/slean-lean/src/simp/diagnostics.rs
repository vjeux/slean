//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Simp/Diagnostics.lean` (Copyright Microsoft
//! Corporation, Apache 2.0) on SAFETY.md's safe API: simp's `set_option diagnostics true`
//! report (used and tried theorems, tried congruence theorems, theorems with bad keys).

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _};
use lean_calls::lean as lc;
use lean_obj::{LArray, Nat, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::diagnostics::{DiagSummary, DiagSummaryApi as _};
use lean_types::lean::meta::tactic::simp::simp_theorems::{
    Origin, OriginView, SimpTheorem, SimpTheoremApi as _,
};
use lean_types::lean::meta::tactic::simp::types::{Diagnostics, DiagnosticsApi as _};

use crate::meta::diagnostics::{append_section, threshold, trace_msg};
use crate::meta::imports::MetaResult;

type R<T> = MetaResult<T>;

crate::static_name! {
    C_SIMP = "simp";
}

/// `originToKey thmId`.
fn origin_to_key(m: &mut MetaM<'_>, thm_id: &Origin) -> R<MessageData> {
    Ok(match thm_id.view() {
        OriginView::Decl { decl_name, .. } => {
            if crate::env::environment::contains(m.env(), decl_name.clone(), false) {
                m!(crate::data::vocab::message_format::of_const_name_port(
                    decl_name.clone(),
                    false
                ))
            } else {
                m!(
                    crate::data::vocab::message::message_of_name(decl_name.clone()),
                    " (builtin simproc)"
                )
            }
        }
        OriginView::Fvar { fvar_id } => m!(Expr::fvar(fvar_id.clone())),
        _ => crate::data::vocab::message::message_of_name(crate::simp::simp_theorems::origin_key(
            thm_id,
        )),
    })
}

/// `collectAboveThreshold counters threshold (fun _ => true) (· < ·)` on `Origin`s, compiled:
/// distinct origins can share a key, so the tie order is `qsort`'s.
fn collect_above_threshold(counters: &lean_obj::Obj, threshold: Nat) -> Vec<(Origin, Nat)> {
    use lean_obj::closure::Closure;
    let p = Closure::from_fn(1, |_| lean_obj::Obj::boxed(1));
    let lt = Closure::from_fn(2, |args| {
        let a = Origin::from_obj(args[0].clone());
        let b = Origin::from_obj(args[1].clone());
        let r = crate::data::data::name::lt(
            &crate::simp::simp_theorems::origin_key(&a),
            &crate::simp::simp_theorems::origin_key(&b),
        );
        lean_obj::Obj::boxed(r as usize)
    });
    crate::meta::diagnostics::exports::collect_above_threshold_e(
        lean_obj::retype_ref(
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_B_EQ_ORIGIN.get(),
        ),
        lean_obj::retype_ref(
            crate::lean_globals::lean::meta::tactic::simp::simp_theorems::INST_HASHABLE_ORIGIN
                .get(),
        ),
        lean_obj::Value::as_obj(counters),
        threshold,
        p.into_obj(),
        lt.into_obj(),
    )
    .iter()
    .map(|p| (Origin::from_obj(p.fst().clone()), p.snd().clone()))
    .collect()
}

/// `mkSimpDiagSummary counters usedCounters?`.
pub fn mk_simp_diag_summary(
    m: &mut MetaM<'_>,
    counters: &lean_obj::Obj,
    used_counters: Option<&lean_obj::Obj>,
) -> R<DiagSummary> {
    use lean_containers::PersistentHashMapExt as _;
    let threshold = threshold(m);
    let entries = collect_above_threshold(counters, threshold);
    if entries.is_empty() {
        return Ok(crate::lean_globals::lean::meta::diagnostics::DEFAULT
            .get()
            .clone());
    }
    let mut data = Vec::new();
    for (thm_id, counter) in &entries {
        let key = origin_to_key(m, thm_id)?;
        let used_msg = match used_counters {
            Some(u) => match PersistentHashMap::<Origin, Nat>::cast_ref(u).find(thm_id) {
                Some(c) => format!(", succeeded: {c}"),
                None => format!(
                    " {}",
                    crate::lean_globals::lean::util::trace::CROSS_EMOJI
                        .get()
                        .as_str()
                ),
            },
            None => String::new(),
        };
        let msg = m!(key, " ↦ ", counter.to_string(), used_msg);
        data.push(trace_msg(C_SIMP.get(), true, msg, Vec::new()));
    }
    Ok(DiagSummary::mk(
        LArray::from_vec(data),
        entries[0].1.clone(),
    ))
}

/// `mkTheoremsWithBadKeySummary thms`.
fn mk_theorems_with_bad_key_summary(m: &mut MetaM<'_>, thms: &[SimpTheorem]) -> R<DiagSummary> {
    if thms.is_empty() {
        return Ok(crate::lean_globals::lean::meta::diagnostics::DEFAULT
            .get()
            .clone());
    }
    let mut data = Vec::new();
    for thm in thms {
        let key = origin_to_key(m, thm.origin())?;
        let keys: Vec<_> = thm.keys().iter().cloned().collect();
        let pat = crate::meta::discr_tree::basic::keys_as_pattern(m.core_mut(), &keys)?;
        data.push(trace_msg(
            C_SIMP.get(),
            true,
            m!(key, ", key: ", pat),
            Vec::new(),
        ));
    }
    Ok(DiagSummary::mk(LArray::from_vec(data), Nat::small(0)))
}

/// `mkDiagMessages diag`.
pub fn mk_diag_messages(m: &mut MetaM<'_>, diag: &Diagnostics) -> R<Vec<MessageData>> {
    let used = mk_simp_diag_summary(m, diag.used_thm_counter(), None)?;
    let tried = mk_simp_diag_summary(m, diag.tried_thm_counter(), Some(diag.used_thm_counter()))?;
    let congr = {
        let c = PersistentHashMap::<Name, Nat>::cast_ref(diag.congr_thm_counter()).clone();
        crate::meta::diagnostics::mk_diag_summary(m, C_SIMP.get(), &c, vec![], |_, _| true)?
    };
    let bad: Vec<SimpTheorem> = {
        let pa = lean_types::lean::data::persistent_array::PersistentArray::<SimpTheorem>::cast_ref(
            diag.thms_with_bad_keys(),
        );
        (0..lean_containers::PersistentArrayExt::size(pa))
            .filter_map(|i| lean_containers::PersistentArrayExt::get(pa, i).cloned())
            .collect()
    };
    let thms_with_bad_keys = mk_theorems_with_bad_key_summary(m, &bad)?;
    if used.data().is_empty()
        && tried.data().is_empty()
        && congr.data().is_empty()
        && thms_with_bad_keys.data().is_empty()
    {
        return Ok(Vec::new());
    }
    let msgs = append_section(Vec::new(), C_SIMP.get(), "used theorems", &used, true);
    let msgs = append_section(msgs, C_SIMP.get(), "tried theorems", &tried, true);
    let msgs = append_section(
        msgs,
        C_SIMP.get(),
        "tried congruence theorems",
        &congr,
        true,
    );
    let mut msgs = append_section(
        msgs,
        C_SIMP.get(),
        "theorems with bad keys",
        &thms_with_bad_keys,
        false,
    );
    msgs.push(m!(
        "use `set_option diagnostics.threshold <num>` to control threshold for reporting counters"
    ));
    Ok(msgs)
}

/// `reportDiag diag`.
pub fn report_diag(m: &mut MetaM<'_>, diag: &Diagnostics) -> R<()> {
    if !crate::env::core_m_ops::is_diagnostics_enabled(m.core_mut())? {
        return Ok(());
    }
    crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
        let msgs = mk_diag_messages(m, diag)?;
        if !msgs.is_empty() {
            let msg = trace_msg(C_SIMP.get(), false, m!("Diagnostics"), msgs);
            crate::core::rt::log::log_info(m, msg)?;
        }
        Ok(())
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Simp.reportDiag", boxed)]
    pub fn report_diag(m: &mut MetaM<'_>, diag: Diagnostics) -> R<()> {
        super::report_diag(m, &diag)
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkDiagMessages", boxed)]
    pub fn mk_diag_messages(m: &mut MetaM<'_>, diag: &Diagnostics) -> R<LArray<MessageData>> {
        Ok(LArray::from_vec(super::mk_diag_messages(m, diag)?))
    }
    #[lean_obj::lean_export("Lean.Meta.Simp.mkSimpDiagSummary", boxed)]
    pub fn mk_simp_diag_summary(
        m: &mut MetaM<'_>,
        counters: &lean_obj::Obj,
        used_counters: &lean_types::Option<lean_obj::Obj>,
    ) -> R<DiagSummary> {
        super::mk_simp_diag_summary(m, counters, used_counters.get())
    }
}
