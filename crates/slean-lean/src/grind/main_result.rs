//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Main.lean`, the result report:
//! `countersToMessageData`, `splitDiagInfoToMessageData`, `mkGlobalDiag`, `Result.hasFailed` and
//! `Result.toMessageData` (the message of a failed `grind`, with the issues and the diagnostics
//! in verbose mode). `mkEMatchDiagMessages` (EMatchDiagnostics.lean) stays Lean's.
//!
//! Safe code over MetaM and lean-types views; entries from export!.

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
#![cfg_attr(slean_non_default_abi, allow(unused_imports, dead_code))]
use crate::core::rt::message::{of_str, of_text};
use crate::grind::handles::Res;
use crate::m;
use crate::name;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::init::prelude::Name;
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::meta::tactic::grind::main::{Result as GrindResult, ResultApi};
use lean_types::lean::meta::tactic::grind::types::{
    Counters, CountersApi, SplitDiagInfo, SplitDiagInfoApi,
};
use lean_types::lean::meta::tactic::simp::types::{Stats, StatsApi};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod, ProdApi};

name! {
    CLS_SPLIT = "split",
    CLS_CASES = "cases",
    CLS_APP = "app",
    CLS_GRIND = "grind",
}

pub(crate) fn trace_node(cls: &Name, msg: MessageData, children: Vec<MessageData>) -> MessageData {
    let data = TraceData::mk(
        cls.clone(),
        LOption::none(),
        0.0,
        0.0,
        true,
        LString::new(""),
    );
    MessageData::trace(data, msg, LArray::from_vec(children))
}

/// `Array.qsort` (`Init/Data/Array/QSort/Basic.lean`): the same comparisons and swaps.
pub(crate) fn lean_qsort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool) {
    fn sort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) {
        if lo < hi {
            let mid = (lo + hi) / 2;
            if lt(&v[mid], &v[lo]) {
                v.swap(lo, mid);
            }
            if lt(&v[hi], &v[lo]) {
                v.swap(lo, hi);
            }
            if lt(&v[mid], &v[hi]) {
                v.swap(mid, hi);
            }
            let mut i = lo;
            for k in lo..hi {
                if lt(&v[k], &v[hi]) {
                    v.swap(i, k);
                    i += 1;
                }
            }
            v.swap(i, hi);
            if i < hi {
                sort(v, lt, lo, i);
                sort(v, lt, i + 1, hi);
            }
        }
    }
    if v.len() > 1 {
        let hi = v.len() - 1;
        sort(v, lt, 0, hi);
    }
}

/// `countersToMessageData header cls data` (private): the counters by decreasing count, then by
/// name.
fn counters_to_message_data(header: &str, cls: &Name, mut data: Vec<(Name, Nat)>) -> MessageData {
    lean_qsort(
        &mut data,
        &|(d1, c1): &(Name, Nat), (d2, c2): &(Name, Nat)| {
            if c1 == c2 {
                crate::data::data::name::lt(d1, d2)
            } else {
                c1 > c2
            }
        },
    );
    let children = data
        .into_iter()
        .map(|(n, c)| {
            let msg = m!(
                crate::data::vocab::message_format::of_const_name_port(n, false),
                " ↦ ",
                of_text(&c.to_string())
            );
            trace_node(cls, msg, Vec::new())
        })
        .collect();
    trace_node(cls, of_str(header), children)
}

/// `splitDiagInfoToMessageData ss` (private): each case split in its local context.
fn split_diag_info_to_message_data(m: &mut MetaM<'_>, ss: &[SplitDiagInfo]) -> MessageData {
    use crate::core::rt::core_m::CoreOps;
    use crate::meta::basic::MetaOps;
    let env = CoreOps::env(m.inner()).clone();
    let mctx = m.mctx().clone();
    let opts = m.inner().ctx().to_cold().options().clone();
    let cls = CLS_SPLIT.get();
    let data = ss
        .iter()
        .map(|s| {
            let header = m!(s.c().clone());
            let src = trace_node(
                cls,
                m!(
                    "source: ",
                    crate::grind::types_misc::split_source_to_message_data(s.split_source())
                ),
                Vec::new(),
            );
            let generation = trace_node(
                cls,
                m!("generation: ", of_text(&s.r#gen().to_string())),
                Vec::new(),
            );
            let cases = trace_node(
                cls,
                m!("# cases: ", of_text(&s.num_cases().to_string())),
                Vec::new(),
            );
            crate::core::rt::trace::with_context(
                env.clone(),
                mctx.clone(),
                s.lctx().clone(),
                opts.clone(),
                trace_node(cls, header, vec![src, generation, cases]),
            )
        })
        .collect();
    trace_node(cls, of_str("Case splits"), data)
}

/// `PersistentHashMap.toList` of a `PHashMap Name Nat` (the fold's entries, last first).
fn phash_to_list(map: &lean_obj::Obj) -> Vec<(Name, Nat)> {
    let mut v = lean_containers::phash_map::raw::foldl(map, Vec::new(), |mut acc, k, x| {
        acc.push((Name::cast_ref(k).clone(), Nat::cast_ref(x).clone()));
        acc
    });
    v.reverse();
    v
}

/// `mkGlobalDiag cs simp ss ematchDiags` (private): the diagnostics of the whole search.
pub(crate) fn mk_global_diag(
    m: &mut MetaM<'_>,
    cs: &Counters,
    simp: &Stats,
    ss: &lean_obj::Obj,
    ematch_diags: &lean_obj::Obj,
) -> Res<Option<MessageData>> {
    use lean_containers::persistent_array::PersistentArrayExt;
    use lean_types::lean::data::persistent_array::PersistentArray;
    let cases: Vec<(Name, Nat)> = phash_to_list(cs.case())
        .into_iter()
        .filter(|(n, _)| !crate::grind::cases::is_builtin_eager_cases(n))
        .collect();
    let mut msgs = Vec::new();
    let trace =
        PersistentArray::<lean_types::lean::meta::tactic::grind::types::EMatchDiagInfo>::cast_ref(
            ematch_diags,
        );
    if let Some(msg) = crate::grind::e_match_diagnostics::mk_ematch_diag_messages(m, trace, cs)? {
        msgs.push(msg);
    }
    let sa = PersistentArray::<SplitDiagInfo>::cast_ref(ss);
    let splits: Vec<SplitDiagInfo> = (0..PersistentArrayExt::size(sa))
        .filter_map(|i| sa.get(i).cloned())
        .filter(|s| *s.num_cases() > Nat::small(1))
        .collect();
    if !splits.is_empty() {
        msgs.push(split_diag_info_to_message_data(m, &splits));
    }
    if !cases.is_empty() {
        msgs.push(counters_to_message_data(
            "Cases instances",
            CLS_CASES.get(),
            cases,
        ));
    }
    let apps = phash_to_list(cs.apps());
    if !apps.is_empty() {
        msgs.push(counters_to_message_data(
            "Applications",
            CLS_APP.get(),
            apps,
        ));
    }
    let simp_msgs = crate::simp::diagnostics::exports::mk_diag_messages(m, simp.diag())?;
    if !simp_msgs.is_empty() {
        msgs.push(trace_node(
            CLS_GRIND.get(),
            of_str("Simplifier"),
            simp_msgs.iter().cloned().collect(),
        ));
    }
    if msgs.is_empty() {
        return Ok(None);
    }
    Ok(Some(trace_node(
        CLS_GRIND.get(),
        of_str("Diagnostics"),
        msgs,
    )))
}

/// `Result.hasFailed r`.
pub fn result_has_failed(r: &GrindResult) -> bool {
    r.failure_q().get().is_some()
}

slean_version::if_lt_4_36! {
    std::thread_local! {
        static LAST_RINGS_V435: std::cell::RefCell<
            lean_obj::LArray<lean_types::lean::meta::sym::arith::types::CommRing>,
        > = std::cell::RefCell::new(lean_obj::LArray::new());
    }

    pub(crate) fn set_last_rings_v435(
        rings: lean_obj::LArray<lean_types::lean::meta::sym::arith::types::CommRing>,
    ) {
        LAST_RINGS_V435.with(|cell| *cell.borrow_mut() = rings);
    }

    pub(crate) fn get_last_rings_v435()
        -> lean_obj::LArray<lean_types::lean::meta::sym::arith::types::CommRing>
    {
        LAST_RINGS_V435.with(|cell| cell.borrow().clone())
    }
}

slean_version::if_lt_4_37! {
/// `Result.toMessageData result`: the failed goal, and in verbose mode the issues and the
/// diagnostics, separated by newlines.
pub fn result_to_message_data(m: &mut MetaM<'_>, result: &GrindResult) -> Res<MessageData> {
    let mut msgs = Vec::new();
    if let Some(goal) = result.failure_q().get() {
        let rings = slean_version::if_else_ge_4_36!({ result.rings().clone() } else { get_last_rings_v435() });
        msgs.push(crate::grind::pp::goal_to_message_data(
            m,
            goal,
            result.config(),
            &rings,
        )?);
    }
    if result.config().verbose() {
        let mut issues: Vec<MessageData> = result.issues().iter().cloned().collect();
        if !issues.is_empty() {
            issues.reverse();
            msgs.push(trace_node(CLS_GRIND.get(), of_str("Issues"), issues));
        }
        if let Some(msg) = mk_global_diag(
            m,
            result.counters(),
            result.simp(),
            result.split_diags(),
            result.ematch_diags(),
        )? {
            msgs.push(msg);
        }
    }
    Ok(crate::data::vocab::message::message_join_sep(
        List::from_vec(msgs),
        m!("\n"),
    ))
}
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `Result.hasFailed`'s C entry signature.
pub fn entry_result_has_failed(r: &GrindResult) -> bool {
    result_has_failed(r)
}

slean_version::if_lt_4_37! {
/// `Result.toMessageData`'s C entry signature.
pub fn entry_result_to_message_data(m: &mut MetaM<'_>, r: GrindResult) -> Res<MessageData> {
    result_to_message_data(m, &r)
}
}

/// `countersToMessageData`'s C entry signature.
pub fn entry_counters_to_message_data(
    _m: &mut MetaM<'_>,
    header: LString,
    cls: Name,
    data: LArray<Prod<Name, Nat>>,
) -> Res<MessageData> {
    let data = data
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect();
    Ok(counters_to_message_data(header.as_str(), &cls, data))
}
