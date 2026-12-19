//! Port of Lean v4.36.0's `src/Lean/Meta/Diagnostics.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: the `set_option diagnostics true` summaries (unfolded
//! declarations and instances, used instances, `isDefEq` heuristics, synthPending failures, kernel
//! unfoldings) and `reportDiag`. The generic `collectAboveThreshold` and `subCounters` stay
//! compiled; the summaries here collect `Name` counters themselves.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::message::{MessageData, MessageDataApi as _, TraceData, TraceDataApi as _};
use lean_types::lean::meta::basic::DiagnosticsApi as _;
use lean_types::lean::meta::diagnostics::{DiagSummary, DiagSummaryApi as _};

type R<T> = MetaResult<T>;

crate::static_name! {
    C_REDUCTION = "reduction";
    C_TYPE_CLASS = "type_class";
    C_DEF_EQ = "def_eq";
    C_KERNEL = "kernel";
    C_DIAG = "diag";
}

/// `{ cls, collapsed }` (every other `TraceData` field at its default).
pub fn trace_data(cls: &Name, collapsed: bool) -> TraceData {
    TraceData::mk(
        cls.clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        collapsed,
        LString::new(""),
    )
}

/// `.trace data msg children`.
pub fn trace_msg(
    cls: &Name,
    collapsed: bool,
    msg: MessageData,
    children: Vec<MessageData>,
) -> MessageData {
    MessageData::trace(trace_data(cls, collapsed), msg, LArray::from_vec(children))
}

/// `diagnostics.threshold.get opts`.
pub fn threshold(m: &mut MetaM<'_>) -> Nat {
    let (name, def) =
        crate::core::rt::imports::nat_option(crate::lean_globals::lean::core_m::THRESHOLD.get());
    let opts = m.options().clone();
    Nat::small(crate::core::rt::options::get_nat(&opts, &name, def))
}

/// `collectAboveThreshold counters threshold p Name.lt` (compiled; `p` and `Name.lt` as closures):
/// `p`'s Lean values are the closure's captures (spec 003 FR13).
fn collect_above_threshold(
    counters: &PersistentHashMap<Name, Nat>,
    threshold: &Nat,
    captures: Vec<lean_obj::Obj>,
    p: impl Fn(&[lean_obj::Obj], &Name) -> bool + Send + Sync + 'static,
) -> Vec<(Name, Nat)> {
    use lean_obj::closure::Closure;
    let p = Closure::from_fn_with(captures, 1, move |caps, args| {
        lean_obj::Obj::boxed(p(caps, Name::cast_ref(&args[0])) as usize)
    });
    let lt = Closure::from_fn(2, |args| {
        let r = crate::data::data::name::lt(
            &Name::from_obj(args[0].clone()),
            &Name::from_obj(args[1].clone()),
        );
        lean_obj::Obj::boxed(r as usize)
    });
    crate::meta::diagnostics::exports::collect_above_threshold_e(
        lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_B_EQ.get()),
        lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME.get()),
        counters.obj(),
        threshold.clone(),
        p.into_obj(),
        lt.into_obj(),
    )
    .iter()
    .map(|e| (Name::from_obj(e.fst().clone()), e.snd().clone()))
    .collect()
}

crate::static_name! {
    N_TYPE_CLASS_DIAG = "type_class";
}

/// `mkDiagSynthPendingFailure failures`: `{}` when there are none, else one `type_class` trace
/// node per failure message, in the map's order.
pub fn mk_diag_synth_pending_failure(failures: &lean_obj::Obj) -> DiagSummary {
    use lean_types::lean::message::{MessageDataApi as _, TraceDataApi as _};
    use lean_types::lean::meta::diagnostics::DiagSummaryApi as _;
    if slean_rt::containers::phash_map::raw::node_is_empty(failures) {
        return empty_summary();
    }
    let data: Vec<lean_types::lean::message::MessageData> =
        slean_rt::containers::phash_map::raw::foldl(failures, Vec::new(), |mut acc, _, msg| {
            let td = lean_types::lean::message::TraceData::mk(
                N_TYPE_CLASS_DIAG.get().clone(),
                lean_types::Option::none(),
                0.0,
                0.0,
                true,
                lean_obj::LString::new(""),
            );
            acc.push(lean_types::lean::message::MessageData::trace(
                td,
                lean_obj::Value::from_obj(msg.clone()),
                LArray::new(),
            ));
            acc
        });
    DiagSummary::mk(LArray::from_vec(data), Nat::small(0))
}

fn empty_summary() -> DiagSummary {
    crate::lean_globals::lean::meta::diagnostics::DEFAULT
        .get()
        .clone()
}

/// `mkConstWithLevelParams declName`.
pub(crate) fn mk_const_with_level_params(m: &mut MetaM<'_>, decl_name: &Name) -> R<Expr> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let Some(cval) =
        m.with_env_ref(|env| crate::env::environment::find_const_val_info(env, decl_name, false))
    else {
        return crate::meta::imports::throw_unknown_constant::<Expr>(m, decl_name.clone());
    };
    let ps: Vec<Name> = cval.level_params().iter().cloned().collect();
    let us = ps
        .into_iter()
        .rev()
        .fold(List::nil(), |l, n| List::cons(Level::param(n), l));
    Ok(Expr::r#const(decl_name.clone(), us))
}

/// `mkDiagSummary cls counters p`.
pub fn mk_diag_summary(
    m: &mut MetaM<'_>,
    cls: &Name,
    counters: &PersistentHashMap<Name, Nat>,
    captures: Vec<lean_obj::Obj>,
    p: impl Fn(&[lean_obj::Obj], &Name) -> bool + Send + Sync + 'static,
) -> R<DiagSummary> {
    let threshold = threshold(m);
    let entries = collect_above_threshold(counters, &threshold, captures, p);
    if entries.is_empty() {
        return Ok(empty_summary());
    }
    let mut data = Vec::new();
    for (decl_name, counter) in &entries {
        let c = mk_const_with_level_params(m, decl_name)?;
        let msg = m!(
            crate::pp::pretty_printer::entries5::of_const(c),
            " ↦ ",
            counter.to_string()
        );
        data.push(trace_msg(cls, true, msg, Vec::new()));
    }
    Ok(DiagSummary::mk(
        LArray::from_vec(data),
        entries[0].1.clone(),
    ))
}

fn counters(o: &lean_obj::Obj) -> &PersistentHashMap<Name, Nat> {
    PersistentHashMap::cast_ref(o)
}

/// `mkDiagSummaryForUnfolded counters instances`.
pub fn mk_diag_summary_for_unfolded(
    m: &mut MetaM<'_>,
    c: &PersistentHashMap<Name, Nat>,
    instances: bool,
) -> R<DiagSummary> {
    let env = m.env();
    mk_diag_summary(
        m,
        C_REDUCTION.get(),
        c,
        vec![env.into_obj()],
        move |caps, n| {
            let env = Environment::cast_ref(&caps[0]);
            // `ReducibilityStatus.semireducible` is 1.
            (crate::env::reducibility_attrs::get_reducibility_status_core_ex(env.clone(), n.clone())
                as u8)
                == 1
                && crate::meta::instances::exports::is_instance_core(env.clone(), n) == instances
        },
    )
}

/// `mkDiagSummaryForUnfoldedReducible counters`.
pub fn mk_diag_summary_for_unfolded_reducible(
    m: &mut MetaM<'_>,
    c: &PersistentHashMap<Name, Nat>,
) -> R<DiagSummary> {
    let env = m.env();
    mk_diag_summary(m, C_REDUCTION.get(), c, vec![env.into_obj()], |caps, n| {
        let env = Environment::cast_ref(&caps[0]);
        // `ReducibilityStatus.reducible` is 0.
        (crate::env::reducibility_attrs::get_reducibility_status_core_ex(env.clone(), n.clone())
            as u8)
            == 0
    })
}

/// `appendSection m cls header s resultSummary`.
pub fn append_section(
    mut msgs: Vec<MessageData>,
    cls: &Name,
    header: &str,
    s: &DiagSummary,
    result_summary: bool,
) -> Vec<MessageData> {
    if s.data().is_empty() {
        return msgs;
    }
    let header = if result_summary {
        format!("{header} (max: {}, num: {}):", s.max(), s.data().len())
    } else {
        header.to_string()
    };
    msgs.push(trace_msg(
        cls,
        true,
        m!(header),
        s.data().iter().cloned().collect(),
    ));
    msgs
}

/// `reportDiag`.
pub fn report_diag(m: &mut MetaM<'_>) -> R<()> {
    if !crate::env::core_m_ops::is_diagnostics_enabled(m.core_mut())? {
        return Ok(());
    }
    crate::meta::abstract_nested_proofs::without_exporting(m, |m| {
        let diag = m.state().diag().clone();
        let unfold = counters(diag.unfold_counter()).clone();
        let unfold_default = mk_diag_summary_for_unfolded(m, &unfold, false)?;
        let unfold_instance = mk_diag_summary_for_unfolded(m, &unfold, true)?;
        let unfold_axiom = mk_diag_summary(
            m,
            C_REDUCTION.get(),
            counters(diag.unfold_axiom_counter()),
            vec![],
            |_, _| true,
        )?;
        let unfold_reducible = mk_diag_summary_for_unfolded_reducible(m, &unfold)?;
        let heu = mk_diag_summary(
            m,
            C_DEF_EQ.get(),
            counters(diag.heuristic_counter()),
            vec![],
            |_, _| true,
        )?;
        let inst = mk_diag_summary(
            m,
            C_TYPE_CLASS.get(),
            counters(diag.instance_counter()),
            vec![],
            |_, _| true,
        )?;
        let synth_pending = crate::meta::diagnostics::exports::mk_diag_synth_pending_failure(
            m,
            diag.synth_pending_failures(),
        )?;
        let kdiag = crate::env::environment::kernel_get_diagnostics(m.env());
        let unfold_kernel = {
            use lean_types::lean::environment::DiagnosticsApi as _;
            mk_diag_summary(
                m,
                C_KERNEL.get(),
                counters(kdiag.unfold_counter()),
                vec![],
                |_, _| true,
            )?
        };
        let max_pending = {
            let (name, def) = crate::meta::imports::max_synth_pending_depth_option();
            let opts = m.options().clone();
            crate::core::rt::options::get_nat(&opts, &name, def)
        };
        let msgs = Vec::new();
        let msgs = append_section(
            msgs,
            C_REDUCTION.get(),
            "unfolded declarations",
            &unfold_default,
            true,
        );
        let msgs = append_section(
            msgs,
            C_REDUCTION.get(),
            "unfolded instances",
            &unfold_instance,
            true,
        );
        let msgs = append_section(
            msgs,
            C_REDUCTION.get(),
            "unfolded reducible declarations",
            &unfold_reducible,
            true,
        );
        let msgs = append_section(msgs, C_TYPE_CLASS.get(), "used instances", &inst, true);
        let msgs = append_section(
            msgs,
            C_TYPE_CLASS.get(),
            &format!(
                "max synth pending failures (maxSynthPendingDepth: {max_pending}), use `set_option maxSynthPendingDepth <limit>`"
            ),
            &synth_pending,
            false,
        );
        let msgs = append_section(
            msgs,
            C_DEF_EQ.get(),
            "heuristic for solving `f a =?= f b`",
            &heu,
            true,
        );
        let msgs = append_section(
            msgs,
            C_REDUCTION.get(),
            "Axioms (possibly imported non-exposed defs) that were tried to be unfolded",
            &unfold_axiom,
            true,
        );
        let mut msgs = append_section(
            msgs,
            C_KERNEL.get(),
            "unfolded declarations",
            &unfold_kernel,
            true,
        );
        if !msgs.is_empty() {
            msgs.push(m!("use `set_option diagnostics.threshold <num>` to control threshold for reporting counters"));
            let msg = trace_msg(C_DIAG.get(), false, m!("Diagnostics"), msgs);
            crate::core::rt::log::log_info(m, msg)?;
        }
        let empty = crate::lean_globals::lean::meta::basic::INST_INHABITED_DIAGNOSTICS_DEFAULT
            .get()
            .clone();
        m.state().update(|s| s.with_diag(empty));
        let kempty = {
            use lean_types::lean::environment::DiagnosticsApi as _;
            lean_types::lean::environment::Diagnostics::mk(
                <PersistentHashMap<Name, Nat> as slean_rt::containers::PersistentHashMapExt<
                    _,
                    _,
                >>::empty()
                .into_obj(),
                false,
            )
        };
        // `modifyEnv` at `MetaM` (Meta/Diagnostics.lean:118): `CoreM`'s, then the Meta caches
        // reset, as Lean's `MonadEnv MetaM` does (spec 023 FR29).
        crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::environment::kernel_set_diagnostics(env, kempty)
        });
        Ok(())
    })
}

/// The compiled entries.
pub mod exports {

    /// `DiagSummary.isEmpty s`: no data.
    #[lean_obj::lean_export("Lean.Meta.DiagSummary.isEmpty", boxed)]
    pub fn diag_summary_is_empty(s: &lean_types::lean::meta::diagnostics::DiagSummary) -> bool {
        use lean_types::lean::meta::diagnostics::DiagSummaryApi as _;
        s.data().is_empty()
    }

    /// `mkDiagSynthPendingFailure failures`.
    #[lean_obj::lean_export("Lean.Meta.mkDiagSynthPendingFailure", boxed)]
    pub fn mk_diag_synth_pending_failure(
        _m: &mut MetaM<'_>,
        failures: &lean_obj::Obj,
    ) -> R<DiagSummary> {
        Ok(super::mk_diag_synth_pending_failure(failures))
    }

    /// `collectAboveThreshold counters threshold p lt`: the entries above the threshold that `p`
    /// keeps, by decreasing count, ties ordered by `lt` (a total order, so the result does not
    /// depend on the sort).
    #[lean_obj::lean_export("Lean.Meta.collectAboveThreshold", erased = [0], boxed, red_arg(x3 borrowed, x4, x5, x6), red_arg_boxed)]
    pub fn collect_above_threshold_e(
        _beq: &lean_types::init::prelude::BEq<lean_obj::Obj>,
        _hashable: &lean_types::init::prelude::Hashable<lean_obj::Obj>,
        counters: &lean_obj::Obj,
        threshold: lean_obj::Nat,
        p: lean_obj::Obj,
        lt: lean_obj::Obj,
    ) -> lean_obj::LArray<lean_types::Prod<lean_obj::Obj, Nat>> {
        use lean_obj::Value as _;
        use lean_obj::closure::Closure;
        let p = Closure::from_obj(p);
        let lt = Closure::from_obj(lt);
        let mut r: Vec<(lean_obj::Obj, Nat)> =
            slean_rt::containers::phash_map::raw::foldl(counters, Vec::new(), |mut acc, k, v| {
                let c = Nat::cast_ref(v);
                if *c > threshold && p.apply(vec![k.clone()]).unbox() == Some(1) {
                    acc.push((k.clone(), c.clone()));
                }
                acc
            });
        r.sort_by(|(d1, c1), (d2, c2)| {
            let before = if c1 == c2 {
                lt.apply(vec![d1.clone(), d2.clone()]).unbox() == Some(1)
            } else {
                c1 > c2
            };
            let after = if c1 == c2 {
                lt.apply(vec![d2.clone(), d1.clone()]).unbox() == Some(1)
            } else {
                c2 > c1
            };
            if before {
                std::cmp::Ordering::Less
            } else if after {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        r.into_iter()
            .map(|(k, c)| lean_types::Prod::new(k, c))
            .collect()
    }
    /// `subCounters newCounters oldCounters`: each new count minus the old one (Nat subtraction),
    /// or as is when the key is new, inserted in `newCounters`' order.
    #[lean_obj::lean_export("Lean.Meta.subCounters", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4), red_arg_boxed)]
    pub fn sub_counters(
        beq: lean_types::init::prelude::BEq<lean_obj::Obj>,
        hashable: lean_types::init::prelude::Hashable<lean_obj::Obj>,
        new_counters: &lean_obj::Obj,
        old_counters: lean_obj::Obj,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let (beq, hashable) = (beq.into_obj(), hashable.into_obj());
        let ops = slean_rt::containers::key::Instances {
            beq: &beq,
            hash: &hashable,
        };
        let empty = slean_rt::containers::phash_map::raw::mk_empty_entries();
        slean_rt::containers::phash_map::raw::foldl(new_counters, empty, |acc, a, c_new| {
            let h = slean_rt::containers::key::KeyOps::hash(&ops, a);
            let c_new = Nat::cast_ref(c_new);
            let v = match slean_rt::containers::phash_map::raw::find_entry_aux(
                &ops,
                &old_counters,
                h,
                a,
            ) {
                Some((_, c_old)) => c_new.sub(Nat::cast_ref(c_old)),
                None => c_new.clone(),
            };
            slean_rt::containers::phash_map::raw::insert_aux(
                &ops,
                acc,
                h,
                1,
                a.clone(),
                v.into_obj(),
            )
        })
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.reportDiag", boxed)]
    pub fn report_diag(m: &mut MetaM<'_>) -> R<()> {
        super::report_diag(m)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDiagSummaryForUnfolded", boxed)]
    pub fn mk_diag_summary_for_unfolded(
        m: &mut MetaM<'_>,
        c: &lean_obj::Obj,
        instances: bool,
    ) -> R<DiagSummary> {
        super::mk_diag_summary_for_unfolded(m, counters(c), instances)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDiagSummaryForUnfoldedReducible", boxed)]
    pub fn mk_diag_summary_for_unfolded_reducible(
        m: &mut MetaM<'_>,
        c: &lean_obj::Obj,
    ) -> R<DiagSummary> {
        super::mk_diag_summary_for_unfolded_reducible(m, counters(c))
    }
    #[lean_obj::lean_export("Lean.Meta.mkDiagSummaryForUsedInstances", boxed)]
    pub fn mk_diag_summary_for_used_instances(m: &mut MetaM<'_>) -> R<DiagSummary> {
        let c = counters(m.state().diag().instance_counter()).clone();
        super::mk_diag_summary(m, C_TYPE_CLASS.get(), &c, vec![], |_, _| true)
    }
    #[lean_obj::lean_export("Lean.Meta.mkDiagSummary", boxed)]
    pub fn mk_diag_summary(
        m: &mut MetaM<'_>,
        cls: Name,
        c: &lean_obj::Obj,
        p: lean_obj::Obj,
    ) -> R<DiagSummary> {
        super::mk_diag_summary(m, &cls, counters(c), vec![p], |caps, n| {
            lean_obj::closure::Closure::cast_ref(&caps[0])
                .clone()
                .apply1(n.clone().into_obj())
                .unbox()
                == Some(1)
        })
    }
    #[lean_obj::lean_export("Lean.Meta.appendSection", boxed)]
    pub fn append_section(
        msgs: LArray<MessageData>,
        cls: Name,
        header: LString,
        s: DiagSummary,
        result_summary: bool,
    ) -> LArray<MessageData> {
        LArray::from_vec(super::append_section(
            msgs.iter().cloned().collect(),
            &cls,
            header.as_str(),
            &s,
            result_summary,
        ))
    }
}
