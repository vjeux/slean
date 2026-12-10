//! `Lean.Elab.Tactic.Do.Spec` (`Lean/Elab/Tactic/Do/Spec.lean`): spec lookup for `mspec` and
//! the legacy `mvcgen`.
//!
//! Stays compiled: the monad-generic `dischargePostEntails`, `dischargeFailEntails`,
//! `dischargeMGoal` and `mSpec` (specialized at each use site), and the elaborators
//! (`elabTermIntoSpecTheorem`, `elabSpec`, `elabMSpecNoBind`, over `TacticM` term elaboration and
//! syntax quotations).

use crate::do_::conjunctive_pre::match_expr;
use crate::name;
use lean_obj::Nat;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::data::options::Options;
use lean_types::lean::elab::tactic::r#do::attr::{
    DoSpecAttrSpecTheorem, DoSpecAttrSpecTheoremApi, DoSpecAttrSpecTheorems,
    DoSpecAttrSpecTheoremsApi,
};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::trace::trace;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::throw_error;

name! {
    WP_WP = "Std.Do.WP.wp",
    TRIPLE = "Std.Do.Triple",
    TRACE_SPEC = "Elab.Tactic.Do.spec",
    TRACE_SPEC_OPT = "trace.Elab.Tactic.Do.spec",
    PP_UNIVERSES = "pp.universes",
    TRACE_META_IS_DEF_EQ = "trace.Meta.isDefEq",
}

/// `mkProj' n i Q`: the `i`-th projection of `Q`, reduced when `Q` is a constructor application.
pub fn mk_proj_prime(m: &mut MetaM<'_>, n: &Name, i: &Nat, q: &Expr) -> MetaResult<Expr> {
    let r = lean_calls::lean::meta::whnf::project_core_q(m, q.clone(), i)?;
    Ok(r.get()
        .cloned()
        .unwrap_or_else(|| Expr::proj(n.clone(), i.clone(), q.clone())))
}

/// `withOptions f k` at `MetaM` (`Core`'s instance: `f` replaced by `reportViolation` in a
/// computation recording its dependencies).
fn with_options_meta<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(Options) -> Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R,
) -> R {
    use lean_types::lean::core_m::ContextApi;
    if m.inner().ctx().is_recording_deps() {
        slean_meta::synth_instance::with_options_unrestricted_meta(
            m,
            lean_calls::lean::core_m::report_violation,
            k,
        )
    } else {
        slean_meta::synth_instance::with_options_unrestricted_meta(m, f, k)
    }
}

/// `{spec.proof}`: `SpecProof`'s `ToMessageData`.
fn proof_message(spec: &DoSpecAttrSpecTheorem) -> MessageData {
    let inst =
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(
            lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_TO_MESSAGE_DATA_SPEC_PROOF_
                .get()
                .clone(),
        ));
    MessageData::from_obj(inst.apply1(lean_obj::Value::into_obj(spec.proof().clone())))
}

/// `{specs.map (·.proof)}`: the proofs as a message, each by `SpecProof`'s `ToMessageData`.
fn proofs_message(specs: &[DoSpecAttrSpecTheorem]) -> MessageData {
    let inst =
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(
            lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_TO_MESSAGE_DATA_SPEC_PROOF_
                .get()
                .clone(),
        ));
    let mut mds = List::nil();
    for t in specs.iter().rev() {
        let md = MessageData::from_obj(inst.apply1(lean_obj::Value::into_obj(t.proof().clone())));
        mds = List::cons(md, mds);
    }
    lean_calls::lean::message::of_list(mds)
}

/// `findSpec database wp`: the highest-priority spec theorem whose `wp` unifies with `wp`.
pub fn find_spec(
    m: &mut MetaM<'_>,
    database: &DoSpecAttrSpecTheorems,
    wp: &Expr,
) -> MetaResult<DoSpecAttrSpecTheorem> {
    let Some(args) = match_expr(wp, WP_WP.get(), 5) else {
        return throw_error(m, m!("target not a wp application ", wp.clone()));
    };
    let prog = slean_meta::offset::instantiate_mvars_if_mvar_app(m, &args[4]);
    let prog = calls::head_beta(prog);
    let candidates =
        lean_calls::lean::meta::discr_tree::main::get_match(m, database.specs(), prog.clone())?;
    let mut candidates: Vec<DoSpecAttrSpecTheorem> = candidates
        .iter()
        .filter(|spec| {
            !lean_calls::lean::elab::tactic::r#do::attr::spec_theorems_is_erased_(
                database,
                spec.proof(),
            )
        })
        .cloned()
        .collect();
    // `insertionSort` (stable) by descending priority.
    candidates.sort_by(|s1, s2| s2.priority().cmp(s1.priority()));
    trace(m, TRACE_SPEC.get(), || {
        m!(
            "Candidates for ",
            prog.clone(),
            ": ",
            proofs_message(&candidates)
        )
    })?;
    let mut specs: Vec<DoSpecAttrSpecTheorem> = Vec::new();
    for spec in candidates.iter() {
        let (_, _, _, ty) = crate::do_::attr::do_spec_proof_instantiate(m, spec.proof())?;
        let ty = m.whnf_r(ty)?;
        trace(m, TRACE_SPEC.get(), || {
            m!(proof_message(spec), " instantiates to ", ty.clone())
        })?;
        let Some(t) = match_expr(&ty, TRIPLE.get(), 7) else {
            return throw_error(m, m!("Not a triple: ", ty.clone()));
        };
        let levels = crate::util::const_levels(crate::util::get_app_fn(
            &calls::cleanup_annotations(ty.clone()),
        ));
        let wp2 = crate::util::mk_app_n(
            Expr::r#const(WP_WP.get().clone(), levels),
            &[
                t[0].clone(),
                t[1].clone(),
                t[2].clone(),
                t[3].clone(),
                t[4].clone(),
            ],
        );
        let b = calls::is_def_eq_guarded(m, wp.clone(), wp2.clone())?;
        if !b {
            let check = |m: &mut MetaM<'_>| -> MetaResult<()> {
                slean_core::rt::trace::with_trace_node(
                    m,
                    TRACE_SPEC.get(),
                    slean_core::rt::trace::default_trace_result,
                    |_, _| Ok(m!("Defeq check for ", ty.clone(), " failed.")),
                    |m| calls::is_def_eq_guarded(m, wp.clone(), wp2.clone()).map(|_| ()),
                    true,
                    "",
                )
            };
            with_options_meta(
                m,
                |o| {
                    if slean_core::rt::options::get_bool(&o, TRACE_SPEC_OPT.get(), false) {
                        let o = slean_core::rt::imports::options_set_bool(
                            o,
                            PP_UNIVERSES.get().clone(),
                            true,
                        );
                        slean_core::rt::imports::options_set_bool(
                            o,
                            TRACE_META_IS_DEF_EQ.get().clone(),
                            true,
                        )
                    } else {
                        o
                    }
                },
                &check,
            )?;
        }
        if b {
            specs.push(spec.clone());
        }
    }
    trace(m, TRACE_SPEC.get(), || {
        m!("Specs for ", prog.clone(), ": ", proofs_message(&specs))
    })?;
    if specs.is_empty() {
        return throw_error(
            m,
            m!(
                "No specs found for ",
                slean_core::rt::message::indent_expr(&prog),
                "\nCandidates: ",
                proofs_message(&candidates)
            ),
        );
    }
    Ok(specs.swap_remove(0))
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn mk_proj_prime(m: &mut MetaM<'_>, n: Name, i: Nat, q: Expr) -> MetaResult<Expr> {
        super::mk_proj_prime(m, &n, &i, &q)
    }

    pub fn find_spec(
        m: &mut MetaM<'_>,
        database: &DoSpecAttrSpecTheorems,
        wp: Expr,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::util::init();
        super::find_spec(m, database, &wp)
    }
}
