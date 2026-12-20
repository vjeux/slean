//! `Lean.Elab.Tactic.Do.Spec` (`Lean/Elab/Tactic/Do/Spec.lean`): spec lookup for `mspec` and
//! the legacy `mvcgen`.
//!
//! The monad-generic `dischargePostEntails`, `dischargeFailEntails`, `dischargeMGoal` and `mSpec`
//! are written once per handle in `do_::vc_gen::pm` (`vcgen_m` for the legacy `mvcgen`,
//! `tactic_m` for `mspec_no_bind`).

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do_name;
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

tactic_do_name! {
    WP_WP = "Std.Do.WP.wp",
    TRIPLE = "Std.Do.Triple",
    TRACE_SPEC = "Elab.Tactic.Do.spec",
    TRACE_SPEC_OPT = "trace.Elab.Tactic.Do.spec",
    PP_UNIVERSES = "pp.universes",
    TRACE_META_IS_DEF_EQ = "trace.Meta.isDefEq",
}

/// `mkProj' n i Q`: the `i`-th projection of `Q`, reduced when `Q` is a constructor application.
pub fn mk_proj_prime(m: &mut MetaM<'_>, n: &Name, i: &Nat, q: &Expr) -> MetaResult<Expr> {
    let r = crate::meta::whnf::exports::project_core_q(m, q.clone(), i)?;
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
    if lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx()) {
        crate::meta::synth_instance::with_options_unrestricted_meta(
            m,
            crate::env::globals::core_report_violation,
            k,
        )
    } else {
        crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
    }
}

/// `{spec.proof}`: `SpecProof`'s `ToMessageData`.
fn proof_message(spec: &DoSpecAttrSpecTheorem) -> MessageData {
    crate::tactic_do::do_::attr::do_spec_proof_to_message_data(spec.proof())
}

/// `{specs.map (·.proof)}`: the proofs as a message, each by `SpecProof`'s `ToMessageData`.
fn proofs_message(specs: &[DoSpecAttrSpecTheorem]) -> MessageData {
    let mut mds = List::nil();
    for t in specs.iter().rev() {
        mds = List::cons(
            crate::tactic_do::do_::attr::do_spec_proof_to_message_data(t.proof()),
            mds,
        );
    }
    crate::data::vocab::message::message_of_list(mds)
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
    let prog = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &args[4]);
    let prog = calls::head_beta(prog);
    let candidates = crate::meta::discr_tree::main::get_match(m, database.specs(), prog.clone())?;
    let mut candidates: Vec<DoSpecAttrSpecTheorem> = candidates
        .iter()
        .filter(|spec| {
            !crate::tactic_do::do_::attr::do_spec_theorems_is_erased(database, spec.proof())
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
        let (_, _, _, ty) =
            crate::tactic_do::do_::attr::do_spec_proof_instantiate(m, spec.proof())?;
        let ty = m.whnf_r(ty)?;
        trace(m, TRACE_SPEC.get(), || {
            m!(proof_message(spec), " instantiates to ", ty.clone())
        })?;
        let Some(t) = match_expr(&ty, TRIPLE.get(), 7) else {
            return throw_error(m, m!("Not a triple: ", ty.clone()));
        };
        let levels = crate::tactic_do::util::const_levels(crate::tactic_do::util::get_app_fn(
            &calls::cleanup_annotations(ty.clone()),
        ));
        let wp2 = crate::tactic_do::util::mk_app_n(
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
                crate::core::rt::trace::with_trace_node(
                    m,
                    TRACE_SPEC.get(),
                    crate::core::rt::trace::default_trace_result,
                    |_, _| Ok(m!("Defeq check for ", ty.clone(), " failed.")),
                    |m| calls::is_def_eq_guarded(m, wp.clone(), wp2.clone()).map(|_| ()),
                    true,
                    "",
                )
            };
            with_options_meta(
                m,
                |o| {
                    if crate::core::rt::options::get_bool(&o, TRACE_SPEC_OPT.get(), false) {
                        let o = crate::core::rt::imports::options_set_bool(
                            o,
                            PP_UNIVERSES.get().clone(),
                            true,
                        );
                        crate::core::rt::imports::options_set_bool(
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
                crate::core::rt::message::indent_expr(&prog),
                "\nCandidates: ",
                proofs_message(&candidates)
            ),
        );
    }
    Ok(specs.swap_remove(0))
}

tactic_do_name! {
    ASSERTION = "Std.Do.Assertion",
    POST_COND = "Std.Do.PostCond",
    MSPEC = "mspec",
    USER_P = "P",
    USER_Q = "Q",
}

/// `elabTermIntoSpecTheorem stx expectedTy`: the spec theorem `stx` names (a constant or a local)
/// or proves (a term elaborated against `expectedTy`, holes allowed).
pub fn elab_term_into_spec_theorem(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
    expected_ty: &Expr,
) -> crate::tactic::runtime::TacticResult<DoSpecAttrSpecTheorem> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::expr::ExprView;
    let prio = Nat::small(1000);
    if matches!(
        stx.view(),
        lean_types::init::prelude::SyntaxView::Ident { .. }
    ) {
        let r = crate::elab::term::term_elab_m::resolve_id_q(
            t.inner_mut(),
            stx.clone(),
            lean_obj::LString::new("term"),
            true,
        )?;
        return match r.get().map(|e| e.view()) {
            Some(ExprView::Const { decl_name, .. }) => {
                crate::tactic_do::do_::attr::do_mk_spec_theorem_from_const(
                    meta_t(t),
                    decl_name,
                    &prio,
                )
            }
            Some(ExprView::Fvar { fvar_id }) => {
                crate::tactic_do::do_::attr::do_mk_spec_theorem_from_local(
                    meta_t(t),
                    fvar_id,
                    &prio,
                )
            }
            _ => throw_error(meta_t(t), m!("invalid spec")),
        };
    }
    t.try_catch_restore(
        |t| {
            let (prf, _mvars) = crate::tactic::elab::tactic::elab_term::elab_term_with_holes(
                t,
                stx,
                Some(expected_ty.clone()),
                MSPEC.get(),
                true,
                None,
            )?;
            crate::tactic_do::do_::attr::do_mk_spec_theorem_from_stx(meta_t(t), stx, &prf, &prio)
        },
        |t, e| {
            trace(t, TRACE_SPEC.get(), || {
                m!(
                    "Internal error. This happens for example when the head symbol of the spec is wrong. Message:\n  ",
                    crate::env::exception::to_message_data(e.clone())
                )
            })?;
            Err(e)
        },
    )
}

/// The `MetaM` handle under a `TacticM` one.
fn meta_t<'b, 'a>(t: &'b mut lean_types::monad::TacticM<'a>) -> &'b mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// `elabSpec stx? wp`: the spec theorem for the program of `wp` (the user's term, elaborated
/// against `⦃?P⦄ prog ⦃?Q⦄`, or the registered spec found for `wp`).
pub fn elab_spec(
    t: &mut lean_types::monad::TacticM<'_>,
    stx_q: Option<&lean_types::init::prelude::Syntax>,
    wp: &Expr,
) -> crate::tactic::runtime::TacticResult<DoSpecAttrSpecTheorem> {
    use lean_types::lean::expr::ExprView;
    let Some(args) = match_expr(wp, WP_WP.get(), 5) else {
        return throw_error(meta_t(t), m!("target not a wp application ", wp.clone()));
    };
    let f = {
        let mut e = crate::data::vocab::expr2::cleanup_annotations(wp.clone());
        for _ in 0..5 {
            e = match e.view() {
                ExprView::App { r#fn, .. } => {
                    crate::data::vocab::expr2::cleanup_annotations(r#fn.clone())
                }
                _ => e.clone(),
            };
        }
        e
    };
    let (mo, ps, inst_wp, alpha, prog) = (&args[0], &args[1], &args[2], &args[3], &args[4]);
    let levels = crate::tactic_do::util::const_levels(&f);
    let u = crate::tactic_do::util::first_level(&levels);
    let p = calls::mk_fresh_expr_mvar(
        meta_t(t),
        Expr::app(
            crate::tactic_do::util::mk_const1(ASSERTION.get(), &u),
            ps.clone(),
        ),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        USER_P.get().clone(),
    )?;
    let q = calls::mk_fresh_expr_mvar(
        meta_t(t),
        crate::tactic_do::util::mk_app_n(
            crate::tactic_do::util::mk_const1(POST_COND.get(), &u),
            &[alpha.clone(), ps.clone()],
        ),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        USER_Q.get().clone(),
    )?;
    let expected_ty = crate::tactic_do::util::mk_app_n(
        Expr::r#const(TRIPLE.get().clone(), levels.clone()),
        &[
            mo.clone(),
            ps.clone(),
            inst_wp.clone(),
            alpha.clone(),
            prog.clone(),
            p,
            q,
        ],
    );
    trace(t, TRACE_SPEC.get(), || {
        let s = match stx_q {
            None => crate::core::rt::message::of_text("none"),
            Some(stx) => m!(
                crate::core::rt::message::of_text("some ("),
                crate::data::vocab::message_format::of_syntax(stx.clone()),
                crate::core::rt::message::of_text(")")
            ),
        };
        m!("spec syntax: ", s)
    })?;
    {
        use crate::core::rt::trace::TraceM;
        if crate::core::rt::trace::is_tracing_enabled_for(t.trace_core(), TRACE_SPEC.get()) {
            let ty = meta_t(t).instantiate_mvars(expected_ty.clone());
            crate::core::rt::trace::add_trace(t, TRACE_SPEC.get(), m!("expected type: ", ty))?;
        }
    }
    match stx_q {
        None => {
            let core = t.inner_mut().inner_mut().inner_mut();
            let thms = crate::tactic_do::do_::attr::do_get_spec_theorems(core);
            find_spec(meta_t(t), &thms, wp)
        }
        Some(stx) => elab_term_into_spec_theorem(t, stx, &expected_ty),
    }
}

tactic_do_name! {
    KIND_MSPEC_NO_BIND = "Lean.Parser.Tactic.mspecNoBind",
}

/// `elabMSpecNoBind`: `mspec_no_bind spec?` applies the spec (the given term or the registered
/// one) to the main proof-mode goal; its open premises become the new goals.
pub fn elab_mspec_no_bind(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    if !crate::tactic_do::util::is_of_kind(stx, KIND_MSPEC_NO_BIND.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let spec = crate::tactic_do::util::get_optional_q(&crate::tactic_do::util::arg(stx, 1));
    let (mvar, goal) = crate::tactic_do::do_::proof_mode::basic::m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let tag = crate::tactic::meta::tactic::util::get_tag(meta_t(t), &mvar)?;
        let (prf, goals) =
            crate::tactic_do::do_::vc_gen::pm::tactic_m::collect_fresh_mvars(t, |t| {
                crate::tactic_do::do_::vc_gen::pm::tactic_m::m_spec(
                    t,
                    &goal,
                    &|t, wp| elab_spec(t, spec.as_ref(), wp),
                    &tag,
                    true,
                )
            })?;
        calls::assign(meta_t(t), &mvar, prf);
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(goals))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mspecNoBind",
        decl = "_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.elabMSpecNoBind",
        lean_src = "Lean/Elab/Tactic/Do/Spec.lean:262"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.elabMSpecNoBind",
        boxed
    )]
    pub fn elab_mspec_no_bind(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_mspec_no_bind(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.elabTermIntoSpecTheorem",
        boxed
    )]
    pub fn elab_term_into_spec_theorem(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: lean_types::init::prelude::TSyntax,
        expected_ty: Expr,
    ) -> crate::tactic::runtime::TacticResult<DoSpecAttrSpecTheorem> {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        super::elab_term_into_spec_theorem(t, stx.raw(), &expected_ty)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.elabSpec",
        boxed
    )]
    pub fn elab_spec(
        t: &mut lean_types::monad::TacticM<'_>,
        stx_q: lean_types::Option<lean_types::init::prelude::TSyntax>,
        wp: Expr,
    ) -> crate::tactic::runtime::TacticResult<DoSpecAttrSpecTheorem> {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        let stx = stx_q.get().map(|s| s.raw().clone());
        super::elab_spec(t, stx.as_ref(), &wp)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Spec.0.Lean.Elab.Tactic.Do.mkProj'", boxed, red_arg(x0, x1, x2, x3 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn mk_proj_prime(m: &mut MetaM<'_>, n: Name, i: Nat, q: Expr) -> MetaResult<Expr> {
        super::mk_proj_prime(m, &n, &i, &q)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.findSpec", boxed)]
    pub fn find_spec(
        m: &mut MetaM<'_>,
        database: &DoSpecAttrSpecTheorems,
        wp: Expr,
    ) -> MetaResult<DoSpecAttrSpecTheorem> {
        crate::tactic_do::util::init();
        super::find_spec(m, database, &wp)
    }
}
