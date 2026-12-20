//! `Lean.Meta.Match.Rewrite` (Lean v4.37.0's `Lean/Meta/Match/Rewrite.lean`): rewriting an
//! `ite`, `dite` or `cond` with a hypothesis, and a matcher application with its congruence
//! equation.

use crate::meta::basic::MetaM;
use crate::meta_match::util::*;
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi};
use lean_types::prelude::*;

use crate::core::rt::message::{indent_d, indent_expr, of_list};
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::MetaOps;

use crate::meta::expr_match::safe::{app_of, spine};

crate::meta_match_name! {
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
    NOT = "Not",
    BOOL_TRUE = "Bool.true",
    BOOL_FALSE = "Bool.false",
    BOOL_COND_POS = "Bool.cond_pos",
    BOOL_COND_NEG = "Bool.cond_neg",
}

crate::meta_match_name! {
    PSUM_CASES_ON = "PSum.casesOn",
    PSIGMA_CASES_ON = "PSigma.casesOn",
    MATCH_DEBUG = "Meta.Match.debug",
}

// spec 036 FR4: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` were renamed to `ite_eq_left` etc. in v4.34.

crate::meta_match_name! {
    ITE_EQ_LEFT = "ite_eq_left",
    ITE_EQ_RIGHT = "ite_eq_right",
    DITE_EQ_LEFT = "dite_eq_left",
    DITE_EQ_RIGHT = "dite_eq_right",
}

fn result(expr: Expr, proof: Option<Expr>) -> SimpResult {
    SimpResult::mk(expr, lean_types::Option::from_option(proof), true)
}

fn mk_not(c: &Expr) -> Expr {
    Expr::app(mk_const0(NOT.get()), c.clone())
}

/// `rwIfWith hc e`: `e` (an `ite`, `dite` or `cond`) rewritten with the hypothesis `hc`, or `e`
/// unchanged without a proof.
pub fn rw_if_with(m: &mut MetaM<'_>, hc: &Expr, e: &Expr) -> R<SimpResult> {
    let e2 = crate::meta::scoped::exports::instantiate_mvars_if_mvar_app(m, e.clone())?;
    let (head, args) = spine(&e2);
    if let Some(a) = app_of(&head, &args, ITE.get(), 5) {
        let (alpha, c, h, t, f) = (&a[0], &a[1], &a[2], &a[3], &a[4]);
        let us = const_levels(&head);
        let ht = infer_type(m, hc)?;
        if is_def_eq(m, c, &ht)? {
            let p = mk_app_n(
                mk_const(ITE_EQ_LEFT.get().clone(), us),
                &[
                    c.clone(),
                    h.clone(),
                    hc.clone(),
                    alpha.clone(),
                    t.clone(),
                    f.clone(),
                ],
            );
            return Ok(result(t.clone(), Some(p)));
        }
        let ht = infer_type(m, hc)?;
        if is_def_eq(m, &mk_not(c), &ht)? {
            let p = mk_app_n(
                mk_const(ITE_EQ_RIGHT.get().clone(), us),
                &[
                    c.clone(),
                    h.clone(),
                    hc.clone(),
                    alpha.clone(),
                    t.clone(),
                    f.clone(),
                ],
            );
            return Ok(result(f.clone(), Some(p)));
        }
    } else if let Some(a) = app_of(&head, &args, DITE.get(), 5) {
        let (alpha, c, h, t, f) = (&a[0], &a[1], &a[2], &a[3], &a[4]);
        let us = const_levels(&head);
        let ht = infer_type(m, hc)?;
        if is_def_eq(m, c, &ht)? {
            let p = mk_app_n(
                mk_const(DITE_EQ_LEFT.get().clone(), us),
                &[
                    c.clone(),
                    h.clone(),
                    hc.clone(),
                    alpha.clone(),
                    t.clone(),
                    f.clone(),
                ],
            );
            let v = crate::data::vocab::expr2::beta(t.clone(), larray(std::slice::from_ref(hc)));
            return Ok(result(v, Some(p)));
        }
        let ht = infer_type(m, hc)?;
        if is_def_eq(m, &mk_not(c), &ht)? {
            let p = mk_app_n(
                mk_const(DITE_EQ_RIGHT.get().clone(), us),
                &[
                    c.clone(),
                    h.clone(),
                    hc.clone(),
                    alpha.clone(),
                    t.clone(),
                    f.clone(),
                ],
            );
            let v = crate::data::vocab::expr2::beta(f.clone(), larray(std::slice::from_ref(hc)));
            return Ok(result(v, Some(p)));
        }
    } else if let Some(a) = app_of(&head, &args, COND.get(), 4) {
        let (alpha, c, t, f) = (&a[0], &a[1], &a[2], &a[3]);
        let us = const_levels(&head);
        let ht = infer_type(m, hc)?;
        let eq = mk_eq(m, c.clone(), mk_const0(BOOL_TRUE.get()))?;
        if is_def_eq(m, &ht, &eq)? {
            let p = mk_app_n(
                mk_const(BOOL_COND_POS.get().clone(), us),
                &[alpha.clone(), c.clone(), t.clone(), f.clone(), hc.clone()],
            );
            return Ok(result(t.clone(), Some(p)));
        }
        let ht = infer_type(m, hc)?;
        let eq = mk_eq(m, c.clone(), mk_const0(BOOL_FALSE.get()))?;
        if is_def_eq(m, &ht, &eq)? {
            let p = mk_app_n(
                mk_const(BOOL_COND_NEG.get().clone(), us),
                &[alpha.clone(), c.clone(), t.clone(), f.clone(), hc.clone()],
            );
            return Ok(result(f.clone(), Some(p)));
        }
    }
    Ok(result(e.clone(), None))
}

/// `x <|> y` in `MetaM` (`Meta.orElse`).
fn or_else<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
    y: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let s = m.save_state()?;
    let r = lean_obj::except::try_catch(m, |m| x(m).map(Ok), |_, ex| Ok(Err(ex)))?;
    match r {
        Ok(v) => Ok(v),
        Err(_) => {
            m.restore(&s)?;
            y(m)
        }
    }
}

fn goals_msg(hs: &[MVarId]) -> lean_types::lean::message::MessageData {
    of_list(list(hs.iter().map(of_goal).collect()))
}

/// The body of `rwMatcher`'s `try`.
fn rw_matcher_core(
    m: &mut MetaM<'_>,
    e: &Expr,
    eqn_thm: &lean_types::init::prelude::Name,
) -> R<SimpResult> {
    let msg_e = e.clone();
    let msg_thm = eqn_thm.clone();
    with_trace_node(
        m,
        MATCH_DEBUG.get(),
        default_trace_result,
        move |_, _| {
            Ok(m!(
                "rewriting with ",
                of_const_name(&msg_thm),
                " in",
                indent_expr(&msg_e)
            ))
        },
        |m| {
            let eq_proof = mk_app_n(
                mk_const(eqn_thm.clone(), const_levels(get_app_fn(e))),
                &get_app_args(e),
            );
            let t = infer_type(m, &eq_proof)?;
            let r = crate::meta::meta_telescope::exports::forall_meta_telescope(
                m,
                t,
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
            )?;
            let hyps = vec_of_array(r.fst());
            let eq_type = r.snd().snd().clone();
            trace(m, MATCH_DEBUG.get(), || {
                m!("eqProof has type", indent_expr(&eq_type))
            })?;
            let proof = mk_app_n(eq_proof, &hyps);
            let hyps: Vec<MVarId> = hyps.iter().map(mvar_id_of).collect();
            let (is_heq, lhs, rhs) =
                if let Some(p) = crate::data::util::recognizers::heq_q(&eq_type).get() {
                    (true, p.snd().fst().clone(), p.snd().snd().snd().clone())
                } else if let Some(p) = crate::data::util::recognizers::eq_q(&eq_type).get() {
                    (false, p.snd().fst().clone(), p.snd().snd().clone())
                } else {
                    return throw_error(
                        m,
                        m!("Type of `", of_const_name(eqn_thm), "` is not an equality"),
                    );
                };
            if !is_def_eq(m, e, &lhs)? {
                return throw_error(
                    m,
                    m!(
                        "Left-hand side `",
                        lhs,
                        "` of `",
                        of_const_name(eqn_thm),
                        "` does not apply to `",
                        e,
                        "`"
                    ),
                );
            }
            for h in &hyps {
                if is_assigned(m, h)? {
                    continue;
                }
                let h_type = get_mvar_type(m, h)?;
                if crate::simp::rewrite::is_eqn_thm_hypothesis(&h_type) {
                    or_else(
                        m,
                        |m| {
                            crate::meta::meta_tactic::assumption::exports::assumption(m, h.clone())
                                .map(drop)
                        },
                        |m| throw_error(m, m!("Failed to discharge `", of_goal(h), "`")),
                    )?;
                } else if crate::data::util::recognizers::is_eq(&h_type) {
                    or_else(
                        m,
                        |m| {
                            crate::meta::meta_tactic::assumption::exports::assumption(m, h.clone())
                                .map(drop)
                        },
                        |m| {
                            or_else(
                                m,
                                |m| {
                                    crate::meta::meta_tactic::refl::exports::refl(
                                        m,
                                        h.clone(),
                                        true,
                                    )
                                    .map(drop)
                                },
                                |m| throw_error(m, m!("Failed to resolve `", of_goal(h), "`")),
                            )
                        },
                    )?;
                } else if crate::data::util::recognizers::is_heq(&h_type) {
                    // Splitting may provide an `Eq` hypothesis where the matcher equation
                    // requires `HEq`.
                    or_else(
                        m,
                        |m| {
                            crate::meta::meta_tactic::assumption::exports::assumption(m, h.clone())
                                .map(drop)
                        },
                        |m| {
                            or_else(
                                m,
                                |m| {
                                    crate::meta::meta_tactic::refl::exports::hrefl(m, h.clone())
                                        .map(drop)
                                },
                                |m| {
                                    or_else(
                                        m,
                                        |m| {
                                            let h2 =
                                                crate::meta::meta_tactic::refl::heq_of_eq(m, h)?;
                                            crate::meta::meta_tactic::assumption::exports::assumption(
                                                m, h2,
                                            )
                                            .map(drop)
                                        },
                                        |m| {
                                            throw_error(
                                                m,
                                                m!("Failed to resolve `", of_goal(h), "`"),
                                            )
                                        },
                                    )
                                },
                            )
                        },
                    )?;
                }
            }
            let mut unassigned: Vec<MVarId> = Vec::new();
            for h in &hyps {
                if !is_assigned(m, h)? {
                    unassigned.push(h.clone());
                }
            }
            if !unassigned.is_empty() {
                return throw_error(
                    m,
                    m!(
                        "Not all hypotheses of `",
                        of_const_name(eqn_thm),
                        "` could be discharged: ",
                        goals_msg(&unassigned)
                    ),
                );
            }
            let rhs = instantiate_mvars(m, rhs);
            let proof = instantiate_mvars(m, proof);
            let proof = if is_heq {
                let p = proof.clone();
                lean_obj::except::try_catch(
                    m,
                    |m| crate::meta::app_builder::exports::mk_eq_of_heq(m, p.clone(), true),
                    |m, ex| {
                        throw_error(
                            m,
                            m!(
                                "Could not un-HEq `",
                                p,
                                "`:",
                                indent_d(crate::env::exception::to_message_data(ex)),
                                " "
                            ),
                        )
                    },
                )?
            } else {
                proof
            };
            Ok(result(rhs, Some(proof)))
        },
        true,
        "",
    )
}

/// `rwMatcher altIdx e`: the matcher application `e` rewritten with the congruence equation of
/// its alternative `altIdx`, or `e` unchanged without a proof.
pub fn rw_matcher(m: &mut MetaM<'_>, alt_idx: usize, e: &Expr) -> R<SimpResult> {
    {
        if is_app_of(e, PSUM_CASES_ON.get()) || is_app_of(e, PSIGMA_CASES_ON.get()) {
            let mut e = e.clone();
            loop {
                if let Some(e2) = crate::meta::whnf::exports::reduce_rec_matcher_q(m, &e)?.get() {
                    e = crate::data::vocab::expr2::head_beta(e2.clone());
                } else {
                    let e2 = crate::data::vocab::expr2::head_beta(e.clone());
                    if e != e2 {
                        e = e2;
                    } else {
                        break;
                    }
                }
            }
            return Ok(result(e, None));
        }
        if !crate::meta_match::match_::matcher_info::is_matcher_app_core(&m.env(), e) {
            trace(m, MATCH_DEBUG.get(), || {
                m!("Not a matcher application:", indent_expr(e))
            })?;
            return Ok(result(e.clone(), None));
        }
        let matcher_decl_name = const_name(get_app_fn(e)).expect("constName!").clone();
        let eqns = crate::meta_match::match_::match_eqs::exports::gen_match_congr_eqns_impl(
            m,
            matcher_decl_name.clone(),
        )?;
        if alt_idx >= eqns.len() {
            let n = eqns.len();
            trace(m, MATCH_DEBUG.get(), || {
                m!(
                    "When trying to reduce arm ",
                    alt_idx,
                    ", only ",
                    n,
                    " equations for ",
                    of_const_name(&matcher_decl_name)
                )
            })?;
            return Ok(result(e.clone(), None));
        }
        let eqn_thm = eqns.get(alt_idx).cloned().expect("in range");
        lean_obj::except::try_catch(
            m,
            |m| rw_matcher_core(m, e, &eqn_thm),
            |m, ex| {
                trace(m, MATCH_DEBUG.get(), || {
                    m!(
                        "Failed to apply ",
                        of_const_name(&eqn_thm),
                        ":",
                        indent_d(crate::env::exception::to_message_data(ex))
                    )
                })?;
                Ok(result(e.clone(), None))
            },
        )
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.rwIfWith", boxed)]
    pub fn rw_if_with(m: &mut MetaM<'_>, hc: Expr, e: Expr) -> R<SimpResult> {
        super::rw_if_with(m, &hc, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.rwMatcher", boxed)]
    pub fn rw_matcher(m: &mut MetaM<'_>, alt_idx: &lean_obj::Nat, e: Expr) -> R<SimpResult> {
        let alt_idx = alt_idx.clone();
        super::rw_matcher(m, small(&alt_idx), &e)
    }
}
