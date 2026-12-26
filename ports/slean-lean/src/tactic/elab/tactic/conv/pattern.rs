//! `Lean.Elab.Tactic.Conv.Pattern` (`Lean/Elab/Tactic/Conv/Pattern.lean`): `pattern p` and
//! `pattern (occs := …) p` in `conv` mode, matching with `Simp.main` and a `pre` method.

use crate::core::rt::message::indent_expr;
use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal, with_main_context};
use crate::tactic::elab::tactic::conv::basic::{get_lhs, get_rhs, mk_conv_goal_for};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::{TacticCtxOps, TacticResult};
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LeanStatic, Nat, Obj, Value};
use lean_types::List;
use lean_types::containers::ListView;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::conv::pattern::{
    PatternMatchState as State, PatternMatchStateView as StateView,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::basic::{AbstractMVarsResult, AbstractMVarsResultApi};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi, Step, StepApi};
use lean_types::monad::{MetaM, MetaSimpFamily, TacticM};
use lean_types::prelude::*;

static KIND_PATTERN: LeanStatic<Name> = LeanStatic::new();
static KIND_OCCS: LeanStatic<Name> = LeanStatic::new();
static KIND_OCCS_WILDCARD: LeanStatic<Name> = LeanStatic::new();
static KIND_OCCS_INDEXED: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_PATTERN.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "pattern"]));
    KIND_OCCS.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "occs"]));
    KIND_OCCS_WILDCARD.set(dotted(&[
        "Lean",
        "Parser",
        "Tactic",
        "Conv",
        "occsWildcard",
    ]));
    KIND_OCCS_INDEXED.set(dotted(&["Lean", "Parser", "Tactic", "Conv", "occsIndexed"]));
}

/// `matchPattern? pattern e`: `e`, or an application prefix of it, defeq to the pattern (at
/// reducible transparency, in a new metavariable context depth), with the remaining arguments.
pub fn match_pattern(
    m: &mut MetaM<'_>,
    pattern: &AbstractMVarsResult,
    e: &Expr,
) -> MetaResult<Option<(Expr, Vec<Expr>)>> {
    m.with_new_mctx_depth(false, |m| {
        let opened =
            crate::meta::abstract_mvars::exports::open_abstract_mvars_result(m, pattern.clone())?;
        let pattern = opened.snd().snd().clone();
        m.with_transparency(crate::meta::basic::TransparencyMode::Reducible, |m| {
            match_go(m, &pattern, e)
        })
    })
}

/// `matchPattern?.go? e`.
fn match_go(m: &mut MetaM<'_>, pattern: &Expr, e: &Expr) -> MetaResult<Option<(Expr, Vec<Expr>)>> {
    let hi_e = crate::core::head_index::to_head_index(e.clone());
    let hi_p = crate::core::head_index::to_head_index(pattern.clone());
    if !::lean_types::lean::head_index::lean_inst_beq_head_index_beq::<crate::data::derive_rt::Rt>(
        &hi_e, &hi_p,
    ) {
        return Ok(None);
    }
    if calls::is_def_eq_guarded(m, pattern.clone(), e.clone())? {
        return Ok(Some((e.clone(), Vec::new())));
    }
    if let ExprView::App { r#fn, arg } = e.view() {
        return Ok(match_go(m, pattern, r#fn)?.map(|(f, mut extra)| {
            extra.push(arg.clone());
            (f, extra)
        }));
    }
    Ok(None)
}

/// `state.isDone`: no match is of interest any more.
fn is_done(state: &State) -> bool {
    matches!(state.view(), StateView::Occs { remaining, .. } if remaining.is_nil())
}

/// `state.isReady`: the next match is of interest.
fn is_ready(state: &State) -> bool {
    match state.view() {
        StateView::Occs { idx, remaining, .. } => match remaining.view() {
            ListView::Cons { head, .. } => head.fst() == idx,
            _ => false,
        },
        _ => true,
    }
}

/// `state.skip`: past a match that isn't of interest.
fn skip(state: State) -> State {
    match state.view() {
        StateView::Occs {
            subgoals,
            idx,
            remaining,
        } => State::occs(subgoals.clone(), idx.add(&Nat::small(1)), remaining.clone()),
        _ => state,
    }
}

/// `state.accept g`: `g`, a match's goal, with the match's place in the list of occurrences.
fn accept(g: MVarId, state: State) -> State {
    match state.view() {
        StateView::All { subgoals } => State::all(subgoals.clone().push(g)),
        StateView::Occs {
            subgoals,
            idx,
            remaining,
        } => match remaining.view() {
            ListView::Cons { head, tail } => State::occs(
                subgoals
                    .clone()
                    .push(lean_types::Prod::new(head.snd().clone(), g)),
                idx.add(&Nat::small(1)),
                tail.clone(),
            ),
            _ => state,
        },
        _ => state,
    }
}

fn simp_result(expr: Expr, proof: Option<Expr>) -> SimpResult {
    SimpResult::mk(
        expr,
        match proof {
            Some(p) => lean_types::Option::some(p),
            None => lean_types::Option::none(),
        },
        true,
    )
}

/// `pre pattern state e` (a `Simproc`).
fn pre(
    m: &mut MetaM<'_>,
    pattern: &AbstractMVarsResult,
    state: &LeanRef<State>,
    e: &Expr,
) -> MetaResult<Step> {
    if is_done(&state.get()) {
        return Ok(Step::done(simp_result(e.clone(), None)));
    }
    let Some((e, extra_args)) = match_pattern(m, pattern, e)? else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    if !is_ready(&state.get()) {
        state.modify(skip);
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    let (rhs, new_goal) = mk_conv_goal_for(m, &e, names::anonymous())?;
    state.modify(|s| accept(new_goal.mvar_id().clone(), s));
    let mut proof = new_goal;
    for arg in &extra_args {
        proof = crate::meta::app_builder::exports::mk_congr_fun(m, proof, arg.clone())?;
    }
    Ok(Step::done(simp_result(
        crate::tactic::expr_util::mk_app_n(rhs, extra_args),
        Some(proof),
    )))
}

/// `evalPattern`: `pattern (occs := …)? p`.
pub fn eval_pattern(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        // `(conv| pattern $[(occs := $occs)]? $p)`
        let (true, Some(occs)) = (
            syntax::is_of_kind(stx, KIND_PATTERN.get()),
            syntax::match_optional_kind(&syntax::arg(stx, 1), KIND_OCCS.get()),
        ) else {
            return throw_unsupported_syntax();
        };
        let p = syntax::arg(stx, 2);
        // The pattern, elaborated without error recovery or instance failures, its metavariables
        // abstracted, the elaborator state put back.
        use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
        let term_ctx = t
            .inner()
            .ctx()
            .clone()
            .with_ignore_tc_failures(true)
            .with_err_to_sorry(false);
        let p2 = p.clone();
        let pattern_a: AbstractMVarsResult =
            ::lean_obj::retype(t.with_term_ctx_tactic(&term_ctx, |t| {
                let p3 = p2.clone();
                let act = Closure::monadic_over::<lean_types::monad::TermFamily, _>(
                    p3,
                    0,
                    move |t, p3, _| {
                        let r: MetaResult<AbstractMVarsResult> = (|| {
                            let e = crate::tactic::elab::tactic::rcases::with_ref_term_pub(
                                t,
                                &p3,
                                |t| {
                                    crate::elab::term::term_elab_m::elab_term(
                                        t,
                                        p3.clone(),
                                        lean_types::Option::none(),
                                        true,
                                        true,
                                    )
                                },
                            )?;
                            crate::meta::abstract_mvars::exports::abstract_mvars(
                                t.inner_mut(),
                                e,
                                true,
                            )
                        })();
                        r.map(|a| a.into_obj()).map_err(|e| e.into_obj())
                    },
                );
                crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(
                    t.inner_mut(),
                    act.into_obj(),
                )
                .map(AbstractMVarsResult::from_obj)
            })?);
        let lhs = get_lhs(t)?;
        let initial = match occs {
            None => occurrences(vec![(Nat::small(0), 0)]),
            Some(occs) => {
                let spec = syntax::arg(&occs, 3);
                let k = syntax::kind(&spec);
                if k == *KIND_OCCS_WILDCARD.get() {
                    State::all(LArray::new())
                } else if k == *KIND_OCCS_INDEXED.get() {
                    let mut ids = Vec::new();
                    for (i, id) in syntax::args(&syntax::arg(&spec, 0)).iter().enumerate() {
                        let n = calls::syntax_to_nat(id);
                        if n.is_zero() {
                            let msg = calls::string_to_message_data("positive integer expected");
                            return calls::throw_error_at(t.inner_mut().inner_mut(), id, msg);
                        }
                        ids.push((n.sub(&Nat::small(1)), i));
                    }
                    slean_base::sort::qsort(&mut ids, |(a, _), (b, _)| a < b);
                    if ids.windows(2).any(|w| w[0].0 == w[1].0) {
                        let msg = calls::string_to_message_data("occurrence list is not distinct");
                        return throw_error(t.inner_mut().inner_mut(), msg);
                    }
                    occurrences(ids)
                } else {
                    return throw_unsupported_syntax();
                }
            }
        };
        let memoize = matches!(initial.view(), StateView::All { .. });
        let state = LeanRef::alloc(initial);
        let m = t.inner_mut().inner_mut();
        let ctx = get_context(m)?;
        let ctx = crate::simp::types::exports::context_set_memoize(ctx, memoize);
        let held = (pattern_a.clone(), state.as_obj().clone());
        let pre_closure =
            Closure::monadic_over::<MetaSimpFamily, _>(held, 1, |sm, (pat, st), mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
                let st = LeanRef::new(st).expect("the state's reference");
                pre(sm.inner_mut().inner_mut(), &pat, &st, &e)
                    .map(|s| s.into_obj())
                    .map_err(|e: Exception| e.into_obj())
            });
        let methods = calls::simp_methods(Some(pre_closure.into_obj()), None);
        let stats =
            crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get()
                .clone();
        let r = crate::simp::main::exports::main(m, lhs, ctx, stats, methods)?;
        let result = r.fst().clone();
        let final_state = state.get();
        let found = match final_state.view() {
            StateView::All { subgoals } => !subgoals.is_empty(),
            StateView::Occs { idx, .. } => !idx.is_zero(),
            StateView::_Phantom(..) => unreachable!(),
        };
        if !found {
            let msg = m!(
                "`pattern` conv tactic failed, pattern was not found",
                indent_expr(pattern_a.expr())
            );
            return throw_error(m, msg);
        }
        let subgoals: Vec<MVarId> = match final_state.view() {
            StateView::All { subgoals } => subgoals.iter().cloned().collect(),
            StateView::Occs {
                subgoals,
                idx,
                remaining,
            } => {
                if let Some(last) = remaining.iter().last() {
                    let expected = last.fst().add(&Nat::small(1));
                    let msg = m!(
                        "`pattern` conv tactic failed, pattern was found only ",
                        calls::string_to_message_data(&idx.to_string()),
                        " times but ",
                        calls::string_to_message_data(&expected.to_string()),
                        " expected"
                    );
                    return throw_error(m, msg);
                }
                let mut gs: Vec<_> = subgoals.iter().cloned().collect();
                slean_base::sort::qsort(&mut gs, |a, b| a.fst() < b.fst());
                gs.iter().map(|g| g.snd().clone()).collect()
            }
            StateView::_Phantom(..) => unreachable!(),
        };
        let rhs = get_rhs(t)?;
        let m = t.inner_mut().inner_mut();
        calls::assign(m, rhs.mvar_id(), result.expr().clone());
        let proof = crate::simp::types::exports::result_get_proof(m, result)?;
        let g = get_main_goal(t)?;
        calls::assign(t.inner_mut().inner_mut(), &g, proof);
        replace_main_goal(t, &List::from_vec(subgoals))
    })
}

/// `.occs #[] 0 ids`, where `ids` has each occurrence with its place in the list.
fn occurrences(ids: Vec<(Nat, usize)>) -> State {
    let ids = ids.into_iter();
    let ids = ids.map(|(n, i)| lean_types::Prod::new(n, Nat::from_u64(i as u64)));
    State::occs(LArray::new(), Nat::small(0), List::from_vec(ids.collect()))
}

/// `getContext` (private): `Simp.mkContext (simpTheorems := {}) (congrTheorems := ← getSimpCongrTheorems)
/// (config := Simp.neutralConfig)`.
fn get_context(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    let congr =
        crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
    Ok(crate::simp::types::mk_context(
        m,
        slean_init::lean_globals::init::meta_types::NEUTRAL_CONFIG
            .get()
            .clone(),
        lean_obj::LArray::new(),
        congr,
        crate::data::data::options::empty(),
    ))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `getContext` (private).
    pub fn get_context(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        crate::tactic::init_ports();
        super::get_context(m)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.Conv.pattern",
        decl = "Lean.Elab.Tactic.Conv.evalPattern",
        lean_src = "Lean/Elab/Tactic/Conv/Pattern.lean:105",
        range = "105:50-142:31",
        selection = "105:54-105:65"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.evalPattern", boxed)]
    pub fn eval_pattern(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_pattern(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Conv.matchPattern?", boxed)]
    pub fn match_pattern_q(
        m: &mut MetaM<'_>,
        pattern: AbstractMVarsResult,
        e: Expr,
    ) -> MetaResult<lean_types::Option<lean_types::Prod<Expr, lean_obj::LArray<Expr>>>> {
        crate::tactic::init_ports();
        Ok(match super::match_pattern(m, &pattern, &e)? {
            Some((x, extra)) => lean_types::Option::some(lean_types::Prod::new(
                x,
                lean_obj::LArray::from_vec(extra),
            )),
            None => lean_types::Option::none(),
        })
    }

    #[allow(dead_code)]
    fn _obj(o: Obj) -> Obj {
        o
    }
}
