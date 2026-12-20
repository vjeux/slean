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
use lean_obj::{LeanStatic, Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::basic::{AbstractMVarsResult, AbstractMVarsResultApi};
use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, ResultApi, Step, StepApi};
use lean_types::monad::{MetaM, MetaSimpFamily, TacticM};
use lean_types::prelude::*;
use std::cell::RefCell;
use std::rc::Rc;

static KIND_PATTERN: LeanStatic<Name> = LeanStatic::new();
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

/// `PatternMatchState`.
#[derive(Clone, Debug)]
enum State {
    /// `(occs := *)`: the subgoals of the matches so far.
    All(Vec<MVarId>),
    /// `(occs := a₁ a₂ …)`: the subgoals with their position in the list, the number of matches
    /// so far, and the `(occurrence, position)` pairs not reached yet.
    Occs(Vec<(usize, MVarId)>, usize, Vec<(usize, usize)>),
}

impl State {
    fn is_done(&self) -> bool {
        match self {
            State::All(_) => false,
            State::Occs(_, _, remaining) => remaining.is_empty(),
        }
    }

    fn is_ready(&self) -> bool {
        match self {
            State::All(_) => true,
            State::Occs(_, idx, remaining) => remaining.first().is_some_and(|(i, _)| i == idx),
        }
    }

    fn skip(&mut self) {
        if let State::Occs(_, idx, _) = self {
            *idx += 1;
        }
    }

    fn accept(&mut self, g: MVarId) {
        match self {
            State::All(gs) => gs.push(g),
            State::Occs(gs, idx, remaining) => {
                if !remaining.is_empty() {
                    let (_, n) = remaining.remove(0);
                    gs.push((n, g));
                    *idx += 1;
                }
            }
        }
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
    state: &Rc<RefCell<State>>,
    e: &Expr,
) -> MetaResult<Step> {
    if state.borrow().is_done() {
        return Ok(Step::done(simp_result(e.clone(), None)));
    }
    let Some((e, extra_args)) = match_pattern(m, pattern, e)? else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    if !state.borrow().is_ready() {
        modify(state, State::skip);
        return Ok(Step::r#continue(lean_types::Option::none()));
    }
    let (rhs, new_goal) = mk_conv_goal_for(m, &e, names::anonymous())?;
    modify(state, |s| s.accept(new_goal.mvar_id().clone()));
    let mut proof = new_goal;
    for arg in &extra_args {
        proof = crate::meta::app_builder::exports::mk_congr_fun(m, proof, arg.clone())?;
    }
    Ok(Step::done(simp_result(
        crate::tactic::expr_util::mk_app_n(rhs, extra_args),
        Some(proof),
    )))
}

/// `state.modify f`. The source's state is an `IO.Ref`, which a native `simp` run that declines
/// puts back (spec 027 FR27), and its shadow puts forward again: this one's value goes back and
/// forth with it (a swap with the value saved).
fn modify(state: &Rc<RefCell<State>>, f: impl FnOnce(&mut State)) {
    let (mut saved, cell) = (state.borrow().clone(), state.clone());
    slean_rt::refs::on_rollback(move || std::mem::swap(&mut *cell.borrow_mut(), &mut saved));
    f(&mut state.borrow_mut());
}

/// `evalPattern`: `pattern (occs := …)? p`.
pub fn eval_pattern(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    with_main_context(t, |t| {
        if !syntax::is_node_of(stx, KIND_PATTERN.get(), 3) {
            return throw_unsupported_syntax();
        }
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
                let act = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                    0,
                    move |t, _| {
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
        let occs_opt = syntax::get_optional(&syntax::arg(stx, 1));
        let initial = match occs_opt {
            None => State::Occs(Vec::new(), 0, vec![(0, 0)]),
            Some(occs) => {
                let spec = syntax::arg(&occs, 3);
                let k = syntax::kind(&spec);
                if calls::name_beq(&k, KIND_OCCS_WILDCARD.get()) {
                    State::All(Vec::new())
                } else if calls::name_beq(&k, KIND_OCCS_INDEXED.get()) {
                    let mut ids = Vec::new();
                    for (i, id) in syntax::args(&syntax::arg(&spec, 0)).iter().enumerate() {
                        let n = calls::syntax_to_nat(id);
                        if n == 0 {
                            let msg = calls::string_to_message_data("positive integer expected");
                            return calls::throw_error_at(t.inner_mut().inner_mut(), id, msg);
                        }
                        ids.push((n - 1, i));
                    }
                    ids.sort_by_key(|(n, _)| *n);
                    if ids.windows(2).any(|w| w[0].0 == w[1].0) {
                        let msg = calls::string_to_message_data("occurrence list is not distinct");
                        return throw_error(t.inner_mut().inner_mut(), msg);
                    }
                    State::Occs(Vec::new(), 0, ids)
                } else {
                    return throw_unsupported_syntax();
                }
            }
        };
        let memoize = matches!(initial, State::All(_));
        let state = Rc::new(RefCell::new(initial));
        let m = t.inner_mut().inner_mut();
        let ctx = get_context(m)?;
        let ctx = crate::simp::types::exports::context_set_memoize(ctx, memoize);
        let (pat, st) = (pattern_a.clone(), state.clone());
        let pre_closure =
            Closure::from_monadic_fn_local::<MetaSimpFamily>(1, move |sm, mut args| {
                let e = Expr::from_obj(args.pop().expect("one argument"));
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
        let final_state = state.borrow().clone();
        let subgoals: Vec<MVarId> = match final_state {
            State::All(gs) if gs.is_empty() => {
                let msg = m!(
                    "`pattern` conv tactic failed, pattern was not found",
                    indent_expr(pattern_a.expr())
                );
                return throw_error(m, msg);
            }
            State::Occs(_, 0, _) => {
                let msg = m!(
                    "`pattern` conv tactic failed, pattern was not found",
                    indent_expr(pattern_a.expr())
                );
                return throw_error(m, msg);
            }
            State::All(gs) => gs,
            State::Occs(gs, idx, remaining) => {
                if let Some((i, _)) = remaining.last() {
                    let msg = m!(
                        "`pattern` conv tactic failed, pattern was found only ",
                        calls::string_to_message_data(&idx.to_string()),
                        " times but ",
                        calls::string_to_message_data(&(i + 1).to_string()),
                        " expected"
                    );
                    return throw_error(m, msg);
                }
                let mut gs = gs;
                gs.sort_by_key(|(n, _)| *n);
                gs.into_iter().map(|(_, g)| g).collect()
            }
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
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Conv.Pattern.0.Lean.Elab.Tactic.Conv.getContext", boxed, red_arg(x0 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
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
