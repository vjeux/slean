//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Trace.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), the part without syntax quotations: `withTracing`.
//!
//! Stay Lean's: `symInit` and `evalFinishTrace`, which build the `grind` script they suggest from
//! quotations.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::tactic_meta::grind_elab::runtime::{Res, with_ctx};
use lean_obj::{Obj, Value};
use lean_types::init::grind::config::ConfigApi;
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::elab::tactic::grind::basic::ContextApi;
use lean_types::lean::meta::tactic::grind::types::ContextApi as GrindContextApi;
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

/// `withTracing x`: `x` with grind's `trace` configuration on.
pub fn with_tracing<R>(
    t: &mut GrindTacticM<'_>,
    x: impl FnOnce(&mut GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    let c = t.ctx().clone();
    let gctx = c.ctx().clone();
    let config = gctx.config().clone().with_trace(true);
    let c = c.with_ctx(gctx.with_config(config));
    with_ctx(t, &c, x)
}

/// The export of `withTracing`: `x` is the Lean closure.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Trace.0.Lean.Elab.Tactic.Grind.withTracing", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn entry_with_tracing(t: &mut GrindTacticM<'_>, x: Obj) -> Res<Obj> {
    let x = lean_obj::closure::Closure::from_obj(x);
    with_tracing(t, |t| {
        x.call(t, vec![])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

crate::name! {
    TACTIC_HYGIENIC = "tactic.hygienic",
    K_SYM_INTROS = "Lean.Parser.Tactic.Grind.symIntros",
    K_SYM_BY_CONTRA = "Lean.Parser.Tactic.Grind.symByContra",
    K_NULL = "null",
}

/// `symInit goal`: in `sym =>` mode, the introductions, proof by contradiction and
/// internalization `grind =>` performs on entry, with the `intros`/`by_contra` steps they amount
/// to (for the script `finish?` suggests).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Trace.0.Lean.Elab.Tactic.Grind.symInit",
    boxed
)]
pub fn sym_init(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> Res<
    lean_types::Prod<
        lean_types::List<lean_types::init::prelude::TSyntax>,
        lean_types::lean::meta::tactic::grind::types::Goal,
    >,
> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::sym::grind::IntrosResultView;
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let mut seq: Vec<lean_types::init::prelude::TSyntax> = Vec::new();
    let mut goal = goal;
    let opts = g
        .inner()
        .inner()
        .inner()
        .inner()
        .ctx()
        .to_cold()
        .options()
        .clone();
    let hygienic = crate::core::rt::options::get_bool(&opts, TACTIC_HYGIENIC.get(), true);
    let r = crate::sym::grind::entry_goal_intros(
        g.inner_mut().inner_mut(),
        goal.clone(),
        lean_obj::LArray::new(),
        hygienic,
    )?;
    if let IntrosResultView::Goal { goal: goal_new, .. } = r.view() {
        let goal_new = goal_new.clone();
        goal = crate::sym::grind::entry_goal_internalize_all(g, goal_new)?;
        // `(grind| intros)`
        let q = crate::tactic_meta::grind_elab::quote::Quote::new(
            g.inner().inner().inner().inner().ctx(),
        );
        let tac = q.node(
            K_SYM_INTROS.get(),
            vec![q.atom("intros"), q.node(K_NULL.get(), vec![])],
        );
        seq.push(lean_types::init::prelude::TSyntax::from_obj(tac.into_obj()));
    }
    let meta = g.inner_mut().inner_mut().inner_mut();
    let target = meta.get_mvar_decl(goal.mvar_id())?.r#type().clone();
    if !crate::data::vocab::expr2::is_false(target.clone()) {
        let mvar_id = if crate::meta::infer_type::exports::is_prop(meta, target)? {
            goal.mvar_id().clone()
        } else {
            crate::tactic::meta::tactic::apply::exports::exfalso(meta, goal.mvar_id().clone())?
        };
        if let Some(mvar_id) = crate::grind::util::mvar_id_by_contra_q(meta, mvar_id)?
            .get()
            .cloned()
        {
            let r = crate::meta::meta_tactic::intro::exports::intro1(meta, mvar_id)?;
            let mvar_id = r.snd().clone();
            goal = crate::sym::grind::entry_goal_internalize_all(g, goal.with_mvar_id(mvar_id))?;
            // `(grind| by_contra)`
            let q = crate::tactic_meta::grind_elab::quote::Quote::new(
                g.inner().inner().inner().inner().ctx(),
            );
            let tac = q.node(K_SYM_BY_CONTRA.get(), vec![q.atom("by_contra")]);
            seq.push(lean_types::init::prelude::TSyntax::from_obj(tac.into_obj()));
        }
    }
    Ok(lean_types::Prod::new(lean_types::List::from_vec(seq), goal))
}

crate::name! {
    K_GRIND_SEQ = "Lean.Parser.Tactic.Grind.grindSeq",
    CAT_GRIND = "grind",
}

/// `{ suggestion := .tsyntax (kind := k) tac }`.
fn suggestion(
    k: &lean_types::init::prelude::Name,
    tac: lean_types::init::prelude::TSyntax,
) -> lean_types::lean::meta::try_this::Suggestion {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    Suggestion::mk(
        SuggestionText::tsyntax(k.clone(), tac),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    )
}

/// `evalFinishTrace`: `finish? items* only? [params,*]?`, `finish` that suggests the tactic
/// script it found (the step sequence and/or a `finish only [...]` call), each checked to replay
/// at the original goal.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.finishTrace",
    decl = "_private.Lean.Elab.Tactic.Grind.Trace.0.Lean.Elab.Tactic.Grind.evalFinishTrace",
    lean_src = "Lean/Elab/Tactic/Grind/Trace.lean:48"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Trace.0.Lean.Elab.Tactic.Grind.evalFinishTrace",
    boxed
)]
pub fn eval_finish_trace(
    t: &mut GrindTacticM<'_>,
    stx: lean_types::init::prelude::Syntax,
) -> Res<()> {
    use crate::tactic::syntax::{arg, args, num_args};
    use lean_types::init::prelude::{Syntax, TSyntax};
    use lean_types::lean::elab::tactic::grind::basic::ContextApi as _;
    use lean_types::lean::meta::tactic::grind::types::{ActionResultView, GoalApi as _};
    // `(grind| finish? $[$configItems]* $[only%$only]? $[[$params?,*]]?)`
    let config_items = args(&arg(&stx, 1));
    let only = num_args(&arg(&stx, 2)) != 0;
    let opt = arg(&stx, 3);
    // `params?.getD {}` seen as `TSyntaxArray`: the elements at even positions.
    let ps: Vec<TSyntax> = if num_args(&opt) == 0 {
        Vec::new()
    } else {
        args(&arg(&opt, 1))
            .iter()
            .step_by(2)
            .map(|s| TSyntax::from_obj(s.clone().into_obj()))
            .collect()
    };
    let ps = lean_obj::LArray::from_vec(ps);
    crate::tactic_meta::grind_elab::config::with_config_items(t, config_items, move |t| {
        let preserved = crate::tactic_meta::grind_elab::param::get_preserved_params(
            crate::tactic_meta::grind_elab::runtime::term(t),
            &ps,
        )?;
        let goal0 = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
        let saved0 = crate::tactic_meta::grind_elab::basic::lift_grind_m(t, |g| {
            crate::grind::action::save_state(g)
        })?;
        let params = t.ctx().params().clone();
        let ps_obj = ps.clone().into_obj();
        crate::tactic_meta::grind_elab::param::with_params(t, params, &ps_obj, only, move |t| {
            // `Action.mkFinish` (an `IO` action lifted into the tactic monad)
            let a = match crate::grind::finish::entry_mk_finish(
                crate::lean_globals::lean::meta::tactic::grind::finish::MAX_ITERATIONS_DEFAULT
                    .get()
                    .clone(),
            ) {
                Ok(a) => a,
                Err(err) => {
                    // `liftIOCore`: `Exception.error ref (toString err)`, no message context.
                    let msg = slean_init::system::init::system::io_error::to_string(err);
                    let r = crate::tactic_meta::grind_elab::runtime::core_ctx(t)
                        .r#ref()
                        .clone();
                    return Err(<lean_types::lean::exception::Exception as lean_types::lean::exception::ExceptionApi>::error(
                        r,
                        crate::data::vocab::message_format::string_to_message_data_port(msg),
                    ));
                }
            };
            let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
            let params = t.ctx().params().clone();
            let sym = t.ctx().sym();
            let stx = stx.clone();
            let (preserved, saved0, goal0) = (preserved.clone(), saved0.clone(), goal0.clone());
            let solved = with_tracing(t, move |t| {
                crate::tactic_meta::grind_elab::basic::lift_grind_m(t, move |g| {
                    let (init_seq, goal2) = if sym {
                        let r = sym_init(g, goal)?;
                        (r.fst().clone(), r.snd().clone())
                    } else {
                        (lean_types::List::nil(), goal)
                    };
                    let r = crate::grind::action::entry_run(g, goal2, a.clone())?;
                    match r.view() {
                        ActionResultView::Closed { seq } => {
                            let mut all: Vec<TSyntax> = init_seq.iter().cloned().collect();
                            all.extend(seq.iter().cloned());
                            let seq = lean_types::List::from_vec(all);
                            let finish_tac = crate::grind::collect_params::mk_finish_tactic(
                                g.inner_mut().inner_mut().inner_mut().inner_mut(),
                                seq.clone(),
                                &preserved,
                            )?;
                            let seq_tac = lean_obj::retype::<_, lean_types::init::prelude::TSyntax>(
                                crate::grind::action::entry_mk_grind_seq(seq.clone()),
                            );
                            let mut suggestions = Vec::new();
                            if crate::grind::action::entry_check_seq_at(
                                g,
                                lean_types::Option::some(saved0.clone()),
                                goal0.clone(),
                                seq.clone(),
                            )? {
                                suggestions.push(suggestion(K_GRIND_SEQ.get(), seq_tac.clone()));
                            }
                            if crate::grind::action::entry_check_seq_at(
                                g,
                                lean_types::Option::some(saved0.clone()),
                                goal0.clone(),
                                lean_types::List::cons(finish_tac.clone(), lean_types::List::nil()),
                            )? {
                                suggestions.push(suggestion(CAT_GRIND.get(), finish_tac));
                            }
                            if suggestions.is_empty() {
                                let next = crate::grind::action::entry_mk_grind_next(
                                    g.inner_mut().inner_mut().inner_mut().inner_mut(),
                                    seq,
                                )?;
                                let next = Syntax::from_obj(next.into_obj());
                                crate::core::rt::log::log_warning(
                                    g,
                                    m!(
                                        "generated tactic cannot close the goal",
                                        crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(&next)),
                                        "\nInitial goal\n",
                                        <lean_types::lean::message::MessageData as lean_types::lean::message::MessageDataApi>::of_goal(goal0.mvar_id().clone())
                                    ),
                                )?;
                                suggestions = vec![suggestion(K_GRIND_SEQ.get(), seq_tac)];
                            }
                            let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
                            if suggestions.len() == 1 {
                                crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                                    core,
                                    stx.clone(),
                                    suggestions.remove(0),
                                    lean_types::Option::none(),
                                    lean_obj::LString::new("Try this:"),
                                    lean_types::Option::none(),
                                    lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                                    crate::lean_globals::lean::message::NIL.get().clone(),
                                )?;
                            } else {
                                crate::tactic_meta::meta::tactic::try_this::exports::add_suggestions(
                                    core,
                                    stx.clone(),
                                    lean_obj::LArray::from_vec(suggestions),
                                    lean_types::Option::none(),
                                    lean_obj::LString::new("Try these:"),
                                    &lean_types::Option::none(),
                                    lean_types::Option::none(),
                                    lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                                    crate::lean_globals::lean::message::NIL.get().clone(),
                                )?;
                            }
                            Ok(true)
                        }
                        ActionResultView::Stuck { gs } => {
                            let Some(goal) = gs.iter().next().cloned() else {
                                return crate::tactic::meta::tactic::util::throw_error(
                                    g.inner_mut().inner_mut().inner_mut(),
                                    m!("`finish?` failed, but resulting goal is not available"),
                                );
                            };
                            let result = crate::grind::main_run::mk_result(
                                g,
                                &params,
                                lean_types::Option::some(goal),
                            )?;
                            let meta = g.inner_mut().inner_mut().inner_mut();
                            let msg = crate::grind::main_result::entry_result_to_message_data(
                                meta, result,
                            )?;
                            crate::tactic::meta::tactic::util::throw_error(
                                meta,
                                m!("`finish?` failed\n", msg),
                            )
                        }
                        _ => unreachable!("an ActionResult"),
                    }
                })
            })?;
            if solved {
                crate::tactic_meta::grind_elab::basic::replace_main_goal(
                    t,
                    lean_types::List::nil(),
                )?;
            }
            Ok(())
        })
    })
}
