//! `Lean.Elab.Tactic.AutoTry` (`Lean/Elab/Tactic/AutoTry.lean`): the auto-`try?` hook and its
//! `CommandElabM` drivers (`runMetaMInScope`, `collectTriggerPoints`,
//! `collectSuggestionsForGoal`, `emitAppendSuggestions`, `runReplaceTryOnGoal`,
//! `hasNonUnsolvedGoalError`, `autoTryHook`) and the `addLinter autoTryHook` initializer. The
//! syntax and message helpers are in `auto_try.rs`.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, PosRaw, PosRawApi, Syntax};
use lean_types::lean::core_m::ColdApi as _;
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::position::{FileMap, PositionApi};
use lean_types::lean::elab::command::Linter;
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::elab::tactic::auto_try::{
    Candidate, CandidateApi, TriggerKind, TriggerKindView,
};
use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::{BaseMessage, MessageData, MessageSeverity, NamingContext};

type Message = BaseMessage<MessageData>;
use lean_types::lean::metavar_context::MetavarContext;
use lean_types::lean::syntax::{Range, RangeApi};
use lean_types::monad::{CommandM, MetaM, TacticM, TermM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

use super::auto_try as helpers;

type R<T> = Result<T, Exception>;

crate::name! {
    AUTO_TRY = "autoTry",
    TACTIC_UNSOLVED_GOALS = "Tactic.unsolvedGoals",
    AUTO_TRY_ON_EMPTY_PROOF = "autoTry.onEmptyProof",
    TACTIC_TRY_ON_EMPTY_BY = "tactic.tryOnEmptyBy",
    AUTO_TRY_ON_UNSOLVED_GOAL = "autoTry.onUnsolvedGoal",
    AUTO_TRY_ON_SORRY = "autoTry.onSorry",
    DEBUG_AUTO_TRY_SHOW_EDITS = "debug.autoTry.showEdits",
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig",
    TRY_TRACE = "Lean.Parser.Tactic.tryTrace",
}

fn get_bool(opts: &Options, n: &Name) -> bool {
    crate::core::rt::options::get_bool(opts, n, false)
}

fn text(s: &str) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
}

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

/// `toMessageData n` of a `Nat` (`ofFormat (format n)`).
fn nat_msg(n: &Nat) -> MessageData {
    text(&n.to_string())
}

/// `toMessageData b` of a `Bool`.
fn bool_msg(b: bool) -> MessageData {
    text(if b { "true" } else { "false" })
}

// --- CommandElabM helpers -------------------------------------------------------------------

/// `getOptions` at `CommandElabM`: the scope's options.
fn cmd_options(m: &mut CommandM<'_>) -> Options {
    use crate::core::rt::log::LogM as _;
    m.log_options()
}

/// `isTracingEnabledFor cls` at `CommandElabM`: `checkTraceOption` with `inheritedTraceOptions`
/// and the scope's options.
fn cmd_tracing_enabled(m: &mut CommandM<'_>, cls: &Name) -> bool {
    let opts = cmd_options(m);
    if !opts.has_trace() {
        return false;
    }
    let inherited = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions is a reference")
    .get();
    crate::data::util::trace::check_trace_option(&Value::from_obj(inherited), &opts, cls.clone())
}

/// `trace[autoTry] msg` at `CommandElabM`.
fn cmd_trace(m: &mut CommandM<'_>, msg: impl FnOnce() -> MessageData) -> R<()> {
    if cmd_tracing_enabled(m, AUTO_TRY.get()) {
        crate::elab::syntax::add_trace_cmd(m, AUTO_TRY.get(), msg())?;
    }
    Ok(())
}

fn file_map(m: &CommandM<'_>) -> FileMap {
    use lean_types::lean::elab::command::ContextApi as _;
    m.ctx().file_map().clone()
}

fn get_pos_q(stx: &Syntax) -> Option<PosRaw> {
    slean_init::core_data::init::prelude::syntax_get_pos_q(stx, false)
        .get()
        .cloned()
}

fn pos_le(a: &PosRaw, b: &PosRaw) -> bool {
    a.byte_idx() <= b.byte_idx()
}

/// `Syntax.Range.contains r pos includeStop`.
fn range_contains(r: &Range, pos: &PosRaw, include_stop: bool) -> bool {
    pos_le(r.start(), pos)
        && if include_stop {
            pos_le(pos, r.stop())
        } else {
            pos.byte_idx() < r.stop().byte_idx()
        }
}

/// `Syntax.Range.includes super sub`.
fn range_includes(sup: &Range, sub: &Range) -> bool {
    pos_le(sup.start(), sub.start()) && pos_le(sub.stop(), sup.stop())
}

/// `m.data.hasTag (· == `Tactic.unsolvedGoals)`.
fn is_unsolved_goals(msg: &Message) -> bool {
    use lean_types::lean::message::BaseMessageApi as _;
    let p = Closure::from_fn_local(1, |mut args| {
        let n = Name::from_obj(args.pop().expect("one argument"));
        Obj::boxed(usize::from(crate::tactic::calls::name_beq(
            &n,
            TACTIC_UNSOLVED_GOALS.get(),
        )))
    });
    crate::data::vocab::message::has_tag(p.into_obj(), msg.data().clone())
}

fn is_error(msg: &Message) -> bool {
    use lean_types::lean::message::BaseMessageApi as _;
    matches!(msg.severity(), MessageSeverity::Error)
}

// --- runMetaMInScope ------------------------------------------------------------------------

mod core_imports {
    lean_obj::import! {
        /// `CoreM.toIO x ctx s` (erased type dropped).
        pub fn core_m_to_io(
            x: lean_obj::Obj,
            ctx: lean_obj::Obj,
            s: lean_obj::Obj,
        ) -> core::result::Result<lean_obj::Obj, lean_types::init::system::io_error::Error> =
            "l_Lean_Core_CoreM_toIO___redArg";
    }

    /// `Core.withOptionsUnrestricted f x` as a `CoreM` action.
    pub fn with_options_unrestricted(
        f: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> lean_obj::closure::Closure {
        {
            lean_obj::import! {
                pap fn p(f: lean_obj::Obj, x: lean_obj::Obj) -> lean_obj::closure::Closure =
                    "l_Lean_Core_withOptionsUnrestricted___redArg___boxed" / 5;
            }
            p(f, x)
        }
    }
}

/// `liftIO` at `CommandElabM`: an I/O error becomes an error at the command's reference.
fn lift_io<T>(
    m: &mut CommandM<'_>,
    r: Result<T, lean_types::init::system::io_error::Error>,
) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => {
            let r = crate::elab::command::get_ref(m)?;
            let s = slean_init::system::init::system::io_error::to_string(e);
            use lean_types::init::data::format::basic::{Format, FormatApi as _};
            Err(Exception::error(
                r,
                crate::data::vocab::message::message_of_format(Format::text(s)),
            ))
        }
    }
}

/// `runMetaMInScope env mctx lctx opts namingCtx x`: `x` run as `CoreM` from a fresh core
/// context (the command's file name, file map and cancel token; `namingCtx`'s namespace and open
/// declarations; `opts` through `withOptions`) and a fresh state on `env` (not exporting), its
/// messages and traces appended to the command's.
fn run_meta_m_in_scope<T: Value + 'static>(
    m: &mut CommandM<'_>,
    env: &LeanEnvironment,
    mctx: &MetavarContext,
    lctx: &LocalContext,
    opts: &Options,
    naming_ctx: &NamingContext,
    x: impl Fn(&mut MetaM<'_>) -> R<T> + 'static,
) -> R<T> {
    use lean_types::ProdApi as _;
    use lean_types::lean::core_m::{CacheApi as _, DeclNameGeneratorApi as _};
    use lean_types::lean::elab::command::ContextApi as _;
    use lean_types::lean::message::NamingContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let cmd_ctx = m.ctx().clone();
    let env = crate::env::environment::set_exporting(env.clone(), false);
    let empty_opts = crate::lean_globals::lean::data::options::EMPTY
        .get()
        .clone();
    let inherited = ::lean_obj::retype(
        slean_init::core_data::lean_std::data::hash_set::basic::hash_set_empty_with_capacity(
            ::lean_obj::retype_ref(slean_init::lean_globals::init::prelude::INST_B_EQ.get()),
            ::lean_obj::retype_ref(
                slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME.get(),
            ),
            &Nat::from_u64(8),
        ),
    );
    let cold = lean_types::lean::core_m::Cold::mk(
        cmd_ctx.file_name().clone(),
        cmd_ctx.file_map().clone(),
        empty_opts.clone(),
        Nat::from_u64(1000),
        naming_ctx.curr_namespace().clone(),
        naming_ctx.open_decls().clone(),
        Nat::from_u64(0),
        crate::env::core_m::get_max_heartbeats(&empty_opts),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        cmd_ctx.cancel_tk_q().clone(),
        inherited,
    );
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        Nat::from_u64(0),
        Syntax::missing(),
        crate::env::core_m::option_flags_of_options(&empty_opts),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    let empty_cache_map =
        || lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    let st = lean_types::lean::core_m::State::mk(env, slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&Nat::from_u64(1)), <lean_types::init::meta_types::NameGenerator as lean_types::init::meta_types::NameGeneratorApi>::mk(
            Name::str(Name::anonymous(), LString::new("_uniq")),
            Nat::from_u64(1),
        ), lean_types::lean::core_m::DeclNameGenerator::mk(
            Name::anonymous(),
            Nat::from_u64(1),
            List::nil(),
        ), <lean_types::lean::util::trace::TraceState as lean_types::lean::util::trace::TraceStateApi>::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), lean_types::lean::core_m::Cache::mk(empty_cache_map(), empty_cache_map()), lean_obj::Value::from_obj(lean_types::lean::core_m::RecordedDeps::mk(LArray::new(), crate::lean_globals::lean::data::options::EMPTY
                    .get()
                    .clone(), LArray::new(), Nat::from_u64(0), Nat::from_u64(0), Nat::from_u64(0), lean_obj::LArray::new(), lean_obj::LArray::new())
            .into_obj()), crate::lean_globals::lean::message::EMPTY.get().clone(), <lean_types::lean::elab::info_tree::types::InfoState as lean_types::lean::elab::info_tree::types::InfoStateApi>::mk(
            true,
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), LArray::new());
    // `Prod.fst <$> x.run { lctx } { mctx }`.
    let meta_ctx = {
        use lean_types::lean::meta::basic::ContextApi as _;
        crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
            .get()
            .clone()
            .with_lctx(lctx.clone())
    };
    let meta_st = {
        use lean_types::lean::meta::basic::StateApi as _;
        crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
            .get()
            .clone()
            .with_mctx(mctx.clone())
    };
    let core = Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(0, move |c, _| {
        use lean_obj::monad::MonadHandle as _;
        let (r, _) = lean_obj::monad::Layer::run(&meta_ctx, meta_st.clone(), c.reborrow(), |mm| {
            let mut mm = mm.reborrow();
            x(&mut mm)
        });
        r.map(Value::into_obj).map_err(Value::into_obj)
    });
    // `withOptions (fun _ => opts) core` (a fresh context records no dependencies).
    let opts = opts.clone();
    let f = Closure::from_fn_local(1, move |_| opts.clone().into_obj());
    let x = core_imports::with_options_unrestricted(f.into_obj(), core.into_obj());
    let r = core_imports::core_m_to_io(x.into_obj(), ctx.into_obj(), st.into_obj());
    let p = lift_io(m, r)?;
    let p = Prod::<Obj, lean_types::lean::core_m::State>::from_obj(p);
    let res = T::from_obj(p.fst().clone());
    let new_state = p.snd().clone();
    // `modify fun s => { s with messages := s.messages ++ newCoreState.messages,
    //   traceState.traces := s.traceState.traces ++ newCoreState.traceState.traces }`
    {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::util::trace::TraceStateApi as _;
        let new_msgs = new_state.messages().clone();
        let new_traces = new_state.trace_state().traces().clone();
        m.state().update(|s| {
            let msgs =
                crate::data::vocab::message::message_log_append(s.messages().clone(), new_msgs);
            let ts = s.trace_state().clone();
            let traces =
                crate::data::data::persistent_array::append(ts.traces().clone(), &new_traces);
            s.with_messages(msgs)
                .with_trace_state(ts.with_traces(traces))
        });
    }
    Ok(res)
}

// --- the drivers ----------------------------------------------------------------------------

/// `hasNonUnsolvedGoalError stx`: whether the message log has an error within `stx`'s range that
/// is not an "unsolved goals" error.
fn has_non_unsolved_goal_error(m: &mut CommandM<'_>, stx: &Syntax) -> R<bool> {
    use lean_types::lean::elab::command::StateApi as _;
    use lean_types::lean::message::BaseMessageApi as _;
    let Some(range) = crate::data::vocab::syntax::get_range_q(stx, false)
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    let fm = file_map(m);
    let msgs = m.with_state(|s| s.messages().clone());
    let all = crate::data::vocab::message::reported_plus_unreported(msgs);
    for msg in crate::data::data::persistent_array::to_array(&all).iter() {
        let pos = crate::data::data::position::of_position(&fm, msg.pos().clone());
        if range_contains(&range, &pos, true) && is_error(msg) && !is_unsolved_goals(msg) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `collectTriggerPoints cmd opts tree msgs`: the `sorry` triggers from the info tree's tactic
/// infos, then the unsolved-goal triggers from the message log (deduplicated by message range and
/// goal).
fn collect_trigger_points(
    m: &mut CommandM<'_>,
    cmd: &Syntax,
    opts: &Options,
    tree: &InfoTree,
    msgs: &lean_types::lean::data::persistent_array::PersistentArray<Message>,
) -> R<Vec<Candidate>> {
    use lean_types::lean::message::BaseMessageApi as _;
    let on_empty = get_bool(opts, AUTO_TRY_ON_EMPTY_PROOF.get())
        || get_bool(opts, TACTIC_TRY_ON_EMPTY_BY.get());
    let on_unsolved = get_bool(opts, AUTO_TRY_ON_UNSOLVED_GOAL.get());
    let on_sorry = get_bool(opts, AUTO_TRY_ON_SORRY.get());
    let mut acc: Vec<Candidate> = Vec::new();
    if on_sorry {
        let f = Closure::from_fn_local(3, |mut args| {
            use lean_types::lean::elab::info_tree::types::{
                CommandContextInfoApi as _, ContextInfo, ContextInfoApi as _, ElabInfoApi as _,
                Info, InfoView, TacticInfoApi as _,
            };
            let acc = args.pop().expect("acc");
            let info = Info::from_obj(args.pop().expect("info"));
            let ctx = ContextInfo::from_obj(args.pop().expect("ctx"));
            let InfoView::OfTacticInfo { i: tac_info } = info.view() else {
                return acc;
            };
            let stx = tac_info.to_elab_info().stx().clone();
            if !helpers::is_sorry_tactic(&stx) {
                return acc;
            }
            let Some(goal) = tac_info.goals_before().iter().next().cloned() else {
                return acc;
            };
            let cci = ctx.to_command_context_info();
            let naming_ctx = {
                use lean_types::lean::message::NamingContextApi as _;
                NamingContext::mk(cci.curr_namespace().clone(), cci.open_decls().clone())
            };
            let c = Candidate::mk(
                TriggerKind::sorry_tactic(),
                stx,
                cci.env().clone(),
                tac_info.mctx_before().clone(),
                cci.options().clone(),
                naming_ctx,
                goal,
            );
            LArray::<Candidate>::from_obj(acc).push(c).into_obj()
        });
        let init = LArray::<Candidate>::new().into_obj();
        let out = crate::elab::info_tree::util::fold_info(f.into_obj(), init, tree.clone());
        acc.extend(LArray::<Candidate>::from_obj(out).iter().cloned());
    }
    if on_unsolved || on_empty {
        let fm = file_map(m);
        let Some(cmd_range) = crate::data::vocab::syntax::get_range_q(cmd, true)
            .get()
            .cloned()
        else {
            return Ok(acc);
        };
        let mut seen: Vec<(Nat, Nat, Name)> = Vec::new();
        for msg in crate::data::data::persistent_array::to_array(msgs).iter() {
            if !is_error(msg) || !is_unsolved_goals(msg) {
                continue;
            }
            let Some(end_pos) = msg.end_pos().get().cloned() else {
                continue;
            };
            let msg_range = Range::mk(
                crate::data::data::position::of_position(&fm, msg.pos().clone()),
                crate::data::data::position::of_position(&fm, end_pos),
            );
            if !range_includes(&cmd_range, &msg_range) {
                continue;
            }
            let Some((body, insert_pos)) = helpers::find_tactic_seq_body(cmd, &msg_range) else {
                let (a, b) = (
                    msg_range.start().byte_idx().clone(),
                    msg_range.stop().byte_idx().clone(),
                );
                cmd_trace(m, || {
                    compose(
                        compose(
                            compose(
                                compose(
                                    text("no tacticSeq body found for unsolved-goals message at "),
                                    nat_msg(&a),
                                ),
                                text("-"),
                            ),
                            nat_msg(&b),
                        ),
                        text("; unrecognised seq variant?"),
                    )
                })?;
                continue;
            };
            let is_empty = get_pos_q(&body).is_none();
            if !(on_unsolved || (on_empty && is_empty)) {
                continue;
            }
            let r = helpers::mk_range_stx(&msg_range);
            let goals = helpers::collect_goals_and_ctx_from_message(msg.data());
            if goals.is_empty() {
                cmd_trace(m, || {
                    text(
                        "Tactic.unsolvedGoals message yielded no (msgCtx, namingCtx, goal) tuples; producer not following the `withContext`/`withNamingContext` contract?",
                    )
                })?;
            }
            for g in goals {
                use lean_types::ProdApi as _;
                use lean_types::lean::message::MessageDataContextApi as _;
                let msg_ctx = g.fst().clone();
                let naming_ctx = g.snd().fst().clone();
                let mvar_id = g.snd().snd().clone();
                let (a, b) = (
                    msg_range.start().byte_idx().clone(),
                    msg_range.stop().byte_idx().clone(),
                );
                let id = mvar_id.name().clone();
                if seen
                    .iter()
                    .any(|(x, y, n)| *x == a && *y == b && crate::tactic::calls::name_beq(n, &id))
                {
                    continue;
                }
                seen.push((a, b, id));
                acc.push(Candidate::mk(
                    TriggerKind::unsolved_goal(body.clone(), insert_pos.clone()),
                    r.clone(),
                    msg_ctx.env().clone(),
                    msg_ctx.mctx().clone(),
                    msg_ctx.opts().clone(),
                    naming_ctx,
                    mvar_id,
                ));
            }
        }
    }
    Ok(acc)
}

/// `e.isInterrupt || e.isMaxRecDepth`.
fn is_interrupt_or_max_rec_depth(e: &Exception) -> bool {
    crate::env::exception::is_interrupt(e) || crate::env::exception::is_max_rec_depth(e.clone())
}

/// `trace[autoTry] "<what> raised: {e.toMessageData}"` at `MetaM`/`TacticM`.
fn trace_raised<'a>(
    m: &mut impl crate::core::rt::trace::TraceM<'a>,
    what: &str,
    e: &Exception,
) -> R<()> {
    let e = e.clone();
    let what = what.to_string();
    crate::core::rt::trace::trace(m, AUTO_TRY.get(), move || {
        compose(
            text(&format!("{what} raised: ")),
            crate::env::exception::to_message_data(e),
        )
    })
}

/// The goal's declaration's local context, when the goal is declared in `mctx`.
fn goal_lctx(mctx: &MetavarContext, goal: &MVarId) -> Option<LocalContext> {
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    crate::data::vocab::metavar_context::find_decl_q(mctx, goal)
        .get()
        .map(|d| d.lctx().clone())
}

/// `collectSuggestionsForGoal c`: `Try.collectTryCoreSuggestions {}` on the goal inside its saved
/// scope, as a `TacticM` run on `[goal]` under `withSynthesize` and the goal's context; `#[]` when
/// `try?` or the elaboration fails (interrupts and the recursion limit are rethrown).
fn collect_suggestions_for_goal(m: &mut CommandM<'_>, c: &Candidate) -> R<Vec<Syntax>> {
    let Some(lctx) = goal_lctx(c.mctx(), c.goal()) else {
        return Ok(Vec::new());
    };
    let goal = c.goal().clone();
    let out: LArray<Syntax> = ::lean_obj::retype(run_meta_m_in_scope(
        m,
        c.env(),
        c.mctx(),
        &lctx,
        c.opts(),
        c.naming_ctx(),
        move |mm| {
            let goal = goal.clone();
            let go =
                Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(0, move |t, _| {
                    let goal = goal.clone();
                    let k = Closure::from_monadic_fn_local::<lean_types::monad::TermFamily>(
                        0,
                        move |t, _| {
                            term_run_tactic_act(t, &goal)
                                .map(Value::into_obj)
                                .map_err(Value::into_obj)
                        },
                    );
                    // `withSynthesize` (`postpone := .no`)
                    crate::elab::synthetic_m_vars::with_synthesize_imp(
                        t,
                        k.into_obj(),
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
                    )
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
                });
            let ctx = default_term_context();
            let s =
                crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                    .get()
                    .clone();
            match lean_obj::except::try_catch(
                mm,
                |mm| {
                    crate::elab::term::term_elab_m::term_elab_m_run(mm, go.into_obj(), ctx, s).map(
                        lean_obj::retype::<
                            _,
                            lean_types::Prod<
                                LArray<Syntax>,
                                lean_types::lean::elab::term::term_elab_m::TermState,
                            >,
                        >,
                    )
                },
                |_, e| Err(e),
            ) {
                Ok(p) => {
                    use lean_types::ProdApi as _;
                    Ok(p.fst().clone())
                }
                Err(e) => {
                    if is_interrupt_or_max_rec_depth(&e) {
                        return Err(e);
                    }
                    trace_raised(mm, "term elab", &e)?;
                    Ok(LArray::new())
                }
            }
        },
    )?);
    Ok(out.iter().cloned().collect())
}

/// `c.goal.withContext <| (tacticAct.run { elaborator := .anonymous }).run' { goals := [c.goal] }`
/// with `tacticAct := try Try.collectTryCoreSuggestions {} catch …`.
fn term_run_tactic_act(t: &mut TermM<'_>, goal: &MVarId) -> R<LArray<Syntax>> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::tactic::basic::ContextApi as _;
    use lean_types::lean::elab::term::term_elab_m::TacticStateApi as _;
    let tctx = lean_types::lean::elab::tactic::basic::Context::mk(Name::anonymous(), true);
    let tst = lean_types::lean::elab::term::term_elab_m::TacticState::mk(List::cons(
        goal.clone(),
        List::nil(),
    ));
    with_mvar_context_term(t, goal, |t| {
        let (r, _) = lean_obj::monad::Layer::run(&tctx, tst.clone(), t.reborrow(), |tm| {
            let mut tm: TacticM<'_> = tm.reborrow();
            tactic_act(&mut tm)
        });
        r
    })
}

/// `try Try.collectTryCoreSuggestions {} catch e => …` (TacticM's backtracking `try`/`catch`).
fn tactic_act(t: &mut TacticM<'_>) -> R<LArray<Syntax>> {
    use crate::tactic::runtime::TacticOps as _;
    t.try_catch_restore(
        |t| {
            let cfg = crate::tactic_meta::elab::tactic::r#try::default_try_config();
            let v = crate::tactic_meta::elab::tactic::r#try::collect_try_core_suggestions(t, &cfg)?;
            Ok(LArray::from_vec(
                v.into_iter().map(|s| s.raw().clone()).collect(),
            ))
        },
        |t, e| {
            if is_interrupt_or_max_rec_depth(&e) {
                return Err(e);
            }
            trace_raised(t, "try?", &e)?;
            Ok(LArray::new())
        },
    )
}

/// `emitAppendSuggestions tacticSeq ref insertPos suggs cmdLine`: a "Try this:"/"Try these:"
/// message whose edits append each suggestion after `tacticSeq` (separator first).
fn emit_append_suggestions(
    m: &mut CommandM<'_>,
    tactic_seq: &Syntax,
    r: &Syntax,
    insert_pos: &PosRaw,
    suggs: &[Syntax],
    cmd_line: &Nat,
) -> R<()> {
    use lean_types::lean::meta::try_this::{SuggestionApi as _, SuggestionTextApi as _};
    if suggs.is_empty() {
        return Ok(());
    }
    let fm = file_map(m);
    let sep = helpers::compute_append_sep(tactic_seq, &fm);
    let orig_span = helpers::mk_empty_range_stx(insert_pos);
    let show_edits = get_bool(&cmd_options(m), DEBUG_AUTO_TRY_SHOW_EDITS.get());
    let mut formatted = Vec::new();
    for tac in suggs {
        let tac2 = tac.clone();
        let fmt: lean_types::init::data::format::basic::Format = lift_core(m, move |c| {
            crate::pp::pretty_printer::entries2::pp_tactic(
                c,
                lean_types::init::prelude::TSyntax::from_obj(tac2.clone().into_obj()),
            )
        })?;
        let clean_text = slean_init::core_data::init::data::format::basic::pretty(
            fmt,
            &Nat::from_u64(120),
            Nat::from_u64(0),
            Nat::from_u64(0),
        );
        let edit_text = LString::new(&format!("{}{}", sep.as_str(), clean_text.as_str()));
        if show_edits {
            let pos = crate::data::data::position::to_position(fm.clone(), insert_pos);
            // `pos.line - cmdLine + 1` (natural subtraction)
            let d_line = pos.line().sub(cmd_line).add(&Nat::from_u64(1));
            let rep = slean_init::core_data::init::data::repr::string_quote(edit_text.clone());
            let msg = compose(
                compose(
                    compose(
                        compose(
                            compose(
                                compose(text("autoTry edit: insert "), text(rep.as_str())),
                                text(" at +"),
                            ),
                            nat_msg(&d_line),
                        ),
                        text(":"),
                    ),
                    nat_msg(pos.column()),
                ),
                text(""),
            );
            crate::elab::log_at::log_info_at_cmd(m, r, msg)?;
        }
        let title = Closure::from_fn_with(vec![clean_text.clone().into_obj()], 1, |caps, _| {
            let t = LString::cast_ref(&caps[0]);
            LString::new(&format!("Try this: {}", t.as_str())).into_obj()
        });
        formatted.push(lean_types::lean::meta::try_this::Suggestion::mk(
            lean_types::lean::meta::try_this::SuggestionText::string(edit_text),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::none(),
            lean_types::Option::some(crate::data::vocab::message_format::of_syntax(tac.clone())),
            lean_types::Option::some(title.into_obj()),
        ));
    }
    let r = r.clone();
    lift_core::<Obj>(m, move |c| {
        let res = if formatted.len() == 1 {
            crate::tactic_meta::meta::tactic::try_this::add_suggestion(
                c,
                &r,
                formatted[0].clone(),
                lean_types::Option::some(orig_span.clone()),
                &LString::new("Try this:"),
                lean_types::Option::none(),
                lean_types::lean::meta::hint::DiffGranularity::None,
                crate::lean_globals::lean::message::NIL.get().clone(),
            )
        } else {
            crate::tactic_meta::meta::tactic::try_this::add_suggestions(
                c,
                &r,
                &LArray::from_vec(formatted.clone()),
                lean_types::Option::some(orig_span.clone()),
                &LString::new("Try these:"),
                lean_types::Option::none(),
                lean_types::lean::meta::hint::DiffGranularity::None,
                crate::lean_globals::lean::message::NIL.get().clone(),
            )
        };
        res.map(|()| Obj::boxed(0))
    })
    .map(drop)
}

/// `runReplaceTryOnGoal c`: `try?` elaborated against the goal (it emits its own "Try this:"
/// replacing the `sorry` at `c.ref`).
fn run_replace_try_on_goal(m: &mut CommandM<'_>, c: &Candidate) -> R<()> {
    let Some(lctx) = goal_lctx(c.mctx(), c.goal()) else {
        return Ok(());
    };
    let (goal, r) = (c.goal().clone(), c.r#ref().clone());
    let _: lean_types::Boxed<bool> = run_meta_m_in_scope(
        m,
        c.env(),
        c.mctx(),
        &lctx,
        c.opts(),
        c.naming_ctx(),
        move |mm| {
            let (goal, r) = (goal.clone(), r.clone());
            let res = lean_obj::except::try_catch(
                mm,
                move |mm| {
                    // `(tactic| try?)`
                    let q = crate::tactic::quote::Q::new(mm.inner().ctx());
                    let opt_config = q.node_of(OPT_CONFIG.get(), vec![q.null(vec![])]);
                    let try_stx = q.node_of(TRY_TRACE.get(), vec![q.atom("try?"), opt_config]);
                    with_ref_meta(mm, &r, |mm| {
                        let ctx = default_term_context();
                        let s =
                            crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
                                .get()
                                .clone();
                        crate::tactic_meta::elab::tactic::meta::run_tactic(
                            mm, &goal, &try_stx, ctx, s,
                        )
                        .map(drop)
                    })
                },
                |_, e| Err(e),
            );
            match res {
                Ok(()) => Ok(lean_types::Boxed::new(true)),
                Err(e) => {
                    if is_interrupt_or_max_rec_depth(&e) {
                        return Err(e);
                    }
                    trace_raised(mm, "try?", &e)?;
                    Ok(lean_types::Boxed::new(true))
                }
            }
        },
    )?;
    Ok(())
}

/// `autoTryHook.run stx` (inside `withSetOptionIn`).
fn run(m: &mut CommandM<'_>, stx: &Syntax) -> R<()> {
    use lean_types::lean::elab::command::StateApi as _;
    let opts = cmd_options(m);
    let on_empty = get_bool(&opts, AUTO_TRY_ON_EMPTY_PROOF.get())
        || get_bool(&opts, TACTIC_TRY_ON_EMPTY_BY.get());
    let on_unsolved = get_bool(&opts, AUTO_TRY_ON_UNSOLVED_GOAL.get());
    let on_sorry = get_bool(&opts, AUTO_TRY_ON_SORRY.get());
    if !(on_empty || on_unsolved || on_sorry) {
        return Ok(());
    }
    if has_non_unsolved_goal_error(m, stx)? {
        cmd_trace(m, || text("skipping: command has non-unsolved-goal errors"))?;
        return Ok(());
    }
    cmd_trace(m, || {
        compose(
            compose(
                compose(
                    compose(
                        compose(
                            compose(text("running: onEmpty="), bool_msg(on_empty)),
                            text(" onUnsolved="),
                        ),
                        bool_msg(on_unsolved),
                    ),
                    text(" onSorry="),
                ),
                bool_msg(on_sorry),
            ),
            text(""),
        )
    })?;
    let fm = file_map(m);
    let cmd_line = {
        let p = get_pos_q(stx).unwrap_or_else(|| PosRaw::mk(Nat::from_u64(0)));
        crate::data::data::position::to_position(fm.clone(), &p)
            .line()
            .clone()
    };
    let msgs = m.with_state(|s| s.messages().clone());
    let msgs = crate::data::vocab::message::reported_plus_unreported(msgs);
    let trees = crate::elab::linter::rt_helpers::get_info_trees(m)?;
    for tree in crate::data::data::persistent_array::to_array(&trees).iter() {
        let candidates = collect_trigger_points(m, stx, &opts, tree, &msgs)?;
        let n = Nat::from_u64(candidates.len() as u64);
        cmd_trace(m, || {
            compose(compose(text("trigger points: "), nat_msg(&n)), text(""))
        })?;
        for c in &candidates {
            if !helpers::single_goal_at_insert_pos(tree, &fm, c) {
                cmd_trace(m, || {
                    text(
                        "suppressed: InfoView at insert point does not show exactly one goal state with one goal",
                    )
                })?;
                continue;
            }
            match c.kind().view() {
                TriggerKindView::UnsolvedGoal {
                    tactic_seq,
                    insert_pos,
                } => {
                    let (tactic_seq, insert_pos) = (tactic_seq.clone(), insert_pos.clone());
                    let suggs = collect_suggestions_for_goal(m, c)?;
                    emit_append_suggestions(
                        m,
                        &tactic_seq,
                        c.r#ref(),
                        &insert_pos,
                        &suggs,
                        &cmd_line,
                    )?;
                }
                _ => run_replace_try_on_goal(m, c)?,
            }
        }
    }
    Ok(())
}

/// `autoTryHook : Linter`: `run := withSetOptionIn fun stx => …`, named by its declaration.
pub fn auto_try_hook() -> Linter {
    use lean_types::lean::elab::command::LinterApi as _;
    let inner = Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        Vec::new(),
        1,
        |m, _, mut args| {
            let stx = Syntax::from_obj(args.pop().expect("one argument"));
            run(m, &stx)
                .map(|()| Obj::boxed(0))
                .map_err(Value::into_obj)
        },
    );
    let run = Closure::from_monadic_fn_with::<lean_types::monad::CommandFamily>(
        vec![inner.into_obj()],
        1,
        |m, caps, mut args| {
            let stx = Syntax::from_obj(args.pop().expect("one argument"));
            crate::elab::linter::basic::with_set_option_in(m, &caps[0], stx)
                .map_err(Value::into_obj)
        },
    );
    Linter::mk(run.into_obj(), auto_try_hook_name())
}

/// `builtin_initialize addLinter autoTryHook`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.2389746878._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_linter() -> Result<(), lean_types::init::system::io_error::Error> {
    crate::elab::command::add_linter(auto_try_hook()).map(drop)
}

/// Entries for the generated exports (`ports.txt`).
pub mod entries {
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.autoTryHook",
        module = "Lean.Elab.Tactic.AutoTry"
    )]
    pub fn auto_try_hook() -> lean_types::lean::elab::command::Linter {
        crate::tactic_meta::init_ports();
        super::auto_try_hook()
    }
}

/// `mvarId.withContext x` at `TermElabM`.
fn with_mvar_context_term<T>(
    t: &mut TermM<'_>,
    g: &MVarId,
    f: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    use crate::meta::basic::MetaOps as _;
    use crate::meta::term::TermOps as _;
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::MetavarDeclApi as _;
    let meta = t.inner_mut();
    let d = meta.get_mvar_decl(g)?;
    let ctx = meta
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    t.with_meta_ctx(&ctx, f)
}

/// The default `Term.Context` (`{}`, as `TermElabM.run` takes it): every field at its default
/// (Lean/Elab/Term/TermElabM.lean, `structure Context`).
fn default_term_context() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    lean_types::lean::elab::term::term_elab_m::Context::mk(
        lean_types::Option::none(),
        List::nil(),
        true,
        true,
        lean_types::Option::none(),
        // `autoBoundImplicitForbidden := fun _ => false`
        Closure::from_fn_with(Vec::new(), 1, |_, _| Obj::boxed(0)).into_obj(),
        TreeMap::<Name, Name>::empty().into_obj(),
        TreeMap::<Name, lean_types::lean::expr::Expr>::empty().into_obj(),
        true,
        true,
        false,
        false,
        false,
        false,
        lean_types::Option::none(),
        true,
        false,
        LArray::new(),
    )
}

/// `liftCoreM x` at `CommandElabM`.
fn lift_core<T: Value>(
    m: &mut CommandM<'_>,
    f: impl Fn(&mut lean_types::monad::CoreM<'_>) -> R<T> + 'static,
) -> R<T> {
    let x = Closure::from_monadic_fn_local::<lean_types::monad::CoreFamily>(0, move |c, _| {
        f(c).map(Value::into_obj).map_err(Value::into_obj)
    });
    crate::elab::command::lift_core_m(m, x.into_obj()).map(T::from_obj)
}

/// `withRef ref x` in `MetaM`: `x` with Core's reference at `ref` when it has a position.
fn with_ref_meta<T>(m: &mut MetaM<'_>, r: &Syntax, f: impl FnOnce(&mut MetaM<'_>) -> T) -> T {
    use lean_types::lean::core_m::ContextApi as _;
    let core_ctx = m.inner().ctx().clone();
    let new_ref = slean_init::core_data::init::prelude::replace_ref(r, core_ctx.r#ref());
    let core_ctx = core_ctx.with_ref(new_ref);
    m.with_inner(|core| core.rebind(&core_ctx), f)
}

/// `decl_name%` of the private `autoTryHook`:
/// `_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.autoTryHook`.
fn auto_try_hook_name() -> Name {
    let m = ["_private", "Lean", "Elab", "Tactic", "AutoTry"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    ["Lean", "Elab", "Tactic", "AutoTry", "autoTryHook"]
        .iter()
        .fold(Name::num(m, Nat::from_u64(0)), |p, s| {
            Name::str(p, LString::new(s))
        })
}
