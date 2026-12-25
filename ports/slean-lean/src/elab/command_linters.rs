//! Port of the linter runners of Lean v4.35.0's `src/Lean/Elab/Command.lean` (Copyright
//! Microsoft Corporation, Apache 2.0). Covers `runLinters`, `runModuleLinters`,
//! `runStatefulLinters`, `initialLinterStates` and `prevLinterStatesTask`, plus the
//! `withTraceNode` and `profileitM` they run under, at `CommandElabM`. Module handed to meta-match
//! by frontend (Dec 11).
//!
//! Each linter runs on the command's state and gets back the state it started from, keeping only
//! the messages and traces it added. A linter's exception (an interrupt excepted, as
//! `Command.tryCatch` does) is logged as "linter `n` failed: …". Its info trees and
//! code-quality entries are collected for the promises the caller passed.

use lean_obj::closure::{Closure, est_out};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Shared, Value};
use lean_types::Boxed;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::command::{
    Linter, LinterApi, ModuleLinter, ModuleLinterApi, State, StateApi,
};

use crate::core::rt::log::LogM as _;
use crate::core::rt::trace::TraceResultKind;
use crate::elab::port_util::text;
use lean_types::lean::elab::info_tree::types::InfoState;
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::util::trace::{TraceElem, TraceElemApi, TraceStateApi};
use lean_types::monad::{CommandFamily, CommandM};
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

fn name(parts: &[&str]) -> Name {
    crate::elab::options::name_of(parts)
}

static ELAB_LINT: LeanLazy<Name> = LeanLazy::new(|| name(&["Elab", "lint"]));

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

// ---- `withTraceNode` and `profileitM` at `CommandElabM` ----

/// `getOptionsUnrestricted` (`getOptions`): the current scope's options.
fn options(m: &mut CommandM<'_>) -> R<Options> {
    Ok(m.log_options())
}

fn traces(m: &CommandM<'_>) -> PersistentArray<TraceElem> {
    m.with_state(|s| s.trace_state().traces().clone())
}

/// `modifyTraces f`: the trace array taken out of the state, so `f` may push in place, and put
/// back.
fn modify_traces(
    m: &mut CommandM<'_>,
    f: impl FnOnce(PersistentArray<TraceElem>) -> PersistentArray<TraceElem>,
) {
    m.state().update(|s| {
        let ts = s.trace_state().clone();
        let s = s.with_trace_state(lean_types::lean::util::trace::TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ));
        let t = ts.traces().clone();
        let ts = ts.with_traces(::lean_obj::retype(
            crate::data::data::persistent_array::empty(),
        ));
        s.with_trace_state(ts.with_traces(f(t)))
    });
}

/// `isTracingEnabledFor cls`: `checkTraceOption` with `inheritedTraceOptions` (the `MonadTrace
/// CommandElabM` default) and the scope's options.
pub(crate) fn is_tracing_enabled_for(opts: &Options, cls: &Name) -> bool {
    if !opts.has_trace() {
        return false;
    }
    let inherited = LeanRef::<Obj>::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions is a reference")
    .get();
    crate::data::util::trace::check_trace_option(&Value::from_obj(inherited), opts, cls.clone())
}

fn now(opts: &Options) -> f64 {
    if crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::trace::TRACE_PROFILER_USE_HEARTBEATS.get(),
    ) {
        crate::core::rt::imports::get_num_heartbeats()
            .to_small()
            .unwrap_or(usize::MAX) as f64
    } else {
        crate::core::rt::imports::mono_nanos_now() as f64 / 1_000_000_000.0
    }
}

/// `addMessageContext msg` (`addMessageContextPartial`).
fn add_message_context(m: &mut CommandM<'_>, msg: MessageData) -> R<MessageData> {
    m.log_add_message_context(msg)
}

/// `withTraceNode cls msg k collapsed tag` at `CommandElabM`: runs `k`; when `cls` is traced (or
/// the profiler is on and `k` took long enough), the traces `k` adds become the children of a node
/// whose message `msg` builds from `k`'s outcome.
pub fn with_trace_node<T>(
    m: &mut CommandM<'_>,
    cls: &Name,
    result: impl FnOnce(&R<T>) -> TraceResultKind,
    msg: impl FnOnce(&mut CommandM<'_>, &R<T>) -> R<MessageData>,
    k: impl FnOnce(&mut CommandM<'_>) -> R<T>,
    collapsed: bool,
    tag: &str,
) -> R<T> {
    let opts = options(m)?;
    if !opts.has_trace() {
        return k(m);
    }
    let cls_enabled = is_tracing_enabled_for(&opts, cls);
    let profiler = crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::util::trace::TRACE_PROFILER.get(),
    );
    if !(cls_enabled || profiler) {
        return k(m);
    }
    // `getResetTraces`.
    let old = traces(m);
    modify_traces(m, |_| {
        ::lean_obj::retype(crate::data::data::persistent_array::empty())
    });
    let start = now(&opts);
    let res = k(m);
    let stop = now(&opts);
    let above = profiler
        && stop - start > crate::data::util::trace::profiler_threshold_unit_adjusted(&opts);
    if !(cls_enabled || above) {
        modify_traces(m, |t| crate::data::data::persistent_array::append(old, &t));
        return res;
    }
    let r = m.ctx().r#ref().clone();
    // `try msg res catch _ => …`, through `MonadAlwaysExcept`: Lean catches every exception here.
    let message = match msg(m, &res) {
        Ok(msg) => msg,
        Err(_) => text("<exception thrown while producing trace node message>"),
    };
    let (start, stop) = if profiler { (start, stop) } else { (0.0, 0.0) };
    let data = TraceData::mk(
        cls.clone(),
        lean_types::Option::some(Boxed::new(result(&res))),
        start,
        stop,
        collapsed,
        LString::new(tag),
    );
    // `addTraceNode oldTraces data ref msg`.
    let children = crate::data::data::persistent_array::to_array(&traces(m));
    let mut msgs = LArray::new();
    for e in children.iter() {
        msgs = msgs.push(e.msg().clone());
    }
    let node = add_message_context(m, MessageData::trace(data, message, msgs))?;
    modify_traces(m, |_| {
        crate::data::data::persistent_array::push(old, TraceElem::mk(r, node))
    });
    res
}

/// `profileitM Exception category (← getOptions) x` at `CommandElabM`.
fn profileit<T: Value>(
    m: &mut CommandM<'_>,
    category: &str,
    x: impl Fn(&mut CommandM<'_>) -> R<T> + 'static,
) -> R<T> {
    let opts = options(m)?;
    let (action, _scope_action) =
        crate::elab::scoped::scoped_monadic_fn::<CommandFamily>(0, move |m, _| {
            x(m).map(|v| lean_types::Option::some(v).into_obj())
                .map_err(|e| e.into_obj())
        });
    let n = <CommandM<'static> as lean_obj::monad::MonadHandle>::ARGS;
    let (bind, _scope_bind) = crate::elab::scoped::scoped_fn(n + 1, move |mut args| {
        args.pop();
        est_out(Ok(action.apply(args)))
    });
    let eio = bind
        .call(m, Vec::new())
        .unwrap_or_else(|_| unreachable!("a partial application"));
    let r: R<lean_types::Option<T>> =
        ::lean_obj::retype_result(crate::data::util::profile::profileit_io_unsafe(
            &LString::new(category),
            &opts,
            eio,
            Name::anonymous(),
        ));
    r.map(|o| o.get().cloned().expect("the action's value"))
}

// ---- the linter runners ----

use crate::elab::linter_registries::Registry;

/// The command's environment (whose imports' linters run: spec 011 FR32).
fn env_of(m: &mut CommandM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    m.with_state(|s| s.env().clone())
}

/// Restore `saved` after a linter run, keeping only the messages and traces added by the linter.
fn restore_after_linter(m: &mut CommandM<'_>, saved: lean_types::lean::elab::command::State) {
    let cur = m.get_state();
    // `saved` itself, not a copy: when the linter replaced the state, nothing else holds it
    let restored = saved
        .with_messages(cur.messages().clone())
        .with_trace_state(cur.trace_state().clone());
    m.state().set(restored);
}

/// The `try act catch ex => match ex with | .error ref msg => logException (.error ref (what ++
/// msg)) | .internal _ _ => logException ex` of a linter's run (`Command.tryCatch`: an
/// interrupt is not caught).
fn run_logging(
    m: &mut CommandM<'_>,
    what: impl FnOnce() -> MessageData,
    act: impl FnOnce(&mut CommandM<'_>) -> R<Obj>,
    on_error: impl FnOnce(&mut CommandM<'_>) -> R<Obj>,
) -> R<Obj> {
    match act(m) {
        Ok(v) => Ok(v),
        Err(ex) if crate::env::exception::is_interrupt(&ex) => Err(ex),
        Err(ex) => {
            let ex = match ex.view() {
                ExceptionView::Error { r#ref, msg } => {
                    Exception::error(r#ref.clone(), compose(what(), msg.clone()))
                }
                _ => ex,
            };
            crate::core::rt::log::log_exception(m, &ex)?;
            on_error(m)
        }
    }
}

fn unit(_: &mut CommandM<'_>) -> R<Obj> {
    Ok(Obj::boxed(0))
}

/// `runLinters stx` (v4.33.1).
pub fn run_linters(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    profileit(m, "linting", move |m| {
        let stx = stx.clone();
        with_trace_node(
            m,
            ELAB_LINT.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(text("running linters")),
            |m| {
                let env = env_of(m);
                let linters: LArray<Linter> = Registry::Linters.visible_array(&env);
                let _ = crate::elab::info_tree::batch::next_linter_epoch();
                let proof_cache_mark = crate::elab::proof_cache::linters_mark(m);
                // spec 023 FR8: when tracing is off and the command is not wrapped in
                // `set_option ... in` (and no unknown `linter.*` set option is enabled), skip
                // built-in linters whose option is `false` without state save/restore or closure
                // dispatch. (Not in a state without scopes: there each linter's question for its options has
                // Lean's report that there's none.)
                let cmd_opts = m.with_state(|s| {
                    let innermost = s.scopes().iter().next();
                    innermost.map(|scope| scope.opts().clone())
                });
                let has_trace = cmd_opts.as_ref().is_some_and(|opts| opts.has_trace());
                let skip_by = cmd_opts.filter(|opts| {
                    !has_trace
                        && !crate::elab::info_tree::batch::stx_is_set_option_in(&stx)
                        && !crate::elab::info_tree::batch::has_unknown_true_linter_opt(opts)
                });
                let main_mod = skip_by.is_some().then(|| {
                    crate::env::environment::main_module(&m.with_state(|s| s.env().clone()))
                });
                for linter in linters.iter() {
                    let n = linter.name().clone();
                    if let (Some(opts), Some(mm)) = (&skip_by, &main_mod)
                        && crate::elab::info_tree::batch::builtin_linter_enabled(&n, opts, mm)
                            == Some(false)
                    {
                        continue;
                    }
                    // built only when a trace option is set: the node reads it only then
                    let tag = has_trace.then(|| {
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            n.clone(),
                            true,
                        )
                    });
                    with_trace_node(
                        m,
                        ELAB_LINT.get(),
                        crate::core::rt::trace::default_trace_result,
                        |_, _| {
                            Ok(compose(
                                text("running linter: "),
                                crate::data::vocab::message_format::of_const_name_port(
                                    n.clone(),
                                    false,
                                ),
                            ))
                        },
                        |m| {
                            let saved = m.get_state();
                            let r = run_logging(
                                m,
                                || {
                                    compose(
                                        compose(
                                            text("linter "),
                                            crate::data::vocab::message_format::of_const_name_port(
                                                n.clone(),
                                                false,
                                            ),
                                        ),
                                        text(" failed: "),
                                    )
                                },
                                |m| {
                                    Closure::cast_ref(linter.run())
                                        .call(m, vec![stx.clone().into_obj()])
                                        .map_err(Exception::from_obj)
                                },
                                unit,
                            );
                            restore_after_linter(m, saved);
                            r.map(drop)
                        },
                        true,
                        tag.as_ref().map_or("", |t| t.as_str()),
                    )?;
                }
                crate::elab::proof_cache::after_linters(m, &stx, proof_cache_mark);
                Ok(())
            },
            true,
            "",
        )?;
        Ok(Obj::boxed(0))
    })
    .map(drop)
}

/// `runModuleLinters cmds`.
pub fn run_module_linters(m: &mut CommandM<'_>, cmds: LArray<Syntax>) -> R<()> {
    profileit(m, "module linting", move |m| {
        let cmds = cmds.clone();
        with_trace_node(
            m,
            ELAB_LINT.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(text("running module linters")),
            |m| {
                let env = env_of(m);
                let linters: LArray<ModuleLinter> = Registry::Module.visible_array(&env);
                for linter in linters.iter() {
                    let n = linter.name().clone();
                    // built only when a trace option is set: the node reads it only then
                    let tag = options(m)?.has_trace().then(|| {
                        slean_init::core_data::init::data::to_string::name::name_to_string(
                            n.clone(),
                            true,
                        )
                    });
                    with_trace_node(
                        m,
                        ELAB_LINT.get(),
                        crate::core::rt::trace::default_trace_result,
                        |_, _| {
                            Ok(compose(
                                text("running module linter: "),
                                crate::data::vocab::message_format::of_const_name_port(
                                    n.clone(),
                                    false,
                                ),
                            ))
                        },
                        |m| {
                            let saved = m.get_state();
                            let r = run_logging(
                                m,
                                || {
                                    compose(
                                        compose(
                                            text("module linter "),
                                            crate::data::vocab::message_format::of_const_name_port(
                                                n.clone(),
                                                false,
                                            ),
                                        ),
                                        text(" failed: "),
                                    )
                                },
                                |m| {
                                    Closure::cast_ref(linter.run())
                                        .call(m, vec![cmds.clone().into_obj()])
                                        .map_err(Exception::from_obj)
                                },
                                unit,
                            );
                            restore_after_linter(m, saved);
                            r.map(drop)
                        },
                        true,
                        tag.as_ref().map_or("", |t| t.as_str()),
                    )?;
                }
                Ok(())
            },
            true,
            "",
        )?;
        Ok(Obj::boxed(0))
    })
    .map(drop)
}

// ---- the asynchronous runners ----

/// `Elab.async.get (← getOptions)`.
fn elab_async(m: &mut CommandM<'_>) -> R<bool> {
    Ok(crate::data::data::options::get(
        &options(m)?,
        crate::lean_globals::lean::core_m::R_ASYNC.get(),
    ))
}

type SnapshotTask = lean_types::lean::language::basic::SnapshotTask<SnapshotTree>;
use lean_types::lean::language::basic::SnapshotTree;

/// `{ stx? := none, cancelTk?, task }` (the reporting range `defaultReportingRange none`).
fn snapshot_task(
    cancel_tk_q: lean_types::Option<lean_types::init::system::cancel_token::CancelToken>,
    task: lean_types::Task<SnapshotTree>,
) -> SnapshotTask {
    SnapshotTask::mk(
        lean_types::Option::none(),
        crate::elab::language::basic::default_reporting_range(&lean_types::Option::none()),
        cancel_tk_q,
        task,
    )
}

/// The snapshot tree the asynchronous linters see: the command's snapshot tasks and, when the
/// command reports its elaboration as a snapshot, that snapshot (`elabSnap.new.result!` mapped
/// through `toSnapshotTree`), under an empty node described by `desc`.
fn linted_tree(m: &mut CommandM<'_>, desc: &str) -> SnapshotTree {
    use lean_types::lean::elab::command::ContextApi as _;
    let mut snaps = m.with_state(|s| s.snapshot_tasks().clone());
    if let Some(elab_snap) = m.ctx().snap_q().get() {
        let t = slean_init::system::init::system::promise::result_bang(::lean_obj::retype_ref(
            elab_snap.new(),
        ));
        let f = Closure::from_fn_with(vec![], 1, |_, args| {
            crate::elab::language::basic::to_snapshot_tree(
                Value::from_obj(
                    crate::lean_globals::lean::language::basic::INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT
                        .get()
                        .clone()
                        .into_obj(),
                ),
                args.into_iter().next().expect("the snapshot"),
            )
            .into_obj()
        });
        let mapped = lean_types::Task::from_obj(imports_task::task_map_core(
            f.into_obj(),
            t.into_obj(),
            0,
            1,
            0,
        ));
        snaps = snaps.push(snapshot_task(lean_types::Option::none(), mapped));
    }
    let element = lean_types::lean::language::basic::Snapshot::mk(
        LString::new(desc),
        crate::elab::language::basic::diagnostics_empty(),
        lean_types::Option::none(),
        lean_types::lean::util::trace::TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    );
    SnapshotTree::mk(element, snaps)
}

mod imports_task {
    lean_obj::import! {
        /// `Task.map f t prio sync` (lean.h's inline `lean_task_map`: not kept alive).
        pub fn task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    }
}

/// The asynchronous linters' first steps: the messages of the linted tree (already reported) added
/// to the state, and the info state the elaboration left installed.
fn install_tree_messages(m: &mut CommandM<'_>, tree: &SnapshotTree, info_st: InfoState) {
    use lean_types::lean::language::basic::DiagnosticsApi as _;
    let mut messages = crate::lean_globals::lean::message::EMPTY.get().clone();
    for s in crate::elab::language::basic::get_all(tree.clone()).iter() {
        messages = crate::data::vocab::message::message_log_append(
            messages,
            s.diagnostics().msg_log().clone(),
        );
    }
    let messages = crate::data::vocab::message::mark_all_reported(messages);
    m.state().update(|s| {
        let all = crate::data::vocab::message::message_log_append(s.messages().clone(), messages);
        s.with_messages(all).with_info_state(info_st)
    });
}

/// The state [`run_linters_async`] starts from, in what it changes of it: with this, a state after it is turned
/// back ([`before_linters`]).
struct LintersFrom {
    ngen: Shared<lean_types::init::meta_types::NameGenerator>,
    aux_decl_ngen: Shared<lean_types::lean::core_m::DeclNameGenerator>,
    next_macro_scope: Shared<Nat>,
    tasks: usize,
    messages: Shared<Nat>,
}

/// How many messages `s` holds.
fn messages_in(s: &State) -> Nat {
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    use lean_types::lean::message::MessageLogApi as _;
    let log = s.messages();
    let (reported, unreported) = (log.reported().size(), log.unreported().size());
    reported.add(unreported)
}

impl LintersFrom {
    fn of(s: &State) -> LintersFrom {
        LintersFrom {
            ngen: Shared::new(s.ngen().clone()),
            aux_decl_ngen: Shared::new(s.aux_decl_n_gen().clone()),
            next_macro_scope: Shared::new(s.next_macro_scope().clone()),
            tasks: s.snapshot_tasks().len(),
            messages: Shared::new(messages_in(s)),
        }
    }
}

/// spec 043 FR21: a command's last state `s` as it was when its linters were about to be started (`from`:
/// [`slean_record::Linted::from`]): without their task. (Up to v4.33 the linters' info trees are nobody's.) `None`
/// when the command left anything else after that.
pub(crate) fn before_linters(s: &State, from: &(dyn std::any::Any + Send + Sync)) -> Option<State> {
    let from = from.downcast_ref::<LintersFrom>()?;
    let tasks = s.snapshot_tasks();
    if tasks.len() != from.tasks + 1 || messages_in(s) != *from.messages.get() {
        return None;
    }
    let tasks = LArray::from_vec(tasks.iter().take(from.tasks).cloned().collect());
    Some(
        s.clone()
            .with_snapshot_tasks(tasks)
            .with_ngen(from.ngen.get().clone())
            .with_aux_decl_n_gen(from.aux_decl_ngen.get().clone())
            .with_next_macro_scope(from.next_macro_scope.get().clone()),
    )
}

/// `runLintersAsync stx cmds` (v4.33.1): the linters on `stx`, and after a terminal command the
/// module linters on `cmds` (the module's commands), synchronously when `Elab.async` is off (the
/// environment kept), else as a snapshot task once the command's info trees and snapshots are
/// complete.
pub fn run_linters_async(m: &mut CommandM<'_>, stx: Syntax, cmds: LArray<Syntax>) -> R<()> {
    const DESC: &str = "Lean.Elab.Command.runLintersAsync";
    let module = crate::parser::safe::entries2::is_terminal_command(stx.clone()).then_some(cmds);
    if !elab_async(m)? {
        crate::env::monad_env::without_modifying_env(m, |m| {
            run_linters(m, stx.clone())?;
            if let Some(cmds) = &module {
                run_module_linters(m, cmds.clone())?;
            }
            Ok(())
        })?;
        return Ok(());
    }
    // spec 043 FR21: a part of its own of the command's recording
    let apart = slean_record::begin_linters(stx.as_obj(), || {
        m.with_state(|s| std::sync::Arc::new(LintersFrom::of(s)))
    });
    let tree = linted_tree(m, DESC);
    let tree_task = crate::elab::language::basic::wait_all(tree.clone());
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let act = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![
            tree.into_obj(),
            stx.into_obj(),
            lean_types::Option::from_option(module).into_obj(),
            Obj::boxed(usize::from(apart)),
        ],
        1,
        |m, caps, mut args| {
            let info_st = InfoState::from_obj(args.pop().expect("the info state"));
            let apart = caps[3].unbox();
            let lint = |m: &mut CommandM<'_>| -> R<()> {
                install_tree_messages(m, SnapshotTree::cast_ref(&caps[0]), info_st);
                run_linters(m, Syntax::from_obj(caps[1].take()))?;
                match lean_types::Option::<LArray<Syntax>>::cast_ref(&caps[2]).get() {
                    Some(cmds) => run_module_linters(m, cmds.clone()),
                    None => Ok(()),
                }
            };
            let r = match apart {
                Some(0) => lint(m),
                _ => slean_record::in_linters(|| lint(m)),
            };
            r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
        },
    );
    let lint_act = crate::elab::command::wrap_async_as_snapshot(
        m,
        act.into_obj(),
        lean_types::Option::some(cancel_tk.clone()),
        LString::new(DESC),
    )?;
    let info_task = crate::elab::info_tree::basic::info_state_substitute_lazy(
        m.with_state(|s| s.info_state().clone()),
    );
    let f = Closure::from_fn_with(vec![lint_act, tree_task.into_obj()], 2, |caps, mut args| {
        args.pop();
        let info_st = args.pop().expect("the info state");
        let g = Closure::from_fn_with(vec![caps[0].take(), info_st], 2, |caps, _| {
            Closure::from_obj(caps[0].take()).into_apply2(caps[1].take(), Obj::boxed(0))
        });
        lean_types::externs::init::system::io::base_io_map_task::<Obj, SnapshotTree>(
            g.into_obj(),
            lean_types::Task::from_obj(caps[1].take()),
            Nat::from_u64(0),
            false,
        )
        .into_obj()
    });
    let task = lean_types::externs::init::system::io::base_io_bind_task::<InfoState, SnapshotTree>(
        info_task,
        f.into_obj(),
        Nat::from_u64(0),
        true,
    );
    crate::elab::command::log_snapshot_task(
        m,
        snapshot_task(lean_types::Option::some(cancel_tk), task),
    )
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Command.runLinters", boxed)]
    pub fn run_linters(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::run_linters(m, stx)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runModuleLinters", boxed)]
    pub fn run_module_linters(m: &mut CommandM<'_>, cmds: LArray<Syntax>) -> R<()> {
        super::run_module_linters(m, cmds)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runLintersAsync", boxed)]
    pub fn run_linters_async(m: &mut CommandM<'_>, stx: Syntax, cmds: LArray<Syntax>) -> R<()> {
        super::run_linters_async(m, stx, cmds)
    }
}
