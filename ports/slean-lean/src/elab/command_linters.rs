//! Port of the linter runners of Lean v4.36.0's `src/Lean/Elab/Command.lean` (Copyright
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
use lean_types::init::prelude::{Inhabited, Name, Syntax};
use lean_types::init::system::promise::Promise;
use lean_types::lean::data::options::Options;
use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
use lean_types::lean::elab::command::{
    Linter, LinterApi, ModuleLinter, ModuleLinterApi, State, StateApi,
};
// Stateful linters arrived in v4.34, code-quality entries in v4.35 (Lean/Elab/Command.lean).

use lean_types::lean::elab::command::{
    StatefulLinter, StatefulLinterEntry, StatefulLinterEntryApi,
};

use lean_types::lean::linter::persistent_lint_log::CodeQualityLogEntry;

use crate::core::rt::log::LogM as _;
use crate::core::rt::trace::TraceResultKind;
use crate::elab::port_util::text;
use lean_types::lean::elab::info_tree::types::{InfoState, InfoStateApi, InfoTree, InfoTreeView};
use lean_types::lean::environment::{
    EnvExtensionApi, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean::exception::{Exception, ExceptionApi, ExceptionView};
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::util::trace::{TraceElem, TraceElemApi, TraceStateApi};
use lean_types::monad::{CommandFamily, CommandM};
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

mod imports {
    lean_obj::global! {
        /// `Lean.Linter.codeQualityLogExt`.
        pub static CODE_QUALITY_LOG_EXT: lean_obj::Obj = "l_Lean_Linter_codeQualityLogExt";
    }
}

fn name(parts: &[&str]) -> Name {
    crate::elab::options::name_of(parts)
}

static ELAB_LINT: LeanLazy<Name> = LeanLazy::new(|| name(&["Elab", "lint"]));
static TRACE_PROFILER: LeanLazy<Name> = LeanLazy::new(|| name(&["trace", "profiler"]));
static TRACE_PROFILER_USE_HEARTBEATS: LeanLazy<Name> =
    LeanLazy::new(|| name(&["trace", "profiler", "useHeartbeats"]));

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

fn get_bool(opts: &Options, n: &Name, default: bool) -> bool {
    crate::core::rt::options::get_bool(opts, n, default)
}

fn now(opts: &Options) -> f64 {
    if get_bool(opts, TRACE_PROFILER_USE_HEARTBEATS.get(), false) {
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
    let profiler = get_bool(&opts, TRACE_PROFILER.get(), false);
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

/// `Linter.codeQualityLogExt.getState env`.
fn code_quality_entries(
    env: &lean_types::lean::environment::LeanEnvironment,
) -> LArray<CodeQualityLogEntry> {
    let ext = PersistentEnvExtension::<Obj, Obj, LArray<CodeQualityLogEntry>>::from_obj(
        imports::CODE_QUALITY_LOG_EXT.get().clone(),
    );
    let mode = ext.to_env_extension().async_mode().clone();
    crate::core::rt::compat::persistent_ext_get_state(
        Inhabited::from_obj(LArray::<CodeQualityLogEntry>::new().into_obj()),
        &ext,
        env.clone(),
        &mode,
        Name::anonymous(),
        false,
    )
}

/// What the linters produce besides messages: info trees (when the info state is enabled) and
/// code-quality entries (the `IO.mkRef`s of Lean's version).
struct Produced {
    info_trees: PersistentArray<InfoTree>,
    code_quality: Vec<CodeQualityLogEntry>,
}

impl Produced {
    fn new() -> Self {
        Produced {
            info_trees: ::lean_obj::retype(crate::data::data::persistent_array::empty()),
            code_quality: Vec::new(),
        }
    }

    /// The `finally` of a linter's run: the info trees it added since `original_size` (when
    /// collected), the state it started from back (with the messages and traces now in it) and
    /// the code-quality entries it logged.
    fn finish(
        &mut self,
        m: &mut CommandM<'_>,
        saved: lean_types::lean::elab::command::State,
        original_size: Option<usize>,
    ) {
        let cur = m.get_state();
        if let Some(original_size) = original_size {
            let info: InfoState = cur.info_state().clone();
            // No tree past `original_size`: nothing to add (skips the copy of every tree).
            let grew = info
                .trees()
                .size()
                .to_small()
                .is_none_or(|n| n > original_size);
            if info.enabled() && grew {
                let trees = crate::data::data::persistent_array::to_array(info.trees());
                let mut added = ::lean_obj::retype(crate::data::data::persistent_array::empty());
                for t in trees.iter().skip(original_size) {
                    added = crate::data::data::persistent_array::push(added, t.clone());
                }
                let old = std::mem::replace(
                    &mut self.info_trees,
                    ::lean_obj::retype(crate::data::data::persistent_array::empty()),
                );
                self.info_trees = ::lean_obj::retype(crate::data::data::persistent_array::append(
                    ::lean_obj::retype(old),
                    &added,
                ));
            }
        }
        // The same environment as before the linter: no new code-quality entries.
        let new_entries = (cur.env().as_obj().addr() != saved.env().as_obj().addr()).then(|| {
            let old_size = code_quality_entries(saved.env()).len();
            (code_quality_entries(cur.env()), old_size)
        });
        // `saved` itself, not a copy: when the linter replaced the state, nothing else holds it
        let restored = saved
            .with_messages(cur.messages().clone())
            .with_trace_state(cur.trace_state().clone());
        m.state().set(restored);
        if let Some((new_state, old_size)) = new_entries {
            self.code_quality
                .extend(new_state.iter().skip(old_size).cloned());
        }
    }

    /// The promises resolved: the linters' info trees as one group node (when the info state is
    /// enabled) and their code-quality entries.
    fn resolve(
        self,
        m: &mut CommandM<'_>,
        info_tree_promise_q: Option<&Promise<InfoTree>>,
        code_quality_promise_q: Option<&Promise<LArray<CodeQualityLogEntry>>>,
    ) {
        if let Some(p) = info_tree_promise_q {
            if m.with_state(|s| s.info_state().enabled()) {
                let node =
                    crate::elab::info_tree::basic::mk_linter_info_group_node(self.info_trees);
                let _ = lean_types::externs::init::system::promise::resolve(node, p);
            }
        }
        if let Some(p) = code_quality_promise_q {
            let _ = lean_types::externs::init::system::promise::resolve(
                LArray::from_vec(self.code_quality),
                p,
            );
        }
    }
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

fn opt<T: Value>(o: &lean_types::Option<T>) -> Option<T> {
    o.get().cloned()
}

/// `runLinters stx infoTreePromise? codeQualityEntriesPromise?`.
pub fn run_linters(
    m: &mut CommandM<'_>,
    stx: Syntax,
    info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
    code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
) -> R<()> {
    profileit(m, "linting", move |m| {
        let (stx, itp, cqp) = (
            stx.clone(),
            opt(&info_tree_promise_q),
            opt(&code_quality_promise_q),
        );
        with_trace_node(
            m,
            ELAB_LINT.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(text("running linters")),
            |m| {
                let env = env_of(m);
                let linters: LArray<Linter> = Registry::Linters.visible_array(&env);
                let _ = crate::elab::info_tree::batch::next_linter_epoch();
                let mut produced = Produced::new();
                let proof_cache_mark = crate::elab::proof_cache::linters_mark(m);
                // spec 023 FR8: when tracing is off and the command is not wrapped in
                // `set_option ... in` (and no unknown `linter.*` set option is enabled), skip
                // built-in linters whose option is `false` without state save/restore or closure
                // dispatch.
                let cmd_opts = options(m)?;
                let can_fast_skip = !cmd_opts.has_trace()
                    && !crate::elab::info_tree::batch::stx_is_set_option_in(&stx)
                    && !crate::elab::info_tree::batch::has_unknown_true_linter_opt(&cmd_opts);
                let main_mod = can_fast_skip.then(|| {
                    crate::env::environment::main_module(&m.with_state(|s| s.env().clone()))
                });
                for linter in linters.iter() {
                    let n = linter.name().clone();
                    if let Some(ref mm) = main_mod
                        && crate::elab::info_tree::batch::builtin_linter_enabled(&n, &cmd_opts, mm)
                            == Some(false)
                    {
                        continue;
                    }
                    // built only when a trace option is set: the node reads it only then
                    let tag = cmd_opts.has_trace().then(|| {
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
                            let original_size = saved.info_state().trees().size().to_small();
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
                            produced.finish(m, saved, Some(original_size.unwrap_or(usize::MAX)));
                            r.map(drop)
                        },
                        true,
                        tag.as_ref().map_or("", |t| t.as_str()),
                    )?;
                }
                crate::elab::proof_cache::after_linters(m, &stx, proof_cache_mark);
                produced.resolve(m, itp.as_ref(), cqp.as_ref());
                Ok(())
            },
            true,
            "",
        )?;
        Ok(Obj::boxed(0))
    })
    .map(drop)
}

/// `runModuleLinters cmds codeQualityEntriesPromise?`.
pub fn run_module_linters(
    m: &mut CommandM<'_>,
    cmds: LArray<Syntax>,
    code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
) -> R<()> {
    profileit(m, "module linting", move |m| {
        let (cmds, cqp) = (cmds.clone(), opt(&code_quality_promise_q));
        with_trace_node(
            m,
            ELAB_LINT.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(text("running module linters")),
            |m| {
                let env = env_of(m);
                let linters: LArray<ModuleLinter> = Registry::Module.visible_array(&env);
                let mut produced = Produced::new();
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
                            produced.finish(m, saved, None);
                            r.map(drop)
                        },
                        true,
                        tag.as_ref().map_or("", |t| t.as_str()),
                    )?;
                }
                produced.resolve(m, None, cqp.as_ref());
                Ok(())
            },
            true,
            "",
        )?;
        Ok(Obj::boxed(0))
    })
    .map(drop)
}

/// `runStatefulLinters stx prev infoTreePromise? codeQualityEntriesPromise?`: every linter's
/// `pre` phase, then every linter's `post` phase (given all the `pre` outputs), each under its
/// `run` (a trace node, its exception logged and replaced by `onError`'s value); the `post`
/// states.
pub fn run_stateful_linters(
    m: &mut CommandM<'_>,
    stx: Syntax,
    prev: LArray<Obj>,
    info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
    code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
) -> R<LArray<Obj>> {
    profileit(m, "stateful linting", move |m| {
        let (stx, prev, itp, cqp) = (
            stx.clone(),
            prev.clone(),
            opt(&info_tree_promise_q),
            opt(&code_quality_promise_q),
        );
        with_trace_node(
            m,
            ELAB_LINT.get(),
            crate::core::rt::trace::default_trace_result,
            |_, _| Ok(text("running stateful linters")),
            |m| {
                // The environment's stateful linters, at their registry indices (their states'
                // indices); the others' states pass through (spec 011 FR32). Each is numbered (in
                // its messages and trace nodes) by its rank among them, the index a fresh process
                // importing this environment's modules gives it (spec 031 FR66): a worker's
                // registry also holds the linters its earlier runs' imports registered.
                let env = env_of(m);
                let all: LArray<StatefulLinterEntry> = Registry::Stateful.all();
                let linters: Vec<(usize, StatefulLinterEntry)> = Registry::Stateful.visible(&env);
                let mut produced = Produced::new();
                // `run phase idx onError act`.
                let mut run = |m: &mut CommandM<'_>,
                               phase: &str,
                               number: usize,
                               on_error: &dyn Fn(&mut CommandM<'_>) -> R<Obj>,
                               act: &dyn Fn(&mut CommandM<'_>) -> R<Obj>|
                 -> R<Obj> {
                    let what = format!("stateful linter #{number} ({phase})");
                    with_trace_node(
                        m,
                        ELAB_LINT.get(),
                        crate::core::rt::trace::default_trace_result,
                        |_, _| Ok(text(&format!("running {what}"))),
                        |m| {
                            let saved = m.get_state();
                            let original_size = saved.info_state().trees().size().to_small();
                            let r = run_logging(
                                m,
                                || text(&format!("{what} failed: ")),
                                |m| act(m),
                                |m| on_error(m),
                            );
                            produced.finish(m, saved, Some(original_size.unwrap_or(usize::MAX)));
                            r
                        },
                        true,
                        &number.to_string(),
                    )
                };
                let mut pre_st: Vec<Obj> =
                    vec![lean_types::Option::<Obj>::none().into_obj(); all.len()];
                for (number, (i, l)) in linters.iter().enumerate() {
                    let i = *i;
                    let v = run(
                        m,
                        "pre",
                        number,
                        &|_| Ok(lean_types::Option::<Obj>::none().into_obj()),
                        &|m| {
                            Closure::cast_ref(l.pre())
                                .call(m, vec![stx.clone().into_obj(), prev.clone().into_obj()])
                                .map_err(Exception::from_obj)
                        },
                    )?;
                    pre_st[i] = v;
                }
                let pre_st = LArray::from_vec(pre_st);
                // A linter the environment does not run keeps its state.
                let mut post_st: Vec<Obj> = all
                    .iter()
                    .enumerate()
                    .map(|(i, l)| prev.get(i).cloned().unwrap_or_else(|| l.init().clone()))
                    .collect();
                for (number, (i, l)) in linters.iter().enumerate() {
                    let i = *i;
                    let v = run(
                        m,
                        "post",
                        number,
                        // `pure prev[i]!`.
                        &|_| Ok(prev_at(&prev, i)),
                        &|m| {
                            Closure::cast_ref(l.post())
                                .call(
                                    m,
                                    vec![
                                        stx.clone().into_obj(),
                                        prev.clone().into_obj(),
                                        pre_st.clone().into_obj(),
                                    ],
                                )
                                .map_err(Exception::from_obj)
                        },
                    )?;
                    post_st[i] = v;
                }
                produced.resolve(m, itp.as_ref(), cqp.as_ref());
                Ok(LArray::<Obj>::from_vec(post_st))
            },
            true,
            "",
        )
    })
}

/// `prev[i]!`.
fn prev_at(prev: &LArray<Obj>, i: usize) -> Obj {
    match prev.get(i) {
        Some(s) => s.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            crate::lean_globals::lean::elab::command::INST_INHABITED_LINTER_STATE.get(),
            LString::new("Error: index out of bounds"),
        ),
    }
}

/// `initialLinterStates`: every stateful linter's initial state.
pub fn initial_linter_states() -> LArray<Obj> {
    {
        let linters: LArray<StatefulLinterEntry> = Registry::Stateful.all();
        LArray::from_vec(linters.iter().map(|l| l.init().clone()).collect())
    }
}

/// `prevLinterStatesTask prev?`: the previous command's task, or the initial states as a finished
/// task.
pub fn prev_linter_states_task(
    prev_q: &lean_types::Option<lean_types::Task<LArray<Obj>>>,
) -> lean_types::Task<LArray<Obj>> {
    match prev_q.get() {
        Some(t) => t.clone(),
        None => lean_types::Task::pure(initial_linter_states()),
    }
}

// ---- the asynchronous runners ----

static ELAB_ASYNC: LeanLazy<Name> = LeanLazy::new(|| name(&["Elab", "async"]));

/// `Elab.async.get (← getOptions)`.
fn elab_async(m: &mut CommandM<'_>) -> R<bool> {
    Ok(get_bool(&options(m)?, ELAB_ASYNC.get(), false))
}

/// `promise.resultD dflt` (`promise.result?.map (sync := true) (·.getD dflt)`).
fn promise_result_d<T: Value>(promise: &Promise<T>, dflt: T) -> lean_types::Task<T> {
    let f = Closure::from_fn_with(vec![dflt.into_obj()], 2, |caps, args| {
        let r = lean_types::Option::<Obj>::from_obj(args.into_iter().next().expect("the result"));
        // A `BaseIO` closure returns its value directly.
        match r.get() {
            Some(v) => v.clone(),
            None => caps[0].clone(),
        }
    });
    lean_types::externs::init::system::io::base_io_map_task::<lean_types::Option<T>, T>(
        f.into_obj(),
        lean_types::externs::init::system::promise::result_q(promise),
        Nat::from_u64(0),
        true,
    )
}

/// `modify fun s => { s with codeQualityEntryTasks := s.codeQualityEntryTasks.push t }`.
fn push_code_quality_task(m: &mut CommandM<'_>, t: lean_types::Task<LArray<CodeQualityLogEntry>>) {
    {
        m.state()
            .update(|s| s.update_code_quality_entry_tasks(|tasks| tasks.push(t)));
    }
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

/// `liftCoreM mkFreshMVarId`.
fn fresh_mvar_id(m: &mut CommandM<'_>) -> R<lean_types::lean::expr::MVarId> {
    use lean_types::lean::core_m::StateApi as _;
    crate::elab::command::lift_core_m_with(m, |core| {
        // `mkFreshId`: the generator's current name, the generator advanced.
        let g = core.with_state(|s| s.ngen().clone());
        let n = slean_init::core_data::init::meta::defs::name_generator_curr(g.clone());
        core.state().update(|s| {
            s.with_ngen(slean_init::core_data::init::meta::defs::name_generator_next(g))
        });
        Ok(lean_types::lean::expr::MVarId::mk(n))
    })
}

/// The linters' info hole: a fresh metavariable pushed as a hole child of the first info tree, to
/// be filled lazily by the linters' info tree (`promise.resultD default`).
fn add_info_hole(m: &mut CommandM<'_>, info_promise: &Promise<InfoTree>) -> R<()> {
    let hole = fresh_mvar_id(m)?;
    let lazy = promise_result_d(
        info_promise,
        crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE_DEFAULT
            .get()
            .clone(),
    );
    m.state().update(|s| {
        let info = s.info_state().clone();
        let f = Closure::from_fn_with(vec![hole.clone().into_obj()], 1, |caps, args| {
            let t = InfoTree::from_obj(args.into_iter().next().expect("the tree"));
            crate::elab::info_tree::basic::push_info_child(
                t,
                InfoTree::hole(Value::from_obj(caps[0].clone())),
            )
            .into_obj()
        });
        let trees = lean_obj::retype(crate::data::data::persistent_array::modify_(
            lean_obj::retype_ref(
                crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE.get(),
            ),
            lean_obj::retype(info.trees().clone()),
            &Nat::from_u64(0),
            f.into_obj(),
        ));
        let lazy_assignment = crate::data::data::persistent_hash_map::insert(
            crate::lean_globals::lean::expr::INST_B_EQ_M_VAR_ID
                .get()
                .clone(),
            crate::lean_globals::lean::expr::INST_HASHABLE_M_VAR_ID
                .get()
                .clone(),
            info.lazy_assignment().clone(),
            hole,
            lazy,
        );
        s.with_info_state(info.with_trees(trees).with_lazy_assignment(lazy_assignment))
    });
    Ok(())
}

/// The state [`run_linters_async`] starts from, in what it changes of it: with this, a state after it is turned
/// back ([`before_linters`]).
struct LintersFrom {
    ngen: Shared<lean_types::init::meta_types::NameGenerator>,
    aux_decl_ngen: Shared<lean_types::lean::core_m::DeclNameGenerator>,
    next_macro_scope: Shared<Nat>,
    tasks: usize,
    /// The code quality entries' tasks, and how many it adds.
    entries: (usize, usize),
    messages: usize,
}

/// How many messages `s` holds.
fn messages_in(s: &State) -> usize {
    use lean_types::lean::message::MessageLogApi as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let log = s.messages();
    PersistentArrayExt::size(log.reported()) + PersistentArrayExt::size(log.unreported())
}

impl LintersFrom {
    fn of(s: &State, entries: usize) -> LintersFrom {
        LintersFrom {
            ngen: Shared::new(s.ngen().clone()),
            aux_decl_ngen: Shared::new(s.aux_decl_n_gen().clone()),
            next_macro_scope: Shared::new(s.next_macro_scope().clone()),
            tasks: s.snapshot_tasks().len(),
            entries: (s.code_quality_entry_tasks().len(), entries),
            messages: messages_in(s),
        }
    }
}

/// spec 043 FR21: a command's last state `s` as it was when its linters were about to be started (`from`:
/// [`slean_record::Linted::from`]): without their task, their code quality entries and the hole that stands for
/// their info trees. `None` when the command left anything else after that.
pub(crate) fn before_linters(s: &State, from: &(dyn std::any::Any + Send + Sync)) -> Option<State> {
    use slean_rt::containers::PersistentHashMapExt;
    use slean_rt::containers::persistent_array::PersistentArrayExt;
    let from = from.downcast_ref::<LintersFrom>()?;
    let first = |v: Vec<_>, n: usize| (v.len() == n + 1).then(|| v[..n].to_vec());
    let tasks = first(s.snapshot_tasks().iter().cloned().collect(), from.tasks)?;
    let info = s.info_state();
    let InfoTreeView::Context { i: ctx, t } = info.trees().get(0)?.view() else {
        return None;
    };
    let InfoTreeView::Node { i, children } = t.view() else {
        return None;
    };
    let last = PersistentArrayExt::size(children).checked_sub(1)?;
    let InfoTreeView::Hole { mvar_id } = children.get(last)?.view() else {
        return None;
    };
    let tree = InfoTree::context(
        ctx.clone(),
        InfoTree::node(i.clone(), children.clone().pop()),
    );
    info.lazy_assignment().find(mvar_id)?;
    let lazy = info.lazy_assignment().clone().erase(mvar_id);
    let (before, added) = from.entries;
    let entries = s.code_quality_entry_tasks();
    if entries.len() != before + added || messages_in(s) != from.messages {
        return None;
    }
    let entries = LArray::from_vec(entries.iter().take(before).cloned().collect());
    let info = info.clone().with_trees(info.trees().clone().set(0, tree));
    Some(
        s.clone()
            .with_snapshot_tasks(LArray::from_vec(tasks))
            .with_code_quality_entry_tasks(entries)
            .with_info_state(info.with_lazy_assignment(lazy))
            .with_ngen(from.ngen.get().clone())
            .with_aux_decl_n_gen(from.aux_decl_ngen.get().clone())
            .with_next_macro_scope(from.next_macro_scope.get().clone()),
    )
}

/// `runLintersAsync stx`: the linters on `stx`, synchronously when `Elab.async` is off (the
/// environment kept), else as a snapshot task once the command's info trees and snapshots are
/// complete, their info trees in a hole of the command's.
pub fn run_linters_async(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    run_linters_async_with(m, stx, None)
}

/// `runLintersAsync stx cmds` on `<= v4.35` (`src/Lean/Elab/Command.lean:535` in v4.35.0,
/// spec 036 FR4): pushes both linter and module-linter code-quality tasks per command and runs
/// `runModuleLinters cmds` on the terminal command inside the same linter action.
#[allow(dead_code)]
pub fn run_linters_async_le_4_35(m: &mut CommandM<'_>, stx: Syntax, cmds: LArray<Syntax>) -> R<()> {
    run_linters_async_with(m, stx, Some(cmds))
}

fn run_linters_async_with(
    m: &mut CommandM<'_>,
    stx: Syntax,
    cmds: Option<LArray<Syntax>>,
) -> R<()> {
    const DESC: &str = "Lean.Elab.Command.runLintersAsync";
    type Entries = Promise<LArray<CodeQualityLogEntry>>;
    let cq_promise: Entries = lean_types::externs::init::system::promise::new();
    let mod_cq_promise: Option<Entries> = cmds
        .as_ref()
        .map(|_| lean_types::externs::init::system::promise::new());
    let push_entries = |m: &mut CommandM<'_>| {
        for p in std::iter::once(&cq_promise).chain(&mod_cq_promise) {
            push_code_quality_task(m, promise_result_d(p, LArray::new()));
        }
    };
    let module = cmds.filter(|_| crate::parser::safe::entries2::is_terminal_command(stx.clone()));
    if !elab_async(m)? {
        crate::env::monad_env::without_modifying_env(m, |m| {
            run_linters(
                m,
                stx.clone(),
                lean_types::Option::none(),
                lean_types::Option::some(cq_promise.clone()),
            )?;
            if let Some(cmds) = &module {
                let entries = lean_types::Option::from_option(mod_cq_promise.clone());
                run_module_linters(m, cmds.clone(), entries)?;
            }
            push_entries(m);
            Ok(())
        })?;
        return Ok(());
    }
    // spec 043 FR21: a part of its own of the command's recording (a stateful linter's state goes on to the
    // next command: its command stays one with its linters)
    let apart = Registry::Stateful
        .visible::<StatefulLinterEntry>(&env_of(m))
        .is_empty()
        && slean_record::begin_linters(stx.as_obj(), || {
            let entries = 1 + usize::from(mod_cq_promise.is_some());
            m.with_state(|s| std::sync::Arc::new(LintersFrom::of(s, entries)))
        });
    let info_promise: Promise<InfoTree> = lean_types::externs::init::system::promise::new();
    let tree = linted_tree(m, DESC);
    let tree_task = crate::elab::language::basic::wait_all(tree.clone());
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    // `fun infoSt => do …; runLinters stx lintersInfoPromise lintersCodeQualityEntriesPromise`.
    let act = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![
            tree.into_obj(),
            stx.into_obj(),
            info_promise.clone().into_obj(),
            cq_promise.clone().into_obj(),
            lean_types::Option::from_option(module).into_obj(),
            Obj::boxed(usize::from(apart)),
        ],
        1,
        |m, caps, mut args| {
            let info_st = InfoState::from_obj(args.pop().expect("the info state"));
            let lint = |m: &mut CommandM<'_>| -> R<()> {
                install_tree_messages(m, SnapshotTree::cast_ref(&caps[0]), info_st);
                run_linters(
                    m,
                    Syntax::from_obj(caps[1].clone()),
                    lean_types::Option::some(Value::from_obj(caps[2].clone())),
                    lean_types::Option::some(Value::from_obj(caps[3].clone())),
                )?;
                match lean_types::Option::<LArray<Syntax>>::cast_ref(&caps[4]).get() {
                    Some(cmds) => run_module_linters(m, cmds.clone(), lean_types::Option::none()),
                    None => Ok(()),
                }
            };
            let r = match caps[5].unbox() {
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
    // `fun infoSt => BaseIO.mapTask (t := treeTask) fun _ => lintAct infoSt`.
    let f = Closure::from_fn_with(vec![lint_act, tree_task.into_obj()], 2, |caps, mut args| {
        args.pop();
        let info_st = args.pop().expect("the info state");
        let g = Closure::from_fn_with(vec![caps[0].clone(), info_st], 2, |caps, _| {
            Closure::cast_ref(&caps[0]).apply2(caps[1].clone(), Obj::boxed(0))
        });
        lean_types::externs::init::system::io::base_io_map_task::<Obj, SnapshotTree>(
            g.into_obj(),
            lean_types::Task::from_obj(caps[1].clone()),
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
    )?;
    push_entries(m);
    add_info_hole(m, &info_promise)
}

/// `runModuleLintersAsync cmds`: the module linters on the module's commands (when there are any),
/// synchronously when `Elab.async` is off, else as a snapshot task.
pub fn run_module_linters_async(m: &mut CommandM<'_>, cmds: LArray<Syntax>) -> R<()> {
    const DESC: &str = "Lean.Elab.Command.runModuleLintersAsync";
    if Registry::Module
        .visible_array::<ModuleLinter>(&env_of(m))
        .is_empty()
    {
        return Ok(());
    }
    let cq_promise: Promise<LArray<CodeQualityLogEntry>> =
        lean_types::externs::init::system::promise::new();
    push_code_quality_task(m, promise_result_d(&cq_promise, LArray::new()));
    if !elab_async(m)? {
        crate::env::monad_env::without_modifying_env(m, |m| {
            run_module_linters(
                m,
                cmds.clone(),
                lean_types::Option::some(cq_promise.clone()),
            )
        })?;
        return Ok(());
    }
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let act = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![cmds.into_obj(), cq_promise.into_obj()],
        1,
        |m, caps, _| {
            run_module_linters(
                m,
                LArray::from_obj(caps[0].clone()),
                lean_types::Option::some(Value::from_obj(caps[1].clone())),
            )
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
        },
    );
    let lint_act = crate::elab::command::wrap_async_as_snapshot(
        m,
        act.into_obj(),
        lean_types::Option::some(cancel_tk.clone()),
        LString::new(DESC),
    )?;
    let task = lean_types::externs::init::system::io::base_io_as_task::<SnapshotTree>(
        Closure::cast_ref(&lint_act).apply1(Obj::boxed(0)),
        Nat::from_u64(0),
    );
    crate::elab::command::log_snapshot_task(
        m,
        snapshot_task(lean_types::Option::some(cancel_tk), task),
    )
}

/// `runStatefulLintersAsync stx`: the stateful linters on `stx` from the previous command's
/// states, synchronously when `Elab.async` is off, else as a snapshot task once the command's
/// info trees, snapshots and the previous states are complete; the next command's previous
/// states are this run's (a promise, the initial states if it never resolves).
pub fn run_stateful_linters_async(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
    const DESC: &str = "Lean.Elab.Command.runStatefulLintersAsync";
    if Registry::Stateful
        .visible::<StatefulLinterEntry>(&env_of(m))
        .is_empty()
    {
        return Ok(());
    }
    // v4.34 collects no code-quality entries (v4.35's `codeQualityEntriesPromise?`).
    let cq_promise: Option<Promise<LArray<CodeQualityLogEntry>>> =
        Some(lean_types::externs::init::system::promise::new());
    let cq_opt = || match &cq_promise {
        Some(p) => lean_types::Option::some(p.clone()),
        None => lean_types::Option::none(),
    };
    if !elab_async(m)? {
        // Blocks only when `Elab.async` is switched off in the middle of a file.
        let prev_q = m.with_state(|s| s.prev_linter_states().clone());
        let prev = prev_linter_states_task(&prev_q).get().clone();
        let post_st = crate::env::monad_env::without_modifying_env(m, |m| {
            run_stateful_linters(m, stx.clone(), prev, lean_types::Option::none(), cq_opt())
        })?;
        m.state().update(|s| {
            s.with_prev_linter_states(lean_types::Option::some(lean_types::Task::pure(post_st)))
        });
        if let Some(p) = &cq_promise {
            push_code_quality_task(m, promise_result_d(p, LArray::new()));
        }
        return Ok(());
    }
    let tree = linted_tree(m, DESC);
    let tree_task = crate::elab::language::basic::wait_all(tree.clone());
    let prev_q = m.with_state(|s| s.prev_linter_states().clone());
    let prev_task = prev_linter_states_task(&prev_q);
    let state_promise: Promise<LArray<Obj>> = lean_types::externs::init::system::promise::new();
    let inits = initial_linter_states();
    let next = promise_result_d(&state_promise, inits);
    m.state()
        .update(|s| s.with_prev_linter_states(lean_types::Option::some(next)));
    let info_promise: Promise<InfoTree> = lean_types::externs::init::system::promise::new();
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    // `fun (prev, infoSt) => do …; statePromise.resolve (← runStatefulLinters stx prev …)`.
    let act = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![
            tree.into_obj(),
            stx.into_obj(),
            info_promise.clone().into_obj(),
            cq_opt().into_obj(),
            state_promise.into_obj(),
        ],
        1,
        |m, caps, mut args| {
            let p = lean_types::Prod::<LArray<Obj>, InfoState>::from_obj(
                args.pop().expect("the previous states and info state"),
            );
            install_tree_messages(m, SnapshotTree::cast_ref(&caps[0]), p.snd().clone());
            let post_st = run_stateful_linters(
                m,
                Syntax::from_obj(caps[1].clone()),
                p.fst().clone(),
                lean_types::Option::some(Value::from_obj(caps[2].clone())),
                Value::from_obj(caps[3].clone()),
            )
            .map_err(Value::into_obj)?;
            let _ = lean_types::externs::init::system::promise::resolve(
                post_st,
                Promise::<LArray<Obj>>::cast_ref(&caps[4]),
            );
            Ok(Obj::boxed(0))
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
    // `fun infoSt => BaseIO.bindTask (t := treeTask) fun _ => BaseIO.mapTask (t := prevTask) fun
    // prev => lintAct (prev, infoSt)`.
    let f = Closure::from_fn_with(
        vec![lint_act, tree_task.into_obj(), prev_task.into_obj()],
        2,
        |caps, mut args| {
            args.pop();
            let info_st = args.pop().expect("the info state");
            let g = Closure::from_fn_with(
                vec![caps[0].clone(), caps[2].clone(), info_st],
                2,
                |caps, _| {
                    let h = Closure::from_fn_with(
                        vec![caps[0].clone(), caps[2].clone()],
                        2,
                        |caps, mut args| {
                            args.pop();
                            let prev = args.pop().expect("the previous states");
                            let pair = lean_types::Prod::<Obj, Obj>::new(prev, caps[1].clone());
                            Closure::cast_ref(&caps[0]).apply2(pair.into_obj(), Obj::boxed(0))
                        },
                    );
                    lean_types::externs::init::system::io::base_io_map_task::<
                        LArray<Obj>,
                        SnapshotTree,
                    >(
                        h.into_obj(),
                        lean_types::Task::from_obj(caps[1].clone()),
                        Nat::from_u64(0),
                        false,
                    )
                    .into_obj()
                },
            );
            lean_types::externs::init::system::io::base_io_bind_task::<Obj, SnapshotTree>(
                lean_types::Task::from_obj(caps[1].clone()),
                g.into_obj(),
                Nat::from_u64(0),
                false,
            )
            .into_obj()
        },
    );
    let task = lean_types::externs::init::system::io::base_io_bind_task::<InfoState, SnapshotTree>(
        info_task,
        f.into_obj(),
        Nat::from_u64(0),
        true,
    );
    crate::elab::command::log_snapshot_task(
        m,
        snapshot_task(lean_types::Option::some(cancel_tk), task),
    )?;
    add_info_hole(m, &info_promise)?;
    if let Some(p) = &cq_promise {
        push_code_quality_task(m, promise_result_d(p, LArray::new()));
    }
    Ok(())
}

/// `registerStatefulLinterImpl init pre post`: a stateful linter registered (during
/// initialization only) as the next entry of `statefulLintersRef`. Its `pre` and `post` read
/// their own previous state at the linter's index and get the typed readers of the other
/// linters' states (`l.prevState prev`, `l.preState preSt`). The handle is the index.
pub fn register_stateful_linter_impl(
    init: Obj,
    pre: Obj,
    post: Obj,
) -> Result<StatefulLinter<Obj, Obj>, lean_types::init::system::io_error::Error> {
    if !crate::data::util::importing_flag::initializing() {
        return Err(slean_init::system::init::system::io_error::user_error(
            LString::new("stateful linters can only be registered during initialization"),
        ));
    }
    // Tagged with the module whose initializers register it (spec 011 FR32).
    let idx = Registry::Stateful.push_with(|idx| stateful_entry(init, pre, post, idx));
    Ok(StatefulLinter::from_obj(
        Nat::from_u64(idx as u64).into_obj(),
    ))
}

/// The registry entry of the stateful linter `init`, `pre`, `post` at index `idx`.
fn stateful_entry(init: Obj, pre: Obj, post: Obj, idx: usize) -> Obj {
    let idx_obj = Nat::from_u64(idx as u64).into_obj();
    // `fun l => l.prevState prev` (its type arguments and `Inhabited` instance unused).
    fn read_prev(prev: Obj) -> Obj {
        Closure::from_fn_with(vec![prev], 4, |caps, args| {
            crate::elab::command::stateful_linter_prev_state_impl(&args[3], &caps[0])
        })
        .into_obj()
    }
    // `fun stx prev => (·.map unsafeCast) <$> pre stx (unsafeCast prev[idx]!) (fun l => l.prevState
    // prev)`.
    let pre_fn = Closure::from_monadic_fn_with::<CommandFamily>(
        vec![pre, idx_obj.clone()],
        2,
        |m, caps, args| {
            let mut args = args.into_iter();
            let (stx, prev) = (args.next().expect("stx"), args.next().expect("prev"));
            let idx = Nat::cast_ref(&caps[1]).to_small().unwrap_or(usize::MAX);
            let own = prev_at(&LArray::from_obj(prev.clone()), idx);
            Closure::cast_ref(&caps[0]).call(m, vec![stx, own, read_prev(prev)])
        },
    );
    // `fun stx prev preSt => unsafeCast <$> post stx (unsafeCast prev[idx]!) ((preSt[idx]!).map
    // unsafeCast) (fun l => l.prevState prev) (fun l => l.preState preSt)`.
    let post_fn =
        Closure::from_monadic_fn_with::<CommandFamily>(vec![post, idx_obj], 3, |m, caps, args| {
            let mut args = args.into_iter();
            let (stx, prev, pre_st) = (
                args.next().expect("stx"),
                args.next().expect("prev"),
                args.next().expect("preSt"),
            );
            let idx = Nat::cast_ref(&caps[1]).to_small().unwrap_or(usize::MAX);
            let own = prev_at(&LArray::from_obj(prev.clone()), idx);
            let own_pre = crate::elab::command::stateful_linter_pre_state_impl(
                &Nat::from_u64(idx as u64).into_obj(),
                &pre_st,
            );
            let read_pre = Closure::from_fn_with(vec![pre_st], 3, |caps, args| {
                crate::elab::command::stateful_linter_pre_state_impl(&args[2], &caps[0])
            });
            Closure::cast_ref(&caps[0]).call(
                m,
                vec![stx, own, own_pre, read_prev(prev), read_pre.into_obj()],
            )
        });
    StatefulLinterEntry::mk(init, pre_fn.into_obj(), post_fn.into_obj()).into_obj()
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    /// v4.33's `runLinters stx` (spec 036 FR4).
    pub fn run_linters_v433(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::run_linters(
            m,
            stx,
            lean_types::Option::none(),
            lean_types::Option::none(),
        )
    }
    /// v4.34's `runLinters stx promise` (no code-quality promise until v4.35; spec 036 FR4).
    pub fn run_linters_v434(
        m: &mut CommandM<'_>,
        stx: Syntax,
        info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
    ) -> R<()> {
        super::run_linters(m, stx, info_tree_promise_q, lean_types::Option::none())
    }
    /// v4.34's `runStatefulLinters stx prev promise` (spec 036 FR4).
    pub fn run_stateful_linters_v434(
        m: &mut CommandM<'_>,
        stx: Syntax,
        prev: LArray<Obj>,
        info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
    ) -> R<LArray<Obj>> {
        super::run_stateful_linters(
            m,
            stx,
            prev,
            info_tree_promise_q,
            lean_types::Option::none(),
        )
    }
    pub fn run_module_linters_v434(m: &mut CommandM<'_>, cmds: LArray<Syntax>) -> R<()> {
        super::run_module_linters(m, cmds, lean_types::Option::none())
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runLinters", boxed)]
    pub fn run_linters(
        m: &mut CommandM<'_>,
        stx: Syntax,
        info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
        code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
    ) -> R<()> {
        super::run_linters(m, stx, info_tree_promise_q, code_quality_promise_q)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runModuleLinters", boxed)]
    pub fn run_module_linters(
        m: &mut CommandM<'_>,
        cmds: LArray<Syntax>,
        code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
    ) -> R<()> {
        super::run_module_linters(m, cmds, code_quality_promise_q)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runStatefulLinters", boxed)]
    pub fn run_stateful_linters(
        m: &mut CommandM<'_>,
        stx: Syntax,
        prev: LArray<Obj>,
        info_tree_promise_q: lean_types::Option<Promise<InfoTree>>,
        code_quality_promise_q: lean_types::Option<Promise<LArray<CodeQualityLogEntry>>>,
    ) -> R<LArray<Obj>> {
        super::run_stateful_linters(m, stx, prev, info_tree_promise_q, code_quality_promise_q)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.initialLinterStates", world, boxed)]
    pub fn initial_linter_states() -> LArray<Obj> {
        super::initial_linter_states()
    }
    #[lean_obj::lean_export("Lean.Elab.Command.prevLinterStatesTask", world, boxed)]
    pub fn prev_linter_states_task(
        prev_q: &lean_types::Option<lean_types::Task<LArray<Obj>>>,
    ) -> lean_types::Task<LArray<Obj>> {
        super::prev_linter_states_task(prev_q)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runLintersAsync", boxed)]
    pub fn run_linters_async(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::run_linters_async(m, stx)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runModuleLintersAsync", boxed)]
    pub fn run_module_linters_async(m: &mut CommandM<'_>, cmds: LArray<Syntax>) -> R<()> {
        super::run_module_linters_async(m, cmds)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.runStatefulLintersAsync", boxed)]
    pub fn run_stateful_linters_async(m: &mut CommandM<'_>, stx: Syntax) -> R<()> {
        super::run_stateful_linters_async(m, stx)
    }
    #[lean_obj::lean_export("Lean.Elab.Command.registerStatefulLinterImpl", erased = [0, 1], io, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
    pub fn register_stateful_linter_impl(
        init: Obj,
        pre: Obj,
        post: Obj,
    ) -> Result<StatefulLinter<Obj, Obj>, lean_types::init::system::io_error::Error> {
        super::register_stateful_linter_impl(init, pre, post)
    }
}
