//! Traces (`src/Lean/Util/Trace.lean`): `isTracingEnabledFor`, `addTrace` (`trace[cls] msg`)
//! and `withTraceNode`, with Lean's nesting: a node collects the traces its body adds, and the
//! trace tree is restored whatever the body throws.

use super::core_m::{CoreM, CoreOps, CoreResult};
use super::imports as lean;
use super::message::{self, MessageData};
use super::options::get_bool;
use super::views::*;
use lean_obj::except::LeanException;

crate::static_name! {
    TRACE_PROFILER = "trace.profiler";
    TRACE_PROFILER_USE_HEARTBEATS = "trace.profiler.useHeartbeats";
}

/// What a traced monad adds to `CoreM`: its `addMessageContext`, and its `modifyEnv`.
pub trait TraceM<'a> {
    fn trace_core(&self) -> &CoreM<'a>;
    fn trace_core_mut(&mut self) -> &mut CoreM<'a>;
    /// `addMessageContext msg`.
    fn add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData>;
    /// What the monad's `AddErrorMessageContext` does to an error beyond `addMessageContext`
    /// (src/Lean/Exception.lean): nothing, except at `TermElabM` itself, whose own instance adds
    /// the macro stack. The layers above `TermElabM` (`TacticM`, `DoElabM`, ..) have the default.
    fn refine_error(&self, r: Syntax, msg: MessageData) -> (Syntax, MessageData) {
        (r, msg)
    }
    /// `modifyEnv f` (the monad's `MonadEnv`): `CoreM`'s, the environment updated and
    /// `Core.Cache` cleared; at and above `MetaM` also `Meta.Cache` cleared, as `MetaM`'s instance
    /// does (spec 023 FR29).
    fn modify_env_m(&mut self, f: impl FnOnce(Environment) -> Environment)
    where
        Self: Sized,
    {
        super::core_m::CoreOps::modify_env(self.trace_core_mut(), f)
    }
}

/// `MessageData.withContext { env, mctx, lctx, opts } msg`.
pub fn with_context(
    env: Environment,
    mctx: MetavarContext,
    lctx: LocalContext,
    opts: Options,
    msg: MessageData,
) -> MessageData {
    MessageData::with_context(MessageDataContext::mk(env, mctx, lctx, opts), msg)
}

impl<'a> TraceM<'a> for CoreM<'a> {
    fn trace_core(&self) -> &CoreM<'a> {
        self
    }
    fn trace_core_mut(&mut self) -> &mut CoreM<'a> {
        self
    }
    /// `addMessageContextPartial`: the environment and options, empty contexts.
    fn add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData> {
        // `(← getEnv).setRecordingDeps false`: rendering a message is not a dependency.
        let env = lean::environment_set_recording_deps(self.env(), false);
        Ok(with_context(
            env,
            lean::metavar_context_default(),
            lean::local_context_empty(),
            self.options().clone(),
            msg,
        ))
    }
}

/// `isTracingEnabledFor cls`.
pub fn is_tracing_enabled_for(c: &CoreM<'_>, cls: &Name) -> bool {
    let opts = c.options();
    if !opts.has_trace() {
        return false;
    }
    lean::is_trace_class_enabled(c.ctx(), cls.clone())
}

/// `modifyTraces f`: the trace array taken out of the state (exclusive when nothing else holds
/// it, so `f` can push in place) and put back.
fn modify_traces(
    c: &mut CoreM<'_>,
    f: impl FnOnce(PersistentArray<TraceElem>) -> PersistentArray<TraceElem>,
) {
    c.state().update(|s| {
        let ts = s.trace_state().clone();
        let s = s.with_trace_state(TraceState::mk(0, lean::persistent_array_empty()));
        let t = ts.traces().clone();
        let ts = ts.with_traces(lean::persistent_array_empty());
        s.with_trace_state(ts.with_traces(f(t)))
    });
}

/// `modifyTraces (· ++ traces)`
pub fn append_traces(c: &mut CoreM<'_>, traces: &PersistentArray<TraceElem>) {
    modify_traces(c, |t| lean::persistent_array_append(t, traces));
}

fn traces(c: &CoreM<'_>) -> PersistentArray<TraceElem> {
    c.with_state(|s| s.trace_state().traces().clone())
}

/// `TraceResult`: what a traced computation's outcome reads as.
pub use lean_types::lean::message::TraceResult as TraceResultKind;

pub fn trace_data(
    cls: &Name,
    collapsed: bool,
    tag: &str,
    result: Option<TraceResultKind>,
    times: (f64, f64),
) -> TraceData {
    let result = lean_types::Option::from_option(result.map(Boxed::new));
    TraceData::mk(
        cls.clone(),
        result,
        times.0,
        times.1,
        collapsed,
        LString::new(tag),
    )
}

/// `addTrace cls msg`.
pub fn add_trace<'a>(m: &mut impl TraceM<'a>, cls: &Name, msg: MessageData) -> CoreResult<()> {
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    let data = trace_data(cls, false, "", None, (0.0, 0.0));
    let elem = TraceElem::mk(r, MessageData::trace(data, msg, LArray::new()));
    modify_traces(m.trace_core_mut(), |t| lean::persistent_array_push(t, elem));
    Ok(())
}

/// `addRawTrace msg`: the message, in its context, appended to the traces at the current reference
/// (no trace class or node).
pub fn add_raw_trace<'a>(m: &mut impl TraceM<'a>, msg: MessageData) -> CoreResult<()> {
    let r = m.trace_core().ref_();
    let msg = m.add_message_context(msg)?;
    let elem = TraceElem::mk(r, msg);
    modify_traces(m.trace_core_mut(), |t| lean::persistent_array_push(t, elem));
    Ok(())
}

/// `trace[cls] msg`: `msg` built only when the class is enabled.
pub fn trace<'a>(
    m: &mut impl TraceM<'a>,
    cls: &Name,
    msg: impl FnOnce() -> MessageData,
) -> CoreResult<()> {
    if is_tracing_enabled_for(m.trace_core(), cls) {
        add_trace(m, cls, msg())?;
    }
    Ok(())
}

/// `ExceptToTraceResult ε α` (src/Lean/Util/Trace.lean): the instance Lean's instance resolution picks
/// for the type of a traced action's value, which decides the mark on its trace node.
pub trait TraceValue {
    /// Whether the value counts as a failure. None does for a type that has only the low-priority
    /// instance.
    fn is_failure(&self) -> bool {
        false
    }
}

impl TraceValue for bool {
    fn is_failure(&self) -> bool {
        !self
    }
}

impl<T> TraceValue for Option<T> {
    fn is_failure(&self) -> bool {
        self.is_none()
    }
}

impl<T: lean_obj::Value> TraceValue for lean_types::Option<T> {
    fn is_failure(&self) -> bool {
        lean_types::OptionApi::get(self).is_none()
    }
}

impl TraceValue for Expr {
    fn is_failure(&self) -> bool {
        crate::data::util::sorry::has_synthetic_sorry(self)
    }
}

/// Types without an instance of their own, each after its parameters.
macro_rules! trace_values {
    ($(<$($g:ident),*> $ty:ty),* $(,)?) => {
        $(impl<$($g),*> TraceValue for $ty {})*
    };
}

trace_values! {
    <> (),
    <> Obj,
    <> lean_obj::LString,
    <T> Vec<T>,
    <T> lean_obj::LArray<T>,
    <T> lean_types::List<T>,
    <T, U> (T, U),
    <T, U> lean_types::Prod<T, U>,
    <E, T> lean_types::init::prelude::Except<E, T>,
    <K, V> lean_types::lean_std::data::tree_map::basic::TreeMap<K, V>,
    <> lean_types::lean::cadical::basic::Status,
    <> lean_types::lean::elab::config_eval::derive_eval_config_item::HandlerTrie,
    <> lean_types::lean::meta::sym::simp::simp_m::Result,
    <> lean_types::lean::meta::tactic::bv_decide::external::SolverResult,
    <> lean_types::lean::meta::tactic::bv_decide::prover::basic::ReflectionResult,
    <> lean_types::lean::meta::tactic::bv_decide::prover::cegar::lemmas::ProcessHypResult,
    <> lean_types::lean::meta::tactic::simp::types::Result,
    <T> lean_types::lean_std::sat::aig::cnf::State<T>,
    <> lean_types::lean_std::tactic::bv_decide::bitblast::bv_expr::circuit::r#impl::pred::Return,
}

/// `res.toTraceResult`.
pub fn trace_result<T: TraceValue>(r: &Result<T, Exception>) -> TraceResultKind {
    match r {
        Ok(v) if v.is_failure() => TraceResultKind::Failure,
        Ok(_) => TraceResultKind::Success,
        Err(_) => TraceResultKind::Error, // not a Lean exception: classifying, not catching
    }
}

pub fn now(opts: &Options) -> f64 {
    if get_bool(opts, TRACE_PROFILER_USE_HEARTBEATS.get(), false) {
        lean::get_num_heartbeats().to_small().unwrap_or(usize::MAX) as f64
    } else {
        lean::mono_nanos_now() as f64 / 1_000_000_000.0
    }
}

/// A traced `withTraceNode` (or `withTraceNodeBefore`) while its `k` runs: the traces before it
/// (reset to none until `k` returns), its options, whether its class traces, whether the profiler
/// is on, and when `k` started.
struct TraceNodeStart {
    old: PersistentArray<TraceElem>,
    opts: Options,
    cls_enabled: bool,
    profiler: bool,
    start: f64,
}

/// `withTraceNode`'s setup for class `cls`, one function for every instance of the generic
/// callers (spec 023 FR33: each of their instances carried it): `None` when neither the class
/// nor the profiler traces (`k` then runs alone); else the traces so far, reset (`getResetTraces`).
#[inline(never)]
fn trace_node_start(c: &mut CoreM<'_>, cls: &Name) -> Option<TraceNodeStart> {
    let opts = c.options().clone();
    let cls_enabled = is_tracing_enabled_for(c, cls);
    let profiler = get_bool(&opts, TRACE_PROFILER.get(), false);
    if !(cls_enabled || profiler) {
        return None;
    }
    let old = traces(c);
    modify_traces(c, |_| lean::persistent_array_empty());
    Some(TraceNodeStart {
        old,
        opts,
        cls_enabled,
        profiler,
        start: 0.0,
    })
}

/// The start of `k`'s run, read once the node's setup (and message, for `withTraceNodeBefore`)
/// is done.
#[inline(never)]
fn trace_node_clock(s: &mut TraceNodeStart) {
    s.start = now(&s.opts);
}

/// `withTraceNode`'s check once `k` returned: `None` when no node is made (the class does not
/// trace and `k` ran under the profiler's threshold), `k`'s traces then put back after the old
/// ones; else the old traces and the times the node shows.
#[inline(never)]
fn trace_node_stop(
    c: &mut CoreM<'_>,
    s: TraceNodeStart,
) -> Option<(PersistentArray<TraceElem>, (f64, f64))> {
    let stop = now(&s.opts);
    let above = s.profiler
        && stop - s.start > crate::data::util::trace::profiler_threshold_unit_adjusted(&s.opts);
    if !(s.cls_enabled || above) {
        let old = s.old;
        modify_traces(c, |t| lean::persistent_array_append(old, &t));
        return None;
    }
    let times = if s.profiler {
        (s.start, stop)
    } else {
        (0.0, 0.0)
    };
    Some((s.old, times))
}

/// The messages of the traces `k` added: the node's children.
#[inline(never)]
fn trace_node_children(c: &CoreM<'_>) -> LArray<MessageData> {
    let children = lean::persistent_array_to_array(&traces(c));
    let mut msgs = LArray::new();
    for e in children.iter() {
        msgs = msgs.push(e.msg().clone());
    }
    msgs
}

/// `addTraceNode oldTraces data ref msg`'s last step, under `withRef ref`: the node after the old
/// traces.
#[inline(never)]
fn trace_node_add(
    c: &mut CoreM<'_>,
    old: PersistentArray<TraceElem>,
    r: &Syntax,
    node: MessageData,
) {
    let r2 = lean::replace_ref(r, c.ctx().r#ref());
    modify_traces(c, |_| {
        lean::persistent_array_push(old, TraceElem::mk(r2, node))
    });
}

/// `withTraceNode cls msg k (collapsed) (tag)`: runs `k`; when `cls` is enabled (or the
/// profiler is on and `k` took long enough), the traces `k` adds become the children of a node
/// whose message `msg` builds from `k`'s outcome, marked by [`TraceValue`].
pub fn with_trace_node<'a, M: TraceM<'a>, T: TraceValue>(
    m: &mut M,
    cls: &Name,
    msg: impl FnOnce(&mut M, &Result<T, Exception>) -> CoreResult<MessageData>,
    k: impl FnOnce(&mut M) -> CoreResult<T>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    if !m.trace_core().options().has_trace() {
        return k(m);
    }
    let Some(mut start) = trace_node_start(m.trace_core_mut(), cls) else {
        return k(m);
    };
    trace_node_clock(&mut start);
    let res = k(m);
    let Some((old, times)) = trace_node_stop(m.trace_core_mut(), start) else {
        return res;
    };
    let r = m.trace_core().ref_();
    // A failing message builder gives Lean's fallback message (`try msg res catch _ => ...`,
    // with Lean's catch rule).
    let message = lean_obj::except::try_catch(
        m,
        |m| msg(m, &res),
        |_, _| {
            Ok(message::of_str(
                "<exception thrown while producing trace node message>",
            ))
        },
    )?;
    let data = trace_data(cls, collapsed, tag, Some(trace_result(&res)), times);
    // `addTraceNode oldTraces data ref msg`, under `withRef ref`.
    let msgs = trace_node_children(m.trace_core());
    let node = m.add_message_context(MessageData::trace(data, message, msgs))?;
    trace_node_add(m.trace_core_mut(), old, &r, node);
    res
}

/// `withTraceNodeBefore cls msg k collapsed tag`: as [`with_trace_node`], but the message is built
/// (with its message context) before `k` runs, and an exception building it propagates.
pub fn with_trace_node_before<'a, M: TraceM<'a>, T: TraceValue>(
    m: &mut M,
    cls: &Name,
    msg: impl FnOnce(&mut M) -> CoreResult<MessageData>,
    k: impl FnOnce(&mut M) -> CoreResult<T>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    if !m.trace_core().options().has_trace() {
        return k(m);
    }
    let Some(mut start) = trace_node_start(m.trace_core_mut(), cls) else {
        return k(m);
    };
    let r = m.trace_core().ref_();
    let message = msg(m)?;
    let message = m.add_message_context(message)?;
    trace_node_clock(&mut start);
    let res = k(m);
    let Some((old, times)) = trace_node_stop(m.trace_core_mut(), start) else {
        return res;
    };
    let data = trace_data(cls, collapsed, tag, Some(trace_result(&res)), times);
    let msgs = trace_node_children(m.trace_core());
    let node = m.add_message_context(MessageData::trace(data, message, msgs))?;
    trace_node_add(m.trace_core_mut(), old, &r, node);
    res
}

/// `withTraceNode' cls k`: `k` returns its value and the node's message.
pub fn with_trace_node_prime<'a, M: TraceM<'a>, T: 'static>(
    m: &mut M,
    cls: &Name,
    k: impl FnOnce(&mut M) -> CoreResult<(T, MessageData)>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    with_trace_node(
        m,
        cls,
        |_, r: &Result<(T, MessageData), Exception>| match r {
            Ok((_, msg)) => Ok(msg.clone()),
            Err(e) => Ok(lean::exception_to_message_data(e.clone())), // not a Lean exception: rendering
        },
        k,
        collapsed,
        tag,
    )
    .map(|(v, _)| v)
}

/// Whether the exception is one Lean's `tryCatch` rethrows (an interrupt or a runtime
/// exception), for callers deciding by hand as Lean's code does.
pub fn is_uncatchable(e: &Exception) -> bool {
    e.is_interrupt() || e.is_runtime()
}

impl<'a> TraceM<'a> for lean_types::monad::MetaM<'a> {
    fn trace_core(&self) -> &CoreM<'a> {
        self.inner()
    }
    fn trace_core_mut(&mut self) -> &mut CoreM<'a> {
        self.inner_mut()
    }
    /// `addMessageContextFull`: environment, metavariable context, local context, options.
    fn add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData> {
        // `(← getEnv).setRecordingDeps false`: rendering a message is not a dependency.
        let env = lean::environment_set_recording_deps(self.inner().env(), false);
        let mctx = self.with_state(|s| s.mctx().clone());
        Ok(with_context(
            env,
            mctx,
            self.ctx().lctx().clone(),
            self.inner().options().clone(),
            msg,
        ))
    }
    /// `MetaM`'s `modifyEnv f`: `CoreM`'s, then `modify fun s => { s with cache := {} }`.
    fn modify_env_m(&mut self, f: impl FnOnce(Environment) -> Environment) {
        use lean_types::lean::meta::basic::StateApi as _;
        super::core_m::CoreOps::modify_env(self.inner_mut(), f);
        let cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
            .get()
            .clone();
        self.state().update(|s| s.with_cache(cache));
    }
}

/// A monad stack at or above `MetaM` (`ReaderT`/`StateRefT` layers over it, as `TermElabM`,
/// `SymM`, `GrindM` or bv_decide's `LemmaM`): its `MetaM`, from which the layers above lift
/// `MonadTrace` and `AddMessageContext` (Lean's instances through `MonadLift`).
pub trait MetaStack<'a> {
    /// The stack's `MetaM` layer.
    fn meta_m(&self) -> &lean_types::monad::MetaM<'a>;
    /// The stack's `MetaM` layer, mutably.
    fn meta_m_mut(&mut self) -> &mut lean_types::monad::MetaM<'a>;
}

impl<'a> MetaStack<'a> for lean_types::monad::MetaM<'a> {
    fn meta_m(&self) -> &lean_types::monad::MetaM<'a> {
        self
    }
    fn meta_m_mut(&mut self) -> &mut lean_types::monad::MetaM<'a> {
        self
    }
}

/// `MetaStack` and `TraceM` for a layer over a stack at or above `MetaM`: the inner stack's, as
/// Lean lifts `MonadTrace` and `AddMessageContext` through `ReaderT` and `StateRefT`.
macro_rules! lifted_layer {
    ($([$($g:tt)*] $ty:ty { $($own:item)* })*) => {$(
        impl<'a, $($g)*> MetaStack<'a> for $ty {
            fn meta_m(&self) -> &lean_types::monad::MetaM<'a> {
                self.inner().meta_m()
            }
            fn meta_m_mut(&mut self) -> &mut lean_types::monad::MetaM<'a> {
                self.inner_mut().meta_m_mut()
            }
        }

        impl<'a, $($g)*> TraceM<'a> for $ty {
            fn trace_core(&self) -> &CoreM<'a> {
                self.meta_m().inner()
            }
            fn trace_core_mut(&mut self) -> &mut CoreM<'a> {
                self.meta_m_mut().inner_mut()
            }
            /// `MetaM`'s `addMessageContextFull`, lifted.
            fn add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData> {
                self.meta_m_mut().add_message_context(msg)
            }
            /// `MetaM`'s `modifyEnv`, lifted.
            fn modify_env_m(&mut self, f: impl FnOnce(Environment) -> Environment) {
                self.meta_m_mut().modify_env_m(f)
            }
            $($own)*
        }
    )*};
}

lifted_layer! {
    ['b, C: lean_obj::Value, S: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::Layer<'b, C, S, I> {
        /// `instAddErrorMessageContextTermElabM` (src/Lean/Elab/Term/TermElabM.lean) at the layer
        /// of `TermElabM`'s own context, the default at any other.
        fn refine_error(&self, r: Syntax, msg: MessageData) -> (Syntax, MessageData) {
            use lean_types::lean::elab::term::term_elab_m::{Context, ContextApi as _};
            if std::any::TypeId::of::<C>() != std::any::TypeId::of::<Context>() {
                return (r, msg);
            }
            let opts = crate::env::core_m_ops::checked_options(self.trace_core().ctx());
            let stack = Context::cast_ref(self.ctx().as_obj()).macro_stack();
            crate::elab::util::add_macro_stack_to_error(&opts, r, msg, stack)
        }
    }
    ['b, C: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::ReaderLayer<'b, C, I> {}
    ['b, S: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::StateLayer<'b, S, I> {}
    [T: lean_obj::monad::ScalarArg, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::ScalarReaderLayer<T, I> {}
}

/// A `builtin_initialize registerTraceClass `<class> (inherited := …)` block's `initFn` body
/// (spec 002 FR24): registers each `(class, inherited)` in order with `ref := decl_name%`, the
/// `initFn`'s own name (`rt::names::hygienic_private_name`). The class names are multi-threaded
/// (spec 002 FR25), as the originals' closed terms are.
pub fn register_trace_classes(
    classes: &[(&str, bool)],
    r: Name,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    for (class, inherited) in classes {
        let parts: Vec<&str> = class.split('.').collect();
        let n = lean_obj::Shared::new(super::names::name(&parts)).into_inner();
        crate::data::util::trace::register_trace_class(n, *inherited, r.clone())?;
    }
    Ok(lean_obj::Obj::boxed(0))
}
