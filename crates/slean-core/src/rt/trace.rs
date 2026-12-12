//! Traces (`src/Lean/Util/Trace.lean`): `isTracingEnabledFor`, `addTrace` (`trace[cls] msg`)
//! and `withTraceNode`, with Lean's nesting: a node collects the traces its body adds, and the
//! trace tree is restored whatever the body throws.

use super::core_m::{CoreM, CoreOps, CoreResult};
use super::imports as lean;
use super::message::{self, MessageData};
use super::options::{get_bool, get_nat};
use super::views::*;
use lean_obj::except::LeanException;

crate::static_name! {
    TRACE_PROFILER = "trace.profiler";
    TRACE_PROFILER_USE_HEARTBEATS = "trace.profiler.useHeartbeats";
    TRACE_PROFILER_THRESHOLD = "trace.profiler.threshold";
}

/// What a traced monad adds to `CoreM`: its `addMessageContext`, and its `modifyEnv`.
pub trait TraceM<'a> {
    fn trace_core(&self) -> &CoreM<'a>;
    fn trace_core_mut(&mut self) -> &mut CoreM<'a>;
    /// `addMessageContext msg`.
    fn add_message_context(&mut self, msg: MessageData) -> CoreResult<MessageData>;
    /// `modifyEnv f` (the monad's `MonadEnv`): `CoreM`'s, the environment updated and
    /// `Core.Cache` cleared; at and above `MetaM` also `Meta.Cache` cleared, as `MetaM`'s instance
    /// does (spec 021 FR19).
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

/// The default `ExceptToTraceResult` instance: any value is a success.
pub fn default_trace_result<T>(r: &Result<T, Exception>) -> TraceResultKind {
    match r {
        Ok(_) => TraceResultKind::Success,
        Err(_) => TraceResultKind::Error, // not a Lean exception: classifying, not catching
    }
}

/// `ExceptToTraceResult ε Bool`.
pub fn bool_trace_result(r: &Result<bool, Exception>) -> TraceResultKind {
    match r {
        Ok(true) => TraceResultKind::Success,
        Ok(false) => TraceResultKind::Failure,
        Err(_) => TraceResultKind::Error, // not a Lean exception: classifying, not catching
    }
}

/// `ExceptToTraceResult ε (Option α)`.
pub fn option_trace_result<T>(r: &Result<Option<T>, Exception>) -> TraceResultKind {
    match r {
        Ok(Some(_)) => TraceResultKind::Success,
        Ok(None) => TraceResultKind::Failure,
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

pub fn threshold(opts: &Options) -> f64 {
    let t = get_nat(opts, TRACE_PROFILER_THRESHOLD.get(), 10) as f64;
    if get_bool(opts, TRACE_PROFILER_USE_HEARTBEATS.get(), false) {
        t
    } else {
        t / 1000.0
    }
}

/// `withTraceNode cls msg k (collapsed) (tag)`: runs `k`; when `cls` is enabled (or the
/// profiler is on and `k` took long enough), the traces `k` adds become the children of a node
/// whose message `msg` builds from `k`'s outcome (`result`: Lean's `ExceptToTraceResult`).
pub fn with_trace_node<'a, M: TraceM<'a>, T>(
    m: &mut M,
    cls: &Name,
    result: impl FnOnce(&Result<T, Exception>) -> TraceResultKind,
    msg: impl FnOnce(&mut M, &Result<T, Exception>) -> CoreResult<MessageData>,
    k: impl FnOnce(&mut M) -> CoreResult<T>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    if !m.trace_core().options().has_trace() {
        return k(m);
    }
    let opts = m.trace_core().options().clone();
    let cls_enabled = is_tracing_enabled_for(m.trace_core(), cls);
    let profiler = get_bool(&opts, TRACE_PROFILER.get(), false);
    if !(cls_enabled || profiler) {
        return k(m);
    }
    // `getResetTraces`.
    let old = traces(m.trace_core());
    modify_traces(m.trace_core_mut(), |_| lean::persistent_array_empty());
    let start = now(&opts);
    let res = k(m);
    let stop = now(&opts);
    let above = profiler && stop - start > threshold(&opts);
    if !(cls_enabled || above) {
        modify_traces(m.trace_core_mut(), |t| {
            lean::persistent_array_append(old, &t)
        });
        return res;
    }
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
    let times = if profiler { (start, stop) } else { (0.0, 0.0) };
    let data = trace_data(cls, collapsed, tag, Some(result(&res)), times);
    // `addTraceNode oldTraces data ref msg`, under `withRef ref`.
    let children = lean::persistent_array_to_array(&traces(m.trace_core()));
    let mut msgs = LArray::new();
    for e in children.iter() {
        msgs = msgs.push(e.msg().clone());
    }
    let node = m.add_message_context(MessageData::trace(data, message, msgs))?;
    let r2 = lean::replace_ref(&r, m.trace_core().ctx().r#ref());
    modify_traces(m.trace_core_mut(), |_| {
        lean::persistent_array_push(old, TraceElem::mk(r2, node))
    });
    res
}

/// `withTraceNodeBefore cls msg k collapsed tag`: as [`with_trace_node`], but the message is built
/// (with its message context) before `k` runs, and an exception building it propagates.
pub fn with_trace_node_before<'a, M: TraceM<'a>, T>(
    m: &mut M,
    cls: &Name,
    result: impl FnOnce(&Result<T, Exception>) -> TraceResultKind,
    msg: impl FnOnce(&mut M) -> CoreResult<MessageData>,
    k: impl FnOnce(&mut M) -> CoreResult<T>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    if !m.trace_core().options().has_trace() {
        return k(m);
    }
    let opts = m.trace_core().options().clone();
    let cls_enabled = is_tracing_enabled_for(m.trace_core(), cls);
    let profiler = get_bool(&opts, TRACE_PROFILER.get(), false);
    if !(cls_enabled || profiler) {
        return k(m);
    }
    // `getResetTraces`.
    let old = traces(m.trace_core());
    modify_traces(m.trace_core_mut(), |_| lean::persistent_array_empty());
    let r = m.trace_core().ref_();
    let message = msg(m)?;
    let message = m.add_message_context(message)?;
    let start = now(&opts);
    let res = k(m);
    let stop = now(&opts);
    let above = profiler && stop - start > threshold(&opts);
    if !(cls_enabled || above) {
        modify_traces(m.trace_core_mut(), |t| {
            lean::persistent_array_append(old, &t)
        });
        return res;
    }
    let times = if profiler { (start, stop) } else { (0.0, 0.0) };
    let data = trace_data(cls, collapsed, tag, Some(result(&res)), times);
    let children = lean::persistent_array_to_array(&traces(m.trace_core()));
    let mut msgs = LArray::new();
    for e in children.iter() {
        msgs = msgs.push(e.msg().clone());
    }
    let node = m.add_message_context(MessageData::trace(data, message, msgs))?;
    let r2 = lean::replace_ref(&r, m.trace_core().ctx().r#ref());
    modify_traces(m.trace_core_mut(), |_| {
        lean::persistent_array_push(old, TraceElem::mk(r2, node))
    });
    res
}

/// `withTraceNode' cls k`: `k` returns its value and the node's message.
pub fn with_trace_node_prime<'a, M: TraceM<'a>, T>(
    m: &mut M,
    cls: &Name,
    k: impl FnOnce(&mut M) -> CoreResult<(T, MessageData)>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    with_trace_node(
        m,
        cls,
        default_trace_result,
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
        let cache = lean_calls::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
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
    ($([$($g:tt)*] $ty:ty;)*) => {$(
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
        }
    )*};
}

lifted_layer! {
    ['b, C: lean_obj::Value, S: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::Layer<'b, C, S, I>;
    ['b, C: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::ReaderLayer<'b, C, I>;
    ['b, S: lean_obj::Value, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::StateLayer<'b, S, I>;
    [T: lean_obj::monad::ScalarArg, I: lean_obj::monad::MonadHandle + MetaStack<'a>]
        lean_obj::monad::ScalarReaderLayer<T, I>;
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
        lean_calls::lean::util::trace::register_trace_class(n, *inherited, r.clone())?;
    }
    Ok(lean_obj::Obj::boxed(0))
}
