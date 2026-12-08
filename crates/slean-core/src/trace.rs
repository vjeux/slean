//! Traces (`src/Lean/Util/Trace.lean`): `isTracingEnabledFor`, `addTrace` (`trace[cls] msg`)
//! and `withTraceNode`, with Lean's nesting: a node collects the traces its body adds, and the
//! trace tree is restored whatever the body throws.

use crate::core_m::{CoreM, CoreOps, CoreResult};
use crate::exception::{Exception, ExceptionExt};
use crate::message::{self, MessageData};
use crate::views::{
    Array, Boxed, Environment, Handle, MessageDataContext, Name, O, Obj, Options, PersistentArray,
    PersistentArrayExt, TraceData, TraceElem, TraceState, own, string,
};
use lean_abi::lean::local_context::LocalContext;
use lean_abi::lean::metavar_context::MetavarContext;
use slean_rt::lean::*;

unsafe extern "C" {
    fn lean_is_trace_class_enabled(opts: O, cls: O) -> u8;
    fn l_Lean_Options_getBool(opts: O, name: O, default: u8) -> u8;
    fn l_Lean_Options_find_x3f(opts: O, name: O) -> O;
    fn lean_io_mono_nanos_now() -> O;
    static l_Lean_instInhabitedMetavarContext: O;
    static l_Lean_LocalContext_empty: O;
}

slean_leanobj::static_name!(N_PROFILER = "trace.profiler");
slean_leanobj::static_name!(N_PROFILER_USE_HEARTBEATS = "trace.profiler.useHeartbeats");
slean_leanobj::static_name!(N_PROFILER_THRESHOLD = "trace.profiler.threshold");

/// `Options.getBool opts name default` (`name` a static name).
pub fn get_bool(opts: &Options, name: O, default: bool) -> bool {
    unsafe { l_Lean_Options_getBool(opts.as_raw(), name, default as u8) != 0 }
}

/// A `Nat` option, or `default` when it is not set to a number (`name` a static name).
pub fn get_nat(opts: &Options, name: O, default: usize) -> usize {
    let v: Obj = unsafe { own(l_Lean_Options_find_x3f(opts.as_raw(), name)) };
    if v.is_scalar() {
        return default;
    }
    // `some (DataValue.ofNat n)` (tag 3).
    let d: &Obj = unsafe { v.field(0) };
    if !d.is_scalar() && d.tag() == 3 {
        let n: &Obj = unsafe { d.field(0) };
        if n.is_scalar() {
            return n.unbox();
        }
    }
    default
}

/// What a traced monad adds to `CoreM`: its `addMessageContext`.
pub trait TraceM: Copy {
    fn core(&self) -> CoreM<'_>;
    fn add_message_context(&self, msg: MessageData) -> CoreResult<MessageData>;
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

impl TraceM for CoreM<'_> {
    fn core(&self) -> CoreM<'_> {
        *self
    }
    /// `addMessageContextPartial`: the environment and options, empty contexts.
    fn add_message_context(&self, msg: MessageData) -> CoreResult<MessageData> {
        let (mctx, lctx) = unsafe {
            lean_inc(l_Lean_instInhabitedMetavarContext);
            lean_inc(l_Lean_LocalContext_empty);
            (
                own(l_Lean_instInhabitedMetavarContext),
                own(l_Lean_LocalContext_empty),
            )
        };
        Ok(with_context(
            self.env(),
            mctx,
            lctx,
            self.options().clone(),
            msg,
        ))
    }
}

/// `isTracingEnabledFor cls`.
pub fn is_tracing_enabled_for(c: CoreM<'_>, cls: &Name) -> bool {
    let opts = c.options();
    if !opts.has_trace() {
        return false;
    }
    unsafe { lean_is_trace_class_enabled(opts.clone().into_raw(), cls.clone().into_raw()) != 0 }
}

fn traces(c: CoreM<'_>) -> PersistentArray<TraceElem> {
    c.state().trace_state().traces().clone()
}

fn modify_traces(
    c: CoreM<'_>,
    f: impl FnOnce(PersistentArray<TraceElem>) -> PersistentArray<TraceElem>,
) {
    c.modify(|s| {
        let ts: TraceState = s.trace_state().clone();
        // Leave the state's and the trace state's references empty while `f` runs, so it can
        // update the array in place.
        let s = s.with_trace_state(TraceState::mk(0, PersistentArray::empty_()));
        let t = ts.traces().clone();
        let ts = ts.with_traces(PersistentArray::empty_());
        s.with_trace_state(ts.with_traces(f(t)))
    });
}

fn trace_data(
    cls: &Name,
    collapsed: bool,
    tag: &str,
    result: Option<TraceResultKind>,
    times: (f64, f64),
) -> TraceData {
    let result = match result {
        None => lean_abi::Option::none(),
        Some(r) => lean_abi::Option::some(unsafe { own::<Boxed<_>>(lean_box(r as usize)) }),
    };
    TraceData::mk(
        cls.clone(),
        result,
        times.0,
        times.1,
        collapsed,
        string(tag),
    )
}

/// `TraceResult`: what a traced computation's outcome reads as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TraceResultKind {
    Success = 0,
    Failure = 1,
    Error = 2,
}

/// `addTrace cls msg`.
pub fn add_trace(m: impl TraceM, cls: &Name, msg: MessageData) -> CoreResult<()> {
    let c = m.core();
    let r = c.ref_();
    let msg = m.add_message_context(msg)?;
    let data = trace_data(cls, false, "", None, (0.0, 0.0));
    let elem = TraceElem::mk(r, MessageData::trace(data, msg, Array::empty()));
    modify_traces(c, |t| t.push_(elem));
    Ok(())
}

/// `trace[cls] msg`: `msg` built only when the class is enabled.
pub fn trace(m: impl TraceM, cls: &Name, msg: impl FnOnce() -> MessageData) -> CoreResult<()> {
    if is_tracing_enabled_for(m.core(), cls) {
        add_trace(m, cls, msg())?;
    }
    Ok(())
}

/// The default `ExceptToTraceResult` instance: any value is a success.
pub fn default_trace_result<T>(r: &Result<T, Exception>) -> TraceResultKind {
    if r.is_ok() {
        TraceResultKind::Success
    } else {
        TraceResultKind::Error
    }
}

/// `ExceptToTraceResult ε Bool`.
pub fn bool_trace_result(r: &Result<bool, Exception>) -> TraceResultKind {
    match r {
        Err(_) => TraceResultKind::Error,
        Ok(true) => TraceResultKind::Success,
        Ok(false) => TraceResultKind::Failure,
    }
}

/// `ExceptToTraceResult ε (Option α)`.
pub fn option_trace_result<T>(r: &Result<Option<T>, Exception>) -> TraceResultKind {
    match r {
        Err(_) => TraceResultKind::Error,
        Ok(Some(_)) => TraceResultKind::Success,
        Ok(None) => TraceResultKind::Failure,
    }
}

fn now(opts: &Options) -> f64 {
    if get_bool(opts, N_PROFILER_USE_HEARTBEATS.get(), false) {
        slean_leanobj::abi::heartbeats() as f64
    } else {
        let n: Obj = unsafe { own(lean_io_mono_nanos_now()) };
        let n = if n.is_scalar() {
            n.unbox() as f64
        } else {
            (unsafe { lean_uint64_of_nat(n.as_raw()) }) as f64
        };
        n / 1_000_000_000.0
    }
}

fn threshold(opts: &Options) -> f64 {
    let t = get_nat(opts, N_PROFILER_THRESHOLD.get(), 10) as f64;
    if get_bool(opts, N_PROFILER_USE_HEARTBEATS.get(), false) {
        t
    } else {
        t / 1000.0
    }
}

/// `withTraceNode cls msg k (collapsed) (tag)`: runs `k`; when `cls` is enabled (or the
/// profiler is on and `k` took long enough), the traces `k` adds become the children of a node
/// whose message `msg` builds from `k`'s outcome (`result`: Lean's `ExceptToTraceResult`).
pub fn with_trace_node<T, M: TraceM>(
    m: M,
    cls: &Name,
    result: impl FnOnce(&Result<T, Exception>) -> TraceResultKind,
    msg: impl FnOnce(&Result<T, Exception>) -> CoreResult<MessageData>,
    k: impl FnOnce() -> CoreResult<T>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    let c = m.core();
    let opts = c.options().clone();
    if !opts.has_trace() {
        return k();
    }
    let cls_enabled = is_tracing_enabled_for(c, cls);
    let profiler = get_bool(&opts, N_PROFILER.get(), false);
    if !(cls_enabled || profiler) {
        return k();
    }
    // `getResetTraces`.
    let old = traces(c);
    modify_traces(c, |_| PersistentArray::empty_());
    let start = now(&opts);
    let res = k();
    let stop = now(&opts);
    let above = profiler && stop - start > threshold(&opts);
    if !(cls_enabled || above) {
        modify_traces(c, |t| old.append_(&t));
        return res;
    }
    let r = c.ref_();
    let message = match msg(&res) {
        Ok(m) => m,
        Err(_) => message::of_str("<exception thrown while producing trace node message>"),
    };
    let times = if profiler { (start, stop) } else { (0.0, 0.0) };
    let data = trace_data(cls, collapsed, tag, Some(result(&res)), times);
    // `addTraceNode oldTraces data ref msg`, under `withRef ref`.
    c.with_ref(r.clone(), |c2| {
        let children = traces(c2).to_array_();
        let mut msgs = Array::empty();
        for e in children.iter() {
            msgs = msgs.push(e.msg().clone());
        }
        let node = m.add_message_context(MessageData::trace(data, message, msgs))?;
        modify_traces(c2, |_| old.push_(TraceElem::mk(r, node)));
        Ok(())
    })?;
    res
}

/// `withTraceNode' cls k`: `k` returns its value and the node's message.
pub fn with_trace_node_prime<T, M: TraceM>(
    m: M,
    cls: &Name,
    k: impl FnOnce() -> CoreResult<(T, MessageData)>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<T> {
    with_trace_node(
        m,
        cls,
        default_trace_result,
        |r: &Result<(T, MessageData), Exception>| match r {
            Ok((_, msg)) => Ok(msg.clone()),
            Err(e) => Ok(e.to_message_data()),
        },
        k,
        collapsed,
        tag,
    )
    .map(|(v, _)| v)
}

impl TraceM for lean_abi::monad::MetaM<'_> {
    fn core(&self) -> CoreM<'_> {
        self.core
    }

    /// `addMessageContextFull`: environment, metavariable context, local context, options.
    fn add_message_context(&self, msg: MessageData) -> CoreResult<MessageData> {
        let st: lean_abi::lean::meta::basic::State =
            unsafe { own(lean_st_ref_get(self.st.as_raw())) };
        Ok(with_context(
            self.core.env(),
            st.mctx().clone(),
            self.ctx.lctx().clone(),
            self.core.options().clone(),
            msg,
        ))
    }
}
