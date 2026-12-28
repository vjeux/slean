//! Traces (`src/Lean/Util/Trace.lean`): `isTracingEnabledFor`, `addTrace` (`trace[cls] msg`)
//! and `withTraceNode`, with Lean's nesting: a node collects the traces its body adds, and the
//! trace tree is restored whatever the body throws.

use super::core_m::{CoreM, CoreOps, CoreResult};
use super::imports as lean;
use super::message::{self, MessageData};
use super::views::*;
use lean_obj::except::LeanException;
use slean_base::names::NameLit;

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
    #[inline]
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

/// The traces so far taken away, as `getResetTraces` does.
pub fn reset_traces(c: &mut CoreM<'_>) {
    modify_traces(c, |_| lean::persistent_array_empty());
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

/// How many traces there are.
pub fn num_traces(c: &CoreM<'_>) -> lean_obj::Nat {
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    c.with_state(|s| s.trace_state().traces().size().clone())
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

/// `mapError x f` (src/Lean/Meta/Basic.lean, and `Core.mapError` in src/Lean/CoreM.lean): an error of `x` gets the message that `f`
/// makes of its own, in this monad's context (`addMessageContext`). What `Core.tryCatch` doesn't catch, a limit or an interrupt, passes.
pub fn map_error<'a, M: TraceM<'a>, T>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> CoreResult<T>,
    f: impl FnOnce(MessageData) -> MessageData,
) -> CoreResult<T> {
    lean_obj::except::try_catch(m, x, |m, ex| match ex.view() {
        ExceptionView::Error { r#ref, msg } => {
            let msg = m.add_message_context(f(msg.clone()))?;
            Err(Exception::error(r#ref.clone(), msg))
        }
        _ => Err(ex),
    })
}

/// `prependError msg x`: `mapError x fun e => m!"{msg}{indentD e}"`.
pub fn prepend_error<'a, M: TraceM<'a>, T>(
    m: &mut M,
    msg: MessageData,
    x: impl FnOnce(&mut M) -> CoreResult<T>,
) -> CoreResult<T> {
    map_error(m, x, |e| crate::m!(msg, message::indent_d(e)))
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

/// `trace[cls] msg` whose message asks the monad (`m!"… {← inferType e}"`): asked, and what that throws thrown, only when
/// the class is enabled.
pub fn trace_m<'a, M: TraceM<'a>>(
    m: &mut M,
    cls: &Name,
    msg: impl FnOnce(&mut M) -> CoreResult<MessageData>,
) -> CoreResult<()> {
    if is_tracing_enabled_for(m.trace_core(), cls) {
        let msg = msg(m)?;
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// `res.toTraceResult` by the `ExceptToTraceResult` instance Lean's instance resolution picks for
/// the value's type: `ExceptToTraceResult ε Expr` for a term (a failure when it has a synthetic
/// `sorry`: `elabTermAux`'s `Elab.step` nodes), `ExceptToTraceResult ε Bool` for a `Bool` (a
/// failure when `false`), else the low-priority default (any value is a success).
pub fn default_trace_result<T: 'static>(r: &Result<T, Exception>) -> TraceResultKind {
    match r {
        Ok(v) => {
            let v: &dyn std::any::Any = v;
            match (v.downcast_ref::<Expr>(), v.downcast_ref::<bool>()) {
                (Some(e), _) if crate::data::util::sorry::has_synthetic_sorry(e) => {
                    TraceResultKind::Failure
                }
                (_, Some(false)) => TraceResultKind::Failure,
                _ => TraceResultKind::Success,
            }
        }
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
    if crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::trace::TRACE_PROFILER_USE_HEARTBEATS.get(),
    ) {
        slean_rt::containers::asked::counted();
        lean::get_num_heartbeats().to_small().unwrap_or(usize::MAX) as f64
    } else {
        lean::mono_nanos_now() as f64 / 1_000_000_000.0
    }
}

/// A node of the trace whose computation runs ([`open_node`]): what `withTraceNode` holds until its end.
pub struct OpenNode {
    cls: Name,
    /// The traces before it, taken away until its end.
    old: PersistentArray<TraceElem>,
    opts: Options,
    /// Whether the class is on: else the node is there only if the profiler finds that it took long enough.
    cls_enabled: bool,
    profiler: bool,
    start: f64,
    /// What a `withTraceNodeBefore` says, in the context where it starts, and its reference.
    says: Option<(Syntax, MessageData)>,
}

/// The start of `withTraceNode cls`, up to its computation: the traces so far are taken away (`getResetTraces`). `None`: neither
/// the class nor the profiler is on, and nothing comes of it. (One function for every instance of the generic callers, spec 023
/// FR33.)
#[inline(never)]
pub fn open_node(c: &mut CoreM<'_>, cls: &Name) -> Option<OpenNode> {
    if !c.options().has_trace() {
        return None;
    }
    let opts = c.options().clone();
    let cls_enabled = is_tracing_enabled_for(c, cls);
    let profiler = crate::data::data::options::get(
        &opts,
        crate::lean_globals::lean::util::trace::TRACE_PROFILER.get(),
    );
    if !(cls_enabled || profiler) {
        return None;
    }
    let old = traces(c);
    reset_traces(c);
    let start = now(&opts);
    Some(OpenNode {
        cls: cls.clone(),
        old,
        opts,
        cls_enabled,
        profiler,
        start,
        says: None,
    })
}

/// [`open_node`] of a `withTraceNodeBefore`, whose text `says` makes before its computation; an exception there ends it, and the
/// traces before it are lost, as in Lean.
pub fn open_node_before<'a, M: TraceM<'a>>(
    m: &mut M,
    cls: &Name,
    says: impl FnOnce(&mut M) -> CoreResult<MessageData>,
) -> CoreResult<Option<OpenNode>> {
    let Some(mut node) = open_node(m.trace_core_mut(), cls) else {
        return Ok(None);
    };
    let r = m.trace_core().ref_();
    let message = says(m)?;
    node.says = Some((r, m.add_message_context(message)?));
    node.start = now(&node.opts);
    Ok(Some(node))
}

/// The end of a node: the traces since its start are in it (or go behind the ones before, where only the profiler was on and it
/// took too little time), with what `says` makes, for one that didn't say it before.
pub fn close_node<'a, M: TraceM<'a>>(
    m: &mut M,
    node: OpenNode,
    result: TraceResultKind,
    says: impl FnOnce(&mut M) -> CoreResult<MessageData>,
    collapsed: bool,
    tag: &str,
) -> CoreResult<()> {
    let stop = now(&node.opts);
    let took_long = || {
        let least = crate::data::util::trace::profiler_threshold_unit_adjusted(&node.opts);
        node.profiler && stop - node.start > least
    };
    if !(node.cls_enabled || took_long()) {
        let old = node.old;
        modify_traces(m.trace_core_mut(), |t| {
            lean::persistent_array_append(old, &t)
        });
        return Ok(());
    }
    let times = if node.profiler {
        (node.start, stop)
    } else {
        (0.0, 0.0)
    };
    let (r, message) = match node.says {
        Some(said) => said,
        None => {
            let r = m.trace_core().ref_();
            // A failing message builder gives Lean's fallback message (`try msg res catch _ => ...`,
            // with Lean's catch rule).
            let fallback = "<exception thrown while producing trace node message>";
            let message =
                lean_obj::except::try_catch(m, says, |_, _| Ok(message::of_str(fallback)));
            (r, message?)
        }
    };
    let data = trace_data(&node.cls, collapsed, tag, Some(result), times);
    // `addTraceNode oldTraces data ref msg`, under `withRef ref`.
    let msgs = trace_node_children(m.trace_core());
    let made = m.add_message_context(MessageData::trace(data, message, msgs))?;
    trace_node_add(m.trace_core_mut(), node.old, &r, made);
    Ok(())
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
    let Some(node) = open_node(m.trace_core_mut(), cls) else {
        return k(m);
    };
    let res = k(m);
    let how = result(&res);
    close_node(m, node, how, |m| msg(m, &res), collapsed, tag)?;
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
    let Some(node) = open_node_before(m, cls, msg)? else {
        return k(m);
    };
    let res = k(m);
    let how = result(&res);
    // (It says what it said before.)
    close_node(m, node, how, |_| Ok(message::of_str("")), collapsed, tag)?;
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
    #[inline]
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
            #[inline]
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
    classes: &[(NameLit, bool)],
    r: Name,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    for (class, inherited) in classes {
        let n = lean_obj::Shared::new(crate::data::names::of(*class)).into_inner();
        crate::data::util::trace::register_trace_class(n, *inherited, r.clone())?;
    }
    Ok(lean_obj::Obj::boxed(0))
}
