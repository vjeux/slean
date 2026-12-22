//! Lean/Util/Trace.lean: trace class registration and the option checks (`registerTraceClass`,
//! `checkTraceOption`, `trace.profiler.isExporting`, `trace.profiler.threshold.unitAdjusted`), and
//! the monad-generic API over the caller's instances (`isTracingEnabledFor`, `addTrace`,
//! `withTraceNode`, `withTraceNodeBefore`, `addTraceAsMessages`, the trace-result instances).

use crate::data::data::options::{get_bool, get_nat, name};
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView};
use lean_types::lean::data::options::{OptionDecl, OptionDeclApi, Options, OptionsApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_rt::containers::HashSetExt;

type IoError = lean_types::init::system::io_error::Error;

/// `trace`, the prefix of the trace options (`checkTraceOption`'s closed term).
static TRACE: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name("trace"));
/// The `trace.profiler*` option names (their `register_builtin_option`s' names), built once.
static PROFILER: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| name("trace.profiler"));
static PROFILER_OUTPUT: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name("trace.profiler.output"));
static PROFILER_SERVE: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name("trace.profiler.serve"));
static PROFILER_THRESHOLD: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name("trace.profiler.threshold"));
static PROFILER_USE_HEARTBEATS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| name("trace.profiler.useHeartbeats"));

fn trace_name(cls: &Name) -> Name {
    slean_init::core_data::init::prelude::name_append(TRACE.get().clone(), cls.clone())
}
/// `Options.get? opts opt` at `Bool`.
fn get_bool_q(opts: &Options, k: &Name) -> Option<bool> {
    crate::data::data::options::get_bool_q(opts, k)
}
/// `checkTraceOption inherited opts cls`: `trace.cls` set, or inherited from a set ancestor
/// through classes registered as inherited.
#[lean_obj::lean_export("Lean.checkTraceOption", boxed)]
pub fn check_trace_option(inherited: &HashSet<Name>, opts: &Options, cls: Name) -> bool {
    if !opts.has_trace() {
        return false;
    }
    check_trace_option_go(inherited, opts, &trace_name(&cls))
}

/// `checkTraceOption.go opt`: `opts.get? opt`, else for `.str parent _` whether it is inherited and
/// its parent is enabled, else false.
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.checkTraceOption.go", boxed)]
pub fn check_trace_option_go(inherited: &HashSet<Name>, opts: &Options, opt: &Name) -> bool {
    let mut opt = opt.clone();
    loop {
        if let Some(enabled) = get_bool_q(opts, &opt) {
            return enabled;
        }
        let parent = match opt.view() {
            NameView::Str { pre, .. } => pre.clone(),
            _ => return false,
        };
        if !inherited.contains(&opt) {
            return false;
        }
        opt = parent;
    }
}
/// `trace.profiler.isExporting opts`: profiler data kept for `trace.profiler.output` or
/// `trace.profiler.serve`.
#[lean_obj::lean_export("Lean.trace.profiler.isExporting", boxed)]
pub fn profiler_is_exporting(opts: &Options) -> bool {
    let output = matches!(
        crate::data::data::options::find_q(opts, PROFILER_OUTPUT.get())
            .get()
            .map(|v| v.view()),
        Some(DataValueView::OfString { .. })
    );
    output || get_bool(opts, PROFILER_SERVE.get(), false)
}
/// `trace.profiler.threshold.unitAdjusted o`: heartbeats, or milliseconds as seconds.
#[lean_obj::lean_export("Lean.trace.profiler.threshold.unitAdjusted", boxed)]
pub fn profiler_threshold_unit_adjusted(o: &Options) -> f64 {
    let t = get_nat(o, PROFILER_THRESHOLD.get(), 10);
    let t = match t.to_u64() {
        Some(v) => v as f64,
        None => t.limbs().map_or(0.0, |l| {
            l.iter()
                .rev()
                .fold(0.0, |acc, &x| acc * 18446744073709551616.0 + x as f64)
        }),
    };
    if get_bool(o, PROFILER_USE_HEARTBEATS.get(), false) {
        t
    } else {
        t / 1000.0
    }
}
/// `registerTraceClass traceClassName inherited ref`: the `trace.*` option, and the class among
/// the inherited ones when asked.
#[lean_obj::lean_export("Lean.registerTraceClass", io, boxed, types(ret = "()"))]
pub fn register_trace_class(
    trace_class_name: Name,
    inherited: bool,
    r#ref: Name,
) -> Result<Obj, IoError> {
    let option_name = trace_name(&trace_class_name);
    crate::data::data::options::register_option(
        option_name.clone(),
        OptionDecl::mk(
            option_name.clone(),
            r#ref,
            DataValue::of_bool(false),
            LString::new("enable/disable tracing for the given module and submodules"),
            lean_types::Option::none(),
        ),
    )?;
    if inherited {
        let r = lean_obj::monad::LeanRef::<HashSet<Name>>::new(
            crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
                .get()
                .clone(),
        )
        .expect("inheritedTraceOptions: an IO.Ref");
        r.modify(|s| s.insert(option_name));
    }
    Ok(Obj::boxed(0))
}

// Startup code of `Lean/Util/Trace.lean` (compiler-ir, for server): its `builtin_initialize`
// blocks' and `register_builtin_option`s' `initFn`s.

/// `builtin_initialize inheritedTraceOptions : IO.Ref (Std.HashSet Name) ← IO.mkRef ∅`: its
/// `initFn` (`∅` is `emptyWithCapacity 8`, 16 buckets).
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.3842689300._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_inherited_trace_options() -> Result<Obj, IoError> {
    let empty = slean_rt::containers::hash_map::raw::empty(8);
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// A `register_builtin_option trace.profiler… : <type>` block's `initFn` arguments: the option's
/// name and its `decl_name%` (`Lean.trace.profiler…`).
fn profiler_option(parts: &[&str]) -> (Name, Name) {
    let mut n = String::from("trace.profiler");
    for p in parts {
        n.push('.');
        n.push_str(p);
    }
    (name(&n), name(&format!("Lean.{n}")))
}

/// `register_builtin_option trace.profiler : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.1728529786._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler() -> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&[]);
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "activate nested traces with execution time above `trace.profiler.threshold` and annotate with time",
        r,
    )
}

/// `register_builtin_option trace.profiler.threshold : Nat`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.2834694386._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler_threshold()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&["threshold"]);
    crate::data::data::options::register_builtin_nat_option(
        n,
        lean_obj::Nat::from_u64(10),
        "threshold in milliseconds (or heartbeats if `trace.profiler.useHeartbeats` is true), traces below threshold will not be activated",
        r,
    )
}

/// `register_builtin_option trace.profiler.useHeartbeats : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.3737982518._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler_use_heartbeats()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&["useHeartbeats"]);
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "if true, measure and report heartbeats instead of seconds",
        r,
    )
}

/// `register_builtin_option trace.profiler.output : String`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.545552135._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler_output()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&["output"]);
    crate::data::data::options::register_builtin_string_option(
        n,
        "",
        "output `trace.profiler` data in Firefox Profiler-compatible format to given file path",
        r,
    )
}

/// `register_builtin_option trace.profiler.serve : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.1925802394._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler_serve()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&["serve"]);
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "serve the `trace.profiler` data over HTTP and open it in `https://profiler.firefox.com`; blocks until interrupted with Ctrl+C",
        r,
    )
}

/// `register_builtin_option trace.profiler.output.pp : Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.4169215340._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_trace_profiler_output_pp()
-> Result<lean_types::lean::data::options::Option<Obj>, IoError> {
    let (n, r) = profiler_option(&["output", "pp"]);
    crate::data::data::options::register_builtin_bool_option(
        n,
        false,
        "if false, limit text in exported trace nodes to trace class name and `TraceData.tag`, if any\n\nThis is useful when we are interested in the time taken by specific subsystems instead of specific invocations, which is the common case.",
        r,
    )
}

/// `builtin_initialize registerTraceClass `debug`: its `initFn` (`ref := decl_name%`, the
/// `initFn`'s own hygienic name, multi-threaded as the registration keeps it).
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.initFn._@.Lean.Util.Trace.2826257906._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_debug_trace_class() -> Result<Obj, IoError> {
    let mut r = Name::str(Name::anonymous(), LString::new("_private"));
    for p in ["Lean", "Util", "Trace"] {
        r = Name::str(r, LString::new(p));
    }
    r = Name::num(r, lean_obj::Nat::from_u64(0));
    for p in ["Lean", "initFn", "_@", "Lean", "Util", "Trace"] {
        r = Name::str(r, LString::new(p));
    }
    r = Name::num(r, lean_obj::Nat::from_u64(2826257906));
    r = Name::str(r, LString::new("_hygCtx"));
    r = Name::str(r, LString::new("_hyg"));
    r = Name::num(r, lean_obj::Nat::from_u64(2));
    register_trace_class(
        lean_obj::Shared::new(name("debug")).into_inner(),
        false,
        lean_obj::Shared::new(r).into_inner(),
    )
}

// ---------------------------------------------------------------------------------------------
// The monad-generic API (from runtime, Dec 10): plain Rust over the caller's instance
// dictionaries, each step's continuation a Lean closure whose Lean values are its captures
// (`Dict::bind_with`, spec 003 FR13), in the order compiled code runs the steps.

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::{
    BEq, Hashable, Monad, MonadExceptOf, MonadLift, MonadLiftT, MonadRef, Syntax,
};
use lean_types::init::system::st::STWorld;
use lean_types::lean::data::options::MonadOptions;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::log::MonadLog;
use lean_types::lean::message::AddMessageContext;
use lean_types::lean::message::{MessageData, TraceData, TraceResult};
use lean_types::lean::util::trace::{
    ExceptToTraceResult, MonadAlwaysExcept, MonadTrace, TraceElem, TraceState,
};
use slean_rt::containers::PersistentArrayExt as _;

type Traces = PersistentArray<TraceElem>;

/// `withStartStop`'s `(res, start, stop)`.
type ResStartStop = lean_types::Prod<
    lean_types::init::prelude::Except<Obj, Obj>,
    lean_types::Prod<lean_types::Boxed<f64>, lean_types::Boxed<f64>>,
>;

lean_obj::import! {
    pap fn reader_t_except_throw(always: Obj) -> Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed" / 4;
    pap fn reader_t_except_try_catch(always: Obj) -> Closure = "l_ReaderT_instMonadExceptOf___redArg___lam__2" / 5;
    pap fn state_ref_t_except_throw(always: Obj) -> Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed" / 4;
    pap fn state_ref_t_except_try_catch(always: Obj) -> Closure = "l_StateRefT_x27_instMonadExceptOf___redArg___lam__2" / 5;
    pap fn state_t_except_throw(always: Obj, inst: Obj) -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__1" / 5;
    pap fn state_t_except_try_catch(always: Obj) -> Closure = "l_StateT_instMonadExceptOf___redArg___lam__3" / 5;
    fn monad_cache_t_inst_monad_except_of(inst1: Obj, inst2: Obj, inst3: Obj, always: Obj) -> Obj =
        "l_Lean_MonadCacheT_instMonadExceptOf___redArg";
}

lean_obj::import! {
    fn inst_monad_except_of_eio() -> Obj = "l_instMonadExceptOfEIO___redArg"();
}

lean_obj::import! {
    pap fn io_mono_nanos_now_pap() -> Closure = "l_IO_monoNanosNow___boxed" / 1;
    pap fn io_get_num_heartbeats_pap() -> Closure = "l_IO_getNumHeartbeats___boxed" / 1;
    pap fn message_data_format_pap(msg: Obj, ctx: Obj) -> Closure = "l_Lean_MessageData_format___boxed" / 3;
    pap fn base_io_to_io_pap(alpha: Obj, act: Obj) -> Closure = "l_BaseIO_toIO___boxed" / 3;
    pap fn io_println_pap(alpha: Obj, inst: Obj, s: Obj) -> Closure = "l_IO_println___boxed" / 4;
    pap fn inst_to_string_format_pap() -> Closure = "l_instToStringFormat___lam__0" / 1;
    pap fn inst_decidable_eq_raw_pap() -> Closure = "l_instDecidableEqRaw___boxed" / 2;
    pap fn inst_beq_of_decidable_eq_pap(dec: Obj) -> Closure = "l_instBEqOfDecidableEq___redArg___lam__0___boxed" / 3;
    pap fn inst_beq_prod_pap(a: Obj, b: Obj) -> Closure = "l_instBEqProd___redArg___lam__0___boxed" / 4;
    pap fn string_hashable_raw_hash_pap() -> Closure = "l_String_instHashableRaw_hash___boxed" / 1;
    pap fn inst_hashable_prod_pap(a: Obj, b: Obj) -> Closure = "l_instHashableProd___redArg___lam__0___boxed" / 3;
    fn hash_map_insert(beq: Obj, hashable: Obj, m: Obj, k: Obj, v: Obj) -> Obj = "l_Std_DHashMap_Internal_Raw_u2080_insert___redArg";
    fn array_qsort(as_: Obj, lt: Obj, lo: Obj, hi: Obj) -> Obj = "l_Array_qsort___redArg";
}

/// `m.getD k d` of a `Std.HashMap` keyed through the `BEq` and `Hashable` instances given
/// (`Std.DHashMap.Internal.Raw₀.Const.getD`): the value under `k`, else `d`.
fn hash_map_get_d(beq: Obj, hashable: Obj, m: Obj, k: Obj, d: Obj) -> Obj {
    let ops = slean_rt::containers::key::Instances {
        beq: &beq,
        hash: &hashable,
    };
    match slean_rt::containers::hash_map::raw::find_entry(&ops, &m, &k) {
        Some((_, v)) => v.clone(),
        None => d,
    }
}

/// A `MonadTrace` instance.
fn trace_inst(o: &Obj) -> &MonadTrace<Obj> {
    MonadTrace::<Obj>::cast_ref(o)
}

/// `modifyTraceState f` of a `MonadTrace` instance.
fn modify_trace_state(t: &Obj, f: Obj) -> Obj {
    Closure::cast_ref(trace_inst(t).modify_trace_state()).apply1(f)
}

/// `{}`: an empty trace array.
/// `{}`, built once (compiled code's closed term `instInhabitedTraceState.default._closed_1`).
static EMPTY_TRACES: lean_obj::LeanLazy<Traces> = lean_obj::LeanLazy::new(Traces::empty);

fn empty_traces() -> Traces {
    EMPTY_TRACES.get().clone()
}

/// `fun s => { s with traces := {} }`, built once.
static RESET_TRACES: lean_obj::LeanLazy<Obj> =
    lean_obj::LeanLazy::new(|| traces_fn(vec![], |_, _| empty_traces()));

/// `{ s with traces := f s.traces }` as a `TraceState → TraceState` closure (`f` a Rust function
/// of the traces and the closure's captures).
fn traces_fn(caps: Vec<Obj>, f: fn(&[Obj], Traces) -> Traces) -> Obj {
    Closure::from_fn_with(caps, 1, move |c, mut args| {
        let s = TraceState::from_obj(args.pop().expect("the trace state"));
        let traces = f(c, s.traces().clone());
        s.with_traces(traces).into_obj()
    })
    .into_obj()
}

/// `PersistentArray.append t₁ t₂` (`t₁ ++ t₂`): `t₂` when `t₁` is empty, else `t₂`'s elements pushed
/// onto `t₁`.
fn traces_append(t1: Traces, t2: Traces) -> Traces {
    if slean_rt::containers::PersistentArrayExt::size(&t1) == 0 {
        return t2;
    }
    t2.foldl(t1, |acc, e| acc.push(e.clone()))
}

/// `PersistentArray.toArray t`.
fn traces_to_array(t: &Traces) -> Vec<TraceElem> {
    t.foldl(
        Vec::with_capacity(slean_rt::containers::PersistentArrayExt::size(t)),
        |mut v, e| {
            v.push(e.clone());
            v
        },
    )
}

/// `Lean.getTraces`: `(·.traces) <$> getTraceState`.
#[lean_obj::lean_export("Lean.getTraces", erased = [0], red_arg(x1, x2))]
pub fn get_traces(inst_monad: Monad<Obj>, inst_trace: MonadTrace<Obj>) -> Obj {
    let d = Dict::new(&inst_monad);
    let x = inst_trace.get_trace_state().clone();
    d.bind_with(x, vec![d.inst()], |c, s| {
        Dict::of(&c[0]).pure(TraceState::cast_ref(&s).traces().clone().into_obj())
    })
}

/// `Lean.modifyTraces f`: `modifyTraceState fun s => { s with traces := f s.traces }`.
#[lean_obj::lean_export("Lean.modifyTraces", erased = [0], red_arg(x1, x2))]
pub fn modify_traces(inst_trace: MonadTrace<Obj>, f: Obj) -> Obj {
    let g = traces_fn(vec![f], |c, t| {
        Traces::from_obj(Closure::cast_ref(&c[0]).apply1(t.into_obj()))
    });
    modify_trace_state(inst_trace.as_obj(), g)
}

/// `Lean.setTraceState s`: `modifyTraceState fun _ => s`.
#[lean_obj::lean_export("Lean.setTraceState", erased = [0], red_arg(x1, x2))]
pub fn set_trace_state(inst_trace: MonadTrace<Obj>, s: TraceState) -> Obj {
    let g = Closure::from_fn_with(vec![s.into_obj()], 1, |c, _| c[0].clone()).into_obj();
    modify_trace_state(inst_trace.as_obj(), g)
}

/// `Lean.resetTraceState`: `modifyTraceState fun _ => {}`.
#[lean_obj::lean_export("Lean.resetTraceState", erased = [0], red_arg(x1))]
pub fn reset_trace_state(inst_trace: MonadTrace<Obj>) -> Obj {
    let g = crate::data::data::lsp::closure_fn(1, |_| TraceState::mk(0, empty_traces()).into_obj())
        .into_obj();
    modify_trace_state(inst_trace.as_obj(), g)
}

/// `getResetTraces`: the traces, and an empty trace array in their place (the thread id kept).
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.getResetTraces", erased = [0], red_arg(x1, x2))]
pub fn get_reset_traces(inst_monad: Monad<Obj>, inst_trace: MonadTrace<Obj>) -> Obj {
    let d = Dict::new(&inst_monad);
    // `getTraces` (`(·.traces) <$> getTraceState`) fused into the continuation.
    let get = inst_trace.get_trace_state().clone();
    d.bind_with(get, vec![d.inst(), inst_trace.into_obj()], |c, s| {
        let old = TraceState::cast_ref(&s).traces().clone();
        drop(s);
        let reset = modify_trace_state(&c[1], RESET_TRACES.get().clone());
        Dict::of(&c[0]).bind_with(reset, vec![c[0].clone(), old.into_obj()], |c, _| {
            Dict::of(&c[0]).pure(c[1].clone())
        })
    })
}

/// `Lean.isTracingEnabledFor cls`: `checkTraceOption (← getInheritedTraceOptions)
/// (← getOptionsUnrestricted) cls`.
#[lean_obj::lean_export("Lean.isTracingEnabledFor", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn is_tracing_enabled_for(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_options: MonadOptions<Obj>,
    cls: Name,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let get_inherited = inst_trace.get_inherited_trace_options().clone();
    d.bind_with(
        get_inherited,
        vec![d.inst(), inst_options.into_obj(), cls.into_obj()],
        |c, inherited| {
            let d = Dict::of(&c[0]);
            let get_opts =
                lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(
                    MonadOptions::<Obj>::cast_ref(&c[1]),
                )
                .clone();
            d.bind_with(
                get_opts,
                vec![c[0].clone(), inherited, c[2].clone()],
                |c, opts| {
                    let enabled = check_trace_option(
                        HashSet::<Name>::cast_ref(&c[1]),
                        Options::cast_ref(&opts),
                        Name::from_obj(c[2].clone()),
                    );
                    Dict::of(&c[0]).pure(lean_types::Boxed::new(enabled).into_obj())
                },
            )
        },
    )
}

/// `isTracingEnabledForExport opts cls` (`lean_is_trace_class_enabled`): `checkTraceOption`'s fast
/// path before reading `inheritedTraceOptions`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Trace.0.Lean.isTracingEnabledForExport",
    symbol = "lean_is_trace_class_enabled",
    world,
    boxed
)]
pub fn is_tracing_enabled_for_export(opts: Options, cls: Name) -> bool {
    if !opts.has_trace() {
        return false;
    }
    let inherited = lean_obj::monad::LeanRef::<HashSet<Name>>::new(
        crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS
            .get()
            .clone(),
    )
    .expect("inheritedTraceOptions: an IO.Ref")
    .get();
    check_trace_option(&inherited, &opts, cls)
}

/// `{ ref, msg } :: traces` pushed (`modifyTraces (·.push { ref, msg })`).
fn push_trace(inst_trace: &Obj, r#ref: Obj, msg: Obj) -> Obj {
    modify_trace_state(
        inst_trace,
        traces_fn(vec![r#ref, msg], |c, t| {
            t.push(TraceElem::mk(
                Syntax::from_obj(c[0].clone()),
                MessageData::from_obj(c[1].clone()),
            ))
        }),
    )
}

/// `addMessageContext msg` of an `AddMessageContext` instance.
fn add_message_context(inst_amc: &Obj, msg: Obj) -> Obj {
    use lean_types::lean::message::{AddMessageContext, AddMessageContextApi as _};
    Closure::cast_ref(AddMessageContext::<Obj>::cast_ref(inst_amc).add_message_context())
        .apply1(msg)
}

/// `getRef` of a `MonadRef` instance.
fn get_ref(inst_ref: &Obj) -> Obj {
    MonadRef::<Obj>::cast_ref(inst_ref).get_ref().clone()
}

/// `Lean.addRawTrace msg`: the message, with its context, at the current reference.
#[lean_obj::lean_export("Lean.addRawTrace", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn add_raw_trace(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    msg: MessageData,
) -> Obj {
    let inst_amc = inst_amc.into_obj();
    let d = Dict::new(&inst_monad);
    let caps = vec![d.inst(), inst_trace.into_obj(), inst_amc, msg.into_obj()];
    d.bind_with(get_ref(inst_ref.as_obj()), caps, |c, r| {
        let d = Dict::of(&c[0]);
        let x = add_message_context(&c[2], c[3].clone());
        d.bind_with(x, vec![c[1].clone(), r], |c, msg| {
            push_trace(&c[0], c[1].clone(), msg)
        })
    })
}

/// `{ collapsed := false, cls }`: a trace node's data without times or result.
fn trace_data(cls: Name, collapsed: bool, tag: LString) -> TraceData {
    TraceData::mk(cls, lean_types::Option::none(), 0.0, 0.0, collapsed, tag)
}

/// `Lean.addTrace cls msg`: the message, with its context, as a trace node of `cls` at the current
/// reference.
#[lean_obj::lean_export("Lean.addTrace", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn add_trace(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    cls: Name,
    msg: MessageData,
) -> Obj {
    let inst_amc = inst_amc.into_obj();
    let d = Dict::new(&inst_monad);
    let caps = vec![
        d.inst(),
        inst_trace.into_obj(),
        inst_amc,
        cls.into_obj(),
        msg.into_obj(),
    ];
    d.bind_with(get_ref(inst_ref.as_obj()), caps, |c, r| {
        let d = Dict::of(&c[0]);
        let x = add_message_context(&c[2], c[4].clone());
        d.bind_with(x, vec![c[1].clone(), r, c[3].clone()], |c, msg| {
            let data = trace_data(Name::from_obj(c[2].clone()), false, LString::new(""));
            let node = MessageData::trace(data, MessageData::from_obj(msg), LArray::new());
            push_trace(&c[0], c[1].clone(), node.into_obj())
        })
    })
}

/// `Lean.trace cls msg`: `addTrace cls (msg ())` when `cls` is enabled.
#[lean_obj::lean_export("Lean.trace", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn trace(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    inst_options: MonadOptions<Obj>,
    cls: Name,
    msg: Obj,
) -> Obj {
    let inst_amc = inst_amc.into_obj();
    let d = Dict::new(&inst_monad);
    let enabled = is_tracing_enabled_for(inst_monad, inst_trace.clone(), inst_options, cls.clone());
    let caps = vec![
        d.inst(),
        inst_trace.into_obj(),
        inst_ref.into_obj(),
        inst_amc,
        cls.into_obj(),
        msg,
    ];
    d.bind_with(enabled, caps, |c, enabled| {
        let d = Dict::of(&c[0]);
        if !lean_types::Boxed::<bool>::from_obj(enabled).get() {
            return d.pure(Obj::boxed(0));
        }
        let msg = Closure::cast_ref(&c[5]).apply1(Obj::boxed(0));
        add_trace(
            Value::from_obj(c[0].clone()),
            Value::from_obj(c[1].clone()),
            Value::from_obj(c[2].clone()),
            Value::from_obj(c[3].clone()),
            Name::from_obj(c[4].clone()),
            Value::from_obj(msg),
        )
    })
}

/// `Lean.traceM cls mkMsg`: `addTrace cls (← mkMsg)` when `cls` is enabled.
#[lean_obj::lean_export("Lean.traceM", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
pub fn trace_m(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    inst_options: MonadOptions<Obj>,
    cls: Name,
    mk_msg: Obj,
) -> Obj {
    let inst_amc = inst_amc.into_obj();
    let d = Dict::new(&inst_monad);
    let enabled = is_tracing_enabled_for(inst_monad, inst_trace.clone(), inst_options, cls.clone());
    let caps = vec![
        d.inst(),
        inst_trace.into_obj(),
        inst_ref.into_obj(),
        inst_amc,
        cls.into_obj(),
        mk_msg,
    ];
    d.bind_with(enabled, caps, |c, enabled| {
        let d = Dict::of(&c[0]);
        if !lean_types::Boxed::<bool>::from_obj(enabled).get() {
            return d.pure(Obj::boxed(0));
        }
        let caps = vec![
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            c[3].clone(),
            c[4].clone(),
        ];
        d.bind_with(c[5].clone(), caps, |c, msg| {
            add_trace(
                Value::from_obj(c[0].clone()),
                Value::from_obj(c[1].clone()),
                Value::from_obj(c[2].clone()),
                Value::from_obj(c[3].clone()),
                Name::from_obj(c[4].clone()),
                Value::from_obj(msg),
            )
        })
    })
}

/// `addTraceNode oldTraces data ref msg`: at `ref` (`Lean.withRef`), the node of `data` over `msg`
/// and the traces collected since, with its context, after `oldTraces`.
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.addTraceNode", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
pub fn add_trace_node(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    old_traces: Traces,
    data: TraceData,
    r#ref: Syntax,
    msg: MessageData,
) -> Obj {
    let inst_amc = inst_amc.into_obj();
    let d = Dict::new(&inst_monad);
    // The body: `let msg := .trace data msg ((← getTraces).toArray.map (·.msg))`, its context,
    // then the traces `oldTraces.push { ref, msg }`.
    let get = get_traces(inst_monad, inst_trace.clone());
    let body_caps = vec![
        d.inst(),
        inst_trace.into_obj(),
        inst_amc,
        old_traces.into_obj(),
        data.into_obj(),
        r#ref.clone().into_obj(),
        msg.into_obj(),
    ];
    let body = d.bind_with(get, body_caps, |c, traces| {
        let d = Dict::of(&c[0]);
        let children: Vec<MessageData> = traces_to_array(Traces::cast_ref(&traces))
            .into_iter()
            .map(|e| e.msg().clone())
            .collect();
        let node = MessageData::trace(
            TraceData::from_obj(c[4].clone()),
            MessageData::from_obj(c[6].clone()),
            LArray::from_vec(children),
        );
        let x = add_message_context(&c[2], node.into_obj());
        d.bind_with(
            x,
            vec![c[1].clone(), c[3].clone(), c[5].clone()],
            |c, msg| {
                let g = traces_fn(vec![c[1].clone(), c[2].clone(), msg], |c, _| {
                    Traces::from_obj(c[0].clone()).push(TraceElem::mk(
                        Syntax::from_obj(c[1].clone()),
                        MessageData::from_obj(c[2].clone()),
                    ))
                });
                modify_trace_state(&c[0], g)
            },
        )
    });
    // `withRef ref body`: `MonadRef.withRef (replaceRef ref (← getRef)) body`.
    let with_ref = inst_ref.with_ref().clone();
    d.bind_with(
        get_ref(inst_ref.as_obj()),
        vec![r#ref.into_obj(), with_ref, body],
        |c, old| {
            let r = slean_init::core_data::init::prelude::replace_ref(
                Syntax::cast_ref(&c[0]),
                Syntax::cast_ref(&old),
            );
            Closure::cast_ref(&c[1]).apply3(Obj::boxed(0), r.into_obj(), c[2].clone())
        },
    )
}

/// A `BaseIO`/`IO` closure's `MonadLiftT` lift (`monadLift act`).
fn monad_lift(inst_lift: &Obj, act: Obj) -> Obj {
    use lean_types::init::prelude::{MonadLiftT, MonadLiftTApi as _};
    Closure::cast_ref(MonadLiftT::<Obj, Obj>::cast_ref(inst_lift).monad_lift())
        .apply2(Obj::boxed(0), act)
}

/// `Float.ofNat n`.
fn float_of_nat(n: &Nat) -> f64 {
    match n.to_u64() {
        Some(v) => v as f64,
        None => n.limbs().map_or(0.0, |l| {
            l.iter()
                .rev()
                .fold(0.0, |acc, &x| acc * 18446744073709551616.0 + x as f64)
        }),
    }
}

/// `withStartStop opts act`: the action's value and its start and stop times (heartbeats, or
/// seconds of `IO.monoNanosNow`), as `(a, start, stop)`.
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.withStartStop", erased = [0, 1], boxed, red_arg(x2, x3, x4 borrowed, x5), red_arg_boxed)]
pub fn with_start_stop(
    inst_monad: Monad<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
    opts: &Options,
    act: Obj,
) -> Obj {
    let inst_lift = inst_lift.into_obj();
    let d = Dict::new(&inst_monad);
    let heartbeats = get_bool(opts, PROFILER_USE_HEARTBEATS.get(), false);
    let clock = if heartbeats {
        io_get_num_heartbeats_pap()
    } else {
        io_mono_nanos_now_pap()
    };
    let now = monad_lift(&inst_lift, clock.into_obj());
    let scale = lean_types::Boxed::new(heartbeats).into_obj();
    d.bind_with(now.clone(), vec![d.inst(), now, act, scale], |c, start| {
        let d = Dict::of(&c[0]);
        d.bind_with(
            c[2].clone(),
            vec![c[0].clone(), c[1].clone(), start, c[3].clone()],
            |c, a| {
                let d = Dict::of(&c[0]);
                d.bind_with(
                    c[1].clone(),
                    vec![c[0].clone(), c[2].clone(), a, c[3].clone()],
                    |c, stop| {
                        let to_time = |n: &Obj| {
                            let f = float_of_nat(Nat::cast_ref(n));
                            if lean_types::Boxed::<bool>::cast_ref(&c[3]).get() {
                                f
                            } else {
                                f / 1000000000.0
                            }
                        };
                        let times = lean_types::Prod::<
                            lean_types::Boxed<f64>,
                            lean_types::Boxed<f64>,
                        >::new(
                            lean_types::Boxed::new(to_time(&c[1])),
                            lean_types::Boxed::new(to_time(&stop)),
                        );
                        let r = lean_types::Prod::<Obj, Obj>::new(c[2].clone(), times.into_obj());
                        Dict::of(&c[0]).pure(r.into_obj())
                    },
                )
            },
        )
    })
}

/// `MonadExcept.ofExcept res` over `always.except`: `pure a` for `.ok a`, `throw e` for `.error e`.
fn of_except(d: &Dict, always: &Obj, res: &Obj) -> Obj {
    let ctor = res.ctor().expect("an Except");
    let v = ctor.field(0).clone();
    if ctor.tag() == 1 {
        return d.pure(v);
    }
    let except = MonadAlwaysExcept::<Obj>::cast_ref(always).except();
    Closure::cast_ref(except.throw()).apply2(Obj::boxed(0), v)
}

/// `observing k` over `always.except`: `.ok a` for the action's value, `.error e` for its
/// exception.
fn observing(d: &Dict, always: &Obj, k: Obj) -> Obj {
    let ok = d.bind_with(k, vec![d.inst()], |c, a| {
        Dict::of(&c[0]).pure(lean_types::init::prelude::Except::<Obj, Obj>::ok(a).into_obj())
    });
    let handler = Closure::from_fn_with(vec![d.inst()], 1, |c, mut args| {
        let e = args.pop().expect("the exception");
        Dict::of(&c[0]).pure(lean_types::init::prelude::Except::<Obj, Obj>::error(e).into_obj())
    });
    let except = MonadAlwaysExcept::<Obj>::cast_ref(always).except();
    Closure::cast_ref(except.try_catch()).apply3(Obj::boxed(0), ok, handler.into_obj())
}

/// `res.toTraceResult` of an `ExceptToTraceResult` instance.
fn to_trace_result_of(inst: &Obj, res: Obj) -> TraceResult {
    let r = Closure::cast_ref(ExceptToTraceResult::<Obj, Obj>::cast_ref(inst).to_trace_result())
        .apply1(res);
    lean_types::Boxed::<TraceResult>::from_obj(r).get()
}

/// The `(res, start, stop)` of `withStartStop`.
fn res_start_stop_parts(rss: &Obj) -> (Obj, f64, f64) {
    let p = rss.ctor().expect("a Prod");
    let times = p.field(1).ctor().expect("a Prod");
    let start = lean_types::Boxed::<f64>::cast_ref(times.field(0)).get();
    let stop = lean_types::Boxed::<f64>::cast_ref(times.field(1)).get();
    (p.field(0).clone(), start, stop)
}

/// `trace.profiler.get opts && stop - start > trace.profiler.threshold.unitAdjusted opts`.
fn above_threshold(profiler: bool, opts: &Options, start: f64, stop: f64) -> bool {
    profiler && profiler_threshold_unit_adjusted(opts) < stop - start
}

/// `{ cls, collapsed, tag, result? := some result }`, with the start and stop times when
/// `trace.profiler` is set.
fn node_data(
    cls: Name,
    collapsed: bool,
    tag: LString,
    result: TraceResult,
    profiler: bool,
    start: f64,
    stop: f64,
) -> TraceData {
    let result_q = lean_types::Option::some(lean_types::Boxed::new(result));
    if profiler {
        TraceData::mk(cls, result_q, start, stop, collapsed, tag)
    } else {
        TraceData::mk(cls, result_q, 0.0, 0.0, collapsed, tag)
    }
}

/// `unless clsEnabled || aboveThresh do modifyTraces (oldTraces ++ ·); return (← ofExcept res)`:
/// the traces restored and the result re-raised.
fn restore_traces(d: &Dict, inst_trace: &Obj, always: &Obj, old_traces: Obj, res: Obj) -> Obj {
    let g = traces_fn(vec![old_traces], |c, t| {
        traces_append(Traces::from_obj(c[0].clone()), t)
    });
    let x = modify_trace_state(inst_trace, g);
    d.bind_with(x, vec![d.inst(), always.clone(), res], |c, _| {
        of_except(&Dict::of(&c[0]), &c[1], &c[2])
    })
}

/// `withTraceNode.postCallback opts clsEnabled oldTraces msg resStartStop`: the trace node of the
/// action's result (its message from `msg res`, or a placeholder when that throws), then the result
/// re-raised; without one when the class is disabled and the action stayed below the profiler's
/// threshold.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.withTraceNode.postCallback", erased = [0, 1, 6], boxed, red_arg(x2, x3, x4, x5, x7, x8, x9, x10, x11, x12 borrowed, x13, x14, x15, x16), red_arg_boxed)]
pub fn with_trace_node_post_callback(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    always: MonadAlwaysExcept<Obj>,
    inst_result: ExceptToTraceResult<Obj, Obj>,
    cls: Name,
    collapsed: bool,
    tag: LString,
    opts: &Options,
    cls_enabled: bool,
    old_traces: Traces,
    msg: Obj,
    res_start_stop: ResStartStop,
) -> Obj {
    let (inst_amc, always, inst_result) = (
        inst_amc.into_obj(),
        always.into_obj(),
        inst_result.into_obj(),
    );
    let (old_traces, res_start_stop) = (old_traces.into_obj(), res_start_stop.into_obj());
    let d = Dict::new(&inst_monad);
    let (res, start, stop) = res_start_stop_parts(&res_start_stop);
    let profiler = get_bool(opts, PROFILER.get(), false);
    if !(cls_enabled || above_threshold(profiler, opts, start, stop)) {
        return restore_traces(&d, inst_trace.as_obj(), &always, old_traces, res);
    }
    let data = node_data(
        cls,
        collapsed,
        tag,
        to_trace_result_of(&inst_result, res.clone()),
        profiler,
        start,
        stop,
    );
    let caps = vec![
        d.inst(),
        inst_trace.into_obj(),
        inst_ref.clone().into_obj(),
        inst_amc,
        always,
        old_traces,
        msg,
        res,
        data.into_obj(),
    ];
    d.bind_with(get_ref(inst_ref.as_obj()), caps, |c, r| {
        let d = Dict::of(&c[0]);
        // `try msg res catch _ => pure m!"<exception thrown while producing trace node message>"`.
        let m = Closure::cast_ref(&c[6]).apply1(c[7].clone());
        let handler = Closure::from_fn_with(vec![c[0].clone()], 1, |c, _| {
            let placeholder = crate::data::vocab::message_format::string_to_message_data_port(
                LString::new("<exception thrown while producing trace node message>"),
            );
            Dict::of(&c[0]).pure(placeholder.into_obj())
        });
        let except = MonadAlwaysExcept::<Obj>::cast_ref(&c[4]).except();
        let m = Closure::cast_ref(except.try_catch()).apply3(Obj::boxed(0), m, handler.into_obj());
        let caps = vec![
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            c[3].clone(),
            c[4].clone(),
            c[5].clone(),
            c[7].clone(),
            c[8].clone(),
            r,
        ];
        d.bind_with(m, caps, |c, m| {
            let d = Dict::of(&c[0]);
            let x = add_trace_node(
                Value::from_obj(c[0].clone()),
                Value::from_obj(c[1].clone()),
                Value::from_obj(c[2].clone()),
                Value::from_obj(c[3].clone()),
                Value::from_obj(c[5].clone()),
                Value::from_obj(c[7].clone()),
                Value::from_obj(c[8].clone()),
                Value::from_obj(m),
            );
            d.bind_with(x, vec![c[0].clone(), c[4].clone(), c[6].clone()], |c, _| {
                of_except(&Dict::of(&c[0]), &c[1], &c[2])
            })
        })
    })
}

/// `withTraceNodeBefore.postCallback opts clsEnabled oldTraces ref msg resStartStop`: as
/// `withTraceNode.postCallback`, with the message made before the action ran.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.withTraceNodeBefore.postCallback", erased = [0, 1, 4], boxed, red_arg(x2, x3, x5, x6, x7, x8, x9, x10, x11, x12 borrowed, x13, x14, x15, x16, x17), red_arg_boxed)]
pub fn with_trace_node_before_post_callback(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    always: MonadAlwaysExcept<Obj>,
    inst_result: ExceptToTraceResult<Obj, Obj>,
    cls: Name,
    collapsed: bool,
    tag: LString,
    opts: &Options,
    cls_enabled: bool,
    old_traces: Traces,
    r#ref: Syntax,
    msg: MessageData,
    res_start_stop: ResStartStop,
) -> Obj {
    let (inst_amc, always, inst_result) = (
        inst_amc.into_obj(),
        always.into_obj(),
        inst_result.into_obj(),
    );
    let (old_traces, res_start_stop) = (old_traces.into_obj(), res_start_stop.into_obj());
    let d = Dict::new(&inst_monad);
    let (res, start, stop) = res_start_stop_parts(&res_start_stop);
    let profiler = get_bool(opts, PROFILER.get(), false);
    if !(cls_enabled || above_threshold(profiler, opts, start, stop)) {
        return restore_traces(&d, inst_trace.as_obj(), &always, old_traces, res);
    }
    let data = node_data(
        cls,
        collapsed,
        tag,
        to_trace_result_of(&inst_result, res.clone()),
        profiler,
        start,
        stop,
    );
    let x = add_trace_node(
        inst_monad,
        inst_trace,
        inst_ref,
        Value::from_obj(inst_amc),
        Value::from_obj(old_traces),
        data,
        r#ref,
        msg,
    );
    d.bind_with(x, vec![d.inst(), always, res], |c, _| {
        of_except(&Dict::of(&c[0]), &c[1], &c[2])
    })
}

/// The instances `withTraceNode` and `withTraceNodeBefore` pass along, as closure captures.
struct NodeInsts {
    monad: Obj,
    trace: Obj,
    rf: Obj,
    amc: Obj,
    options: Obj,
    always: Obj,
    lift: Obj,
    result: Obj,
}

impl NodeInsts {
    fn to_caps(&self) -> Vec<Obj> {
        vec![
            self.monad.clone(),
            self.trace.clone(),
            self.rf.clone(),
            self.amc.clone(),
            self.options.clone(),
            self.always.clone(),
            self.lift.clone(),
            self.result.clone(),
        ]
    }
    fn of_caps(c: &[Obj]) -> NodeInsts {
        NodeInsts {
            monad: c[0].clone(),
            trace: c[1].clone(),
            rf: c[2].clone(),
            amc: c[3].clone(),
            options: c[4].clone(),
            always: c[5].clone(),
            lift: c[6].clone(),
            result: c[7].clone(),
        }
    }
}

/// What `withTraceNode` or `withTraceNodeBefore` does once tracing is on: of the instances, the
/// options, whether the class is enabled, the traces collected so far (now reset), `k`, and its own
/// captured values.
type NodeBody = fn(NodeInsts, Options, bool, Obj, Obj, &[Obj]) -> Obj;

/// `withTraceNode`'s and `withTraceNodeBefore`'s common head: `k` alone when no trace is set, or
/// when the class is disabled and the profiler off; else `body`.
fn with_trace_node_head(
    insts: NodeInsts,
    cls: Name,
    k: Obj,
    extra: Vec<Obj>,
    body: NodeBody,
) -> Obj {
    let d = Dict::of(&insts.monad);
    let get_opts =
        lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(MonadOptions::<
            Obj,
        >::cast_ref(
            &insts.options,
        ))
        .clone();
    let mut caps = insts.to_caps();
    caps.push(cls.into_obj());
    caps.push(k);
    caps.extend(extra);
    d.bind_with(get_opts, caps, move |c, opts| {
        let insts = NodeInsts::of_caps(c);
        let d = Dict::of(&insts.monad);
        if !Options::cast_ref(&opts).has_trace() {
            return c[9].clone();
        }
        let enabled = is_tracing_enabled_for(
            Value::from_obj(insts.monad.clone()),
            Value::from_obj(insts.trace.clone()),
            Value::from_obj(insts.options.clone()),
            Name::from_obj(c[8].clone()),
        );
        let mut caps = c.to_vec();
        caps.push(opts);
        d.bind_with(enabled, caps, move |c, enabled| {
            let insts = NodeInsts::of_caps(c);
            let d = Dict::of(&insts.monad);
            let opts = Options::from_obj(c[c.len() - 1].clone());
            let enabled = lean_types::Boxed::<bool>::from_obj(enabled).get();
            if !(enabled || get_bool(&opts, PROFILER.get(), false)) {
                return c[9].clone();
            }
            let reset = get_reset_traces(
                Value::from_obj(insts.monad.clone()),
                Value::from_obj(insts.trace.clone()),
            );
            let mut caps = c.to_vec();
            caps.push(lean_types::Boxed::new(enabled).into_obj());
            d.bind_with(reset, caps, move |c, old_traces| {
                let n = c.len();
                let insts = NodeInsts::of_caps(c);
                let opts = Options::from_obj(c[n - 2].clone());
                let enabled = lean_types::Boxed::<bool>::cast_ref(&c[n - 1]).get();
                body(
                    insts,
                    opts,
                    enabled,
                    old_traces,
                    c[9].clone(),
                    &c[10..n - 2],
                )
            })
        })
    })
}

/// `Lean.withTraceNode cls msg k collapsed tag`: `k` logged as a trace node of `cls`, its message
/// made from its result afterwards (`postCallback`), timed when profiling.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.withTraceNode", erased = [0, 1, 7], boxed, red_arg(x2, x3, x4, x5, x6, x8, x9, x10, x11, x12, x13, x14, x15), red_arg_boxed)]
pub fn with_trace_node(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    inst_options: MonadOptions<Obj>,
    always: MonadAlwaysExcept<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
    inst_result: ExceptToTraceResult<Obj, Obj>,
    cls: Name,
    msg: Obj,
    k: Obj,
    collapsed: bool,
    tag: LString,
) -> Obj {
    let (inst_amc, always, inst_lift, inst_result) = (
        inst_amc.into_obj(),
        always.into_obj(),
        inst_lift.into_obj(),
        inst_result.into_obj(),
    );
    let insts = NodeInsts {
        monad: inst_monad.into_obj(),
        trace: inst_trace.into_obj(),
        rf: inst_ref.into_obj(),
        amc: inst_amc,
        options: inst_options.into_obj(),
        always,
        lift: inst_lift,
        result: inst_result,
    };
    let extra = vec![
        cls.clone().into_obj(),
        msg,
        lean_types::Boxed::new(collapsed).into_obj(),
        tag.into_obj(),
    ];
    with_trace_node_head(
        insts,
        cls,
        k,
        extra,
        |insts, opts, enabled, old_traces, k, extra| {
            let d = Dict::of(&insts.monad);
            let observed = observing(&d, &insts.always, k);
            let rss = with_start_stop(
                Value::from_obj(insts.monad.clone()),
                Value::from_obj(insts.lift.clone()),
                &opts,
                observed,
            );
            let mut caps = insts.to_caps();
            caps.extend_from_slice(extra);
            caps.push(opts.into_obj());
            caps.push(lean_types::Boxed::new(enabled).into_obj());
            caps.push(old_traces);
            d.bind_with(rss, caps, |c, rss| {
                let insts = NodeInsts::of_caps(c);
                with_trace_node_post_callback(
                    Value::from_obj(insts.monad),
                    Value::from_obj(insts.trace),
                    Value::from_obj(insts.rf),
                    Value::from_obj(insts.amc),
                    Value::from_obj(insts.always),
                    Value::from_obj(insts.result),
                    Name::from_obj(c[8].clone()),
                    lean_types::Boxed::<bool>::cast_ref(&c[10]).get(),
                    LString::from_obj(c[11].clone()),
                    Options::cast_ref(&c[12]),
                    lean_types::Boxed::<bool>::cast_ref(&c[13]).get(),
                    Value::from_obj(c[14].clone()),
                    c[9].clone(),
                    Value::from_obj(rss),
                )
            })
        },
    )
}

/// `Lean.withTraceNode' cls k collapsed tag`: `withTraceNode` of a computation that makes its own
/// message (`.ok (_, msg)`), or the exception's message.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.withTraceNode'", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12), red_arg_boxed)]
pub fn with_trace_node_prime(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    inst_options: MonadOptions<Obj>,
    always: MonadAlwaysExcept<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
    cls: Name,
    k: Obj,
    collapsed: bool,
    tag: LString,
) -> Obj {
    let d = Dict::new(&inst_monad);
    let msg = Closure::from_fn_with(vec![d.inst()], 1, |c, mut args| {
        let res = args.pop().expect("the result");
        let ctor = res.ctor().expect("an Except");
        let m = if ctor.tag() == 1 {
            ctor.field(0).ctor().expect("a Prod").field(1).clone()
        } else {
            let e = lean_types::lean::exception::Exception::cast_ref(ctor.field(0));
            crate::env::exception::to_message_data(e.clone()).into_obj()
        };
        Dict::of(&c[0]).pure(m)
    });
    let inst_result = inst_except_to_trace_result();
    let x = with_trace_node(
        inst_monad,
        inst_trace,
        inst_ref,
        inst_amc,
        inst_options,
        always,
        inst_lift,
        inst_result,
        cls,
        msg.into_obj(),
        k,
        collapsed,
        tag,
    );
    // `Prod.fst <$> …`.
    d.bind_with(x, vec![d.inst()], |c, p| {
        Dict::of(&c[0]).pure(p.ctor().expect("a Prod").field(0).clone())
    })
}

/// `Lean.withTraceNodeBefore cls msg k collapsed tag`: as `withTraceNode`, with the message made
/// (in its context, at the current reference) before `k` runs.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.withTraceNodeBefore", erased = [0, 1, 4], boxed, red_arg(x2, x3, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15), red_arg_boxed)]
pub fn with_trace_node_before(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_amc: AddMessageContext<Obj>,
    inst_options: MonadOptions<Obj>,
    always: MonadAlwaysExcept<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
    inst_result: ExceptToTraceResult<Obj, Obj>,
    cls: Name,
    msg: Obj,
    k: Obj,
    collapsed: bool,
    tag: LString,
) -> Obj {
    let (inst_amc, always, inst_lift, inst_result) = (
        inst_amc.into_obj(),
        always.into_obj(),
        inst_lift.into_obj(),
        inst_result.into_obj(),
    );
    let insts = NodeInsts {
        monad: inst_monad.into_obj(),
        trace: inst_trace.into_obj(),
        rf: inst_ref.into_obj(),
        amc: inst_amc,
        options: inst_options.into_obj(),
        always,
        lift: inst_lift,
        result: inst_result,
    };
    let extra = vec![
        cls.clone().into_obj(),
        msg,
        lean_types::Boxed::new(collapsed).into_obj(),
        tag.into_obj(),
    ];
    with_trace_node_head(
        insts,
        cls,
        k,
        extra,
        |insts, opts, enabled, old_traces, k, extra| {
            let d = Dict::of(&insts.monad);
            let mut caps = insts.to_caps();
            caps.extend_from_slice(extra);
            caps.push(opts.into_obj());
            caps.push(lean_types::Boxed::new(enabled).into_obj());
            caps.push(old_traces);
            caps.push(k);
            d.bind_with(get_ref(&insts.rf), caps, |c, r| {
                let insts = NodeInsts::of_caps(c);
                let d = Dict::of(&insts.monad);
                // `withRef ref do addMessageContext (← msg ())`.
                let m = Closure::cast_ref(&c[9]).apply1(Obj::boxed(0));
                let amc = insts.amc.clone();
                let m = d.bind_with(m, vec![amc], |c, m| add_message_context(&c[0], m));
                let with_ref = MonadRef::<Obj>::cast_ref(&insts.rf).with_ref().clone();
                let m = d.bind_with(
                    get_ref(&insts.rf),
                    vec![r.clone(), with_ref, m],
                    |c, old| {
                        let r = slean_init::core_data::init::prelude::replace_ref(
                            Syntax::cast_ref(&c[0]),
                            Syntax::cast_ref(&old),
                        );
                        Closure::cast_ref(&c[1]).apply3(Obj::boxed(0), r.into_obj(), c[2].clone())
                    },
                );
                let mut caps = c.to_vec();
                caps.push(r);
                d.bind_with(m, caps, |c, m| {
                    let insts = NodeInsts::of_caps(c);
                    let d = Dict::of(&insts.monad);
                    let observed = observing(&d, &insts.always, c[15].clone());
                    let opts = Options::cast_ref(&c[12]);
                    let rss = with_start_stop(
                        Value::from_obj(insts.monad.clone()),
                        Value::from_obj(insts.lift.clone()),
                        opts,
                        observed,
                    );
                    let mut caps = c.to_vec();
                    caps.push(m);
                    d.bind_with(rss, caps, |c, rss| {
                        let insts = NodeInsts::of_caps(c);
                        with_trace_node_before_post_callback(
                            Value::from_obj(insts.monad),
                            Value::from_obj(insts.trace),
                            Value::from_obj(insts.rf),
                            Value::from_obj(insts.amc),
                            Value::from_obj(insts.always),
                            Value::from_obj(insts.result),
                            Name::from_obj(c[8].clone()),
                            lean_types::Boxed::<bool>::cast_ref(&c[10]).get(),
                            LString::from_obj(c[11].clone()),
                            Options::cast_ref(&c[12]),
                            lean_types::Boxed::<bool>::cast_ref(&c[13]).get(),
                            Value::from_obj(c[14].clone()),
                            Syntax::from_obj(c[16].clone()),
                            MessageData::from_obj(c[17].clone()),
                            Value::from_obj(rss),
                        )
                    })
                })
            })
        },
    )
}

/// `Lean.printTraces`: each trace's message, formatted, printed on its own line (`IO.println`,
/// both lifted into the monad).
#[lean_obj::lean_export("Lean.printTraces", erased = [0], red_arg(x1, x2, x3))]
pub fn print_traces(
    inst_monad: Monad<Obj>,
    inst_trace: MonadTrace<Obj>,
    inst_lift: MonadLiftT<Obj, Obj>,
) -> Obj {
    let inst_lift = inst_lift.into_obj();
    let d = Dict::new(&inst_monad);
    let get = inst_trace.get_trace_state().clone();
    d.bind_with(get, vec![d.inst(), inst_lift], |c, s| {
        let d = Dict::of(&c[0]);
        let items: Vec<Obj> = traces_to_array(TraceState::cast_ref(&s).traces())
            .into_iter()
            .map(|e| e.msg().clone().into_obj())
            .collect();
        let done = d.fold_with(
            LArray::from_vec(items),
            0,
            Obj::boxed(0),
            vec![c[1].clone()],
            |d, c, _, msg| {
                let fmt = message_data_format_pap(msg.clone(), Obj::boxed(0));
                let fmt = base_io_to_io_pap(Obj::boxed(0), fmt.into_obj());
                let x = monad_lift(&c[0], fmt.into_obj());
                d.bind_with(x, vec![c[0].clone()], |c, fmt| {
                    let println =
                        io_println_pap(Obj::boxed(0), inst_to_string_format_pap().into_obj(), fmt);
                    monad_lift(&c[0], println.into_obj())
                })
            },
        );
        d.bind_with(done, vec![c[0].clone()], |c, _| {
            Dict::of(&c[0]).pure(Obj::boxed(0))
        })
    })
}

/// `(String.Pos.Raw × String.Pos.Raw)`'s `BEq` and `Hashable` instances, as compiled code builds
/// them.
fn pos_pair_instances() -> (Obj, Obj) {
    let beq_pos = inst_beq_of_decidable_eq_pap(inst_decidable_eq_raw_pap().into_obj()).into_obj();
    let beq = inst_beq_prod_pap(beq_pos.clone(), beq_pos).into_obj();
    let hash_pos = string_hashable_raw_hash_pap().into_obj();
    let hashable = inst_hashable_prod_pap(hash_pos.clone(), hash_pos).into_obj();
    (beq, hashable)
}

/// `∅ : Std.HashMap _ _`: `Raw.mk 0 (Array.replicate 16 .nil)`.
fn empty_hash_map() -> Obj {
    let buckets: Vec<Obj> = (0..16).map(|_| Obj::boxed(0)).collect();
    Obj::new_ctor(
        0,
        [
            Nat::from_u64(0).into_obj(),
            LArray::from_vec(buckets).into_obj(),
        ],
        0,
    )
    .finish()
}

/// `m.toArray`: the buckets in order, each association list from its head.
fn hash_map_to_array(m: &Obj) -> Vec<Obj> {
    let raw = m.ctor().expect("a HashMap");
    let buckets = LArray::<Obj>::cast_ref(raw.field(1));
    let mut out = Vec::new();
    for bucket in buckets.iter() {
        let mut l = bucket.clone();
        while let Some(cons) = l.ctor() {
            out.push(
                lean_types::Prod::<Obj, Obj>::new(cons.field(0).clone(), cons.field(1).clone())
                    .into_obj(),
            );
            let next = cons.field(2).clone();
            l = next;
        }
    }
    out
}

/// `Lean.addTraceAsMessages`: the collected traces (taken out of the state) logged as information
/// messages, one per source range (`trace` nodes in a synthetic root, in order of their start
/// positions); nothing while the profile is exported.
#[lean_obj::lean_export("Lean.addTraceAsMessages", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn add_trace_as_messages(
    inst_options: MonadOptions<Obj>,
    inst_monad: Monad<Obj>,
    inst_ref: MonadRef<Obj>,
    inst_log: MonadLog<Obj>,
    inst_trace: MonadTrace<Obj>,
) -> Obj {
    let inst_log = inst_log.into_obj();
    let d = Dict::new(&inst_monad);
    let get_opts =
        lean_types::lean::data::options::MonadOptionsApi::get_options_unrestricted(&inst_options)
            .clone();
    let caps = vec![
        d.inst(),
        inst_ref.into_obj(),
        inst_log,
        inst_trace.into_obj(),
    ];
    d.bind_with(get_opts, caps, |c, opts| {
        let d = Dict::of(&c[0]);
        if profiler_is_exporting(Options::cast_ref(&opts)) {
            return d.pure(Obj::boxed(0));
        }
        let reset = get_reset_traces(Value::from_obj(c[0].clone()), Value::from_obj(c[3].clone()));
        d.bind_with(
            reset,
            vec![c[0].clone(), c[1].clone(), c[2].clone()],
            |c, traces| {
                let d = Dict::of(&c[0]);
                let traces = Traces::from_obj(traces);
                if slean_rt::containers::PersistentArrayExt::size(&traces) == 0 {
                    return d.pure(Obj::boxed(0));
                }
                let items: Vec<Obj> = traces_to_array(&traces)
                    .into_iter()
                    .map(|e| e.into_obj())
                    .collect();
                // `for traceElem in traces do …`: each trace under its range, at the current reference.
                let grouped = d.fold_with(
                    LArray::from_vec(items),
                    0,
                    empty_hash_map(),
                    vec![c[1].clone()],
                    |d, c, m, e| {
                        let get = get_ref(&c[0]);
                        d.bind_with(get, vec![d.inst(), m, e.clone()], |c, cur| {
                            let e = TraceElem::cast_ref(&c[2]);
                            let r = slean_init::core_data::init::prelude::replace_ref(
                                e.r#ref(),
                                Syntax::cast_ref(&cur),
                            );
                            let pos = match slean_init::core_data::init::prelude::syntax_get_pos_q(
                                &r, false,
                            )
                            .get()
                            {
                                Some(p) => p.clone(),
                                None => lean_types::init::prelude::PosRaw::mk(Nat::from_u64(0)),
                            };
                            let end_pos =
                                match slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
                                    &r, false,
                                )
                                .get()
                                {
                                    Some(p) => p.clone(),
                                    None => pos.clone(),
                                };
                            let key = lean_types::Prod::<Obj, Obj>::new(
                                pos.into_obj(),
                                end_pos.into_obj(),
                            )
                            .into_obj();
                            let (beq, hashable) = pos_pair_instances();
                            let msgs = hash_map_get_d(
                                beq.clone(),
                                hashable.clone(),
                                c[1].clone(),
                                key.clone(),
                                LArray::<Obj>::new().into_obj(),
                            );
                            let msgs =
                                LArray::<Obj>::from_obj(msgs).push(e.msg().clone().into_obj());
                            let m =
                                hash_map_insert(beq, hashable, c[1].clone(), key, msgs.into_obj());
                            Dict::of(&c[0]).pure(m)
                        })
                    },
                );
                d.bind_with(grouped, vec![c[0].clone(), c[2].clone()], |c, m| {
                    let d = Dict::of(&c[0]);
                    let pairs = hash_map_to_array(&m);
                    let size = pairs.len();
                    let lt = crate::data::data::lsp::closure_fn(2, |args| {
                        let start = |p: &Obj| {
                            let range = p
                                .ctor()
                                .expect("a Prod")
                                .field(0)
                                .ctor()
                                .expect("a Prod")
                                .field(0)
                                .clone();
                            lean_types::init::prelude::PosRaw::from_obj(range)
                                .byte_idx()
                                .clone()
                        };
                        lean_types::Boxed::new(start(&args[0]) < start(&args[1])).into_obj()
                    });
                    let hi = Nat::from_u64(size.saturating_sub(1) as u64);
                    let sorted = array_qsort(
                        LArray::from_vec(pairs).into_obj(),
                        lt.into_obj(),
                        Nat::from_u64(0).into_obj(),
                        hi.into_obj(),
                    );
                    let sorted = LArray::<Obj>::from_obj(sorted);
                    let logged = d.fold_with(
                        sorted,
                        0,
                        Obj::boxed(0),
                        vec![c[1].clone()],
                        |d, c, _, p| {
                            use lean_types::lean::log::{MonadLog, MonadLogApi as _};
                            let p = p.ctor().expect("a Prod");
                            let range = p.field(0).ctor().expect("a Prod");
                            let data = TraceData::mk(
                                Name::anonymous(),
                                lean_types::Option::none(),
                                0.0,
                                0.0,
                                true,
                                LString::new(""),
                            );
                            let node = MessageData::trace(
                                data,
                                crate::lean_globals::lean::message::NIL.get().clone(),
                                LArray::from_obj(p.field(1).clone()),
                            );
                            let data = MessageData::tagged(TRACE.get().clone(), node);
                            let log = MonadLog::<Obj>::cast_ref(&c[0]);
                            let caps = vec![
                                d.inst(),
                                c[0].clone(),
                                data.into_obj(),
                                range.field(0).clone(),
                                range.field(1).clone(),
                            ];
                            d.bind_with(log.get_file_name().clone(), caps, |c, file_name| {
                                let d = Dict::of(&c[0]);
                                let log = MonadLog::<Obj>::cast_ref(&c[1]);
                                let get_file_map = log.to_monad_file_map().as_obj().clone();
                                let mut caps = c.to_vec();
                                caps.push(file_name);
                                d.bind_with(get_file_map, caps, |c, file_map| {
                                    let msg = crate::elab::exception::mk_message_core(
                                        LString::from_obj(c[5].clone()),
                                        Value::from_obj(file_map),
                                        MessageData::from_obj(c[2].clone()),
                                        lean_types::lean::message::MessageSeverity::from_repr(0),
                                        lean_types::init::prelude::PosRaw::cast_ref(&c[3]),
                                        lean_types::init::prelude::PosRaw::cast_ref(&c[4]),
                                    );
                                    let log = MonadLog::<Obj>::cast_ref(&c[1]);
                                    Closure::cast_ref(log.log_message()).apply1(msg.into_obj())
                                })
                            })
                        },
                    );
                    d.bind_with(logged, vec![c[0].clone()], |c, _| {
                        Dict::of(&c[0]).pure(Obj::boxed(0))
                    })
                })
            },
        )
    })
}

/// `instance [MonadLift m n] [MonadTrace m] : MonadTrace n`: each operation lifted.
#[lean_obj::lean_export("Lean.instMonadTraceOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_trace_of_monad_lift(
    inst_lift: MonadLift<Obj>,
    inst_trace: MonadTrace<Obj>,
) -> MonadTrace<Obj> {
    let inst_lift = inst_lift.into_obj();
    let lift = |x: Obj| Closure::cast_ref(&inst_lift).apply2(Obj::boxed(0), x);
    let modify = Closure::from_fn_with(
        vec![inst_trace.modify_trace_state().clone(), inst_lift.clone()],
        1,
        |c, mut args| {
            let f = args.pop().expect("the function");
            let x = Closure::cast_ref(&c[0]).apply1(f);
            Closure::cast_ref(&c[1]).apply2(Obj::boxed(0), x)
        },
    );
    let get = lift(inst_trace.get_trace_state().clone());
    let get_inherited = lift(inst_trace.get_inherited_trace_options().clone());
    MonadTrace::mk(modify.into_obj(), get, get_inherited)
}

/// `instance : MonadAlwaysExcept ε (EIO ε)`.
#[lean_obj::lean_export("Lean.instMonadAlwaysExceptEIO", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_monad_always_except_eio() -> MonadAlwaysExcept<Obj> {
    MonadAlwaysExcept::from_obj(inst_monad_except_of_eio())
}

/// `instance [MonadAlwaysExcept ε m] : MonadAlwaysExcept ε (StateT σ m)`.
#[lean_obj::lean_export("Lean.instMonadAlwaysExceptStateT", erased = [0, 2, 3], red_arg(x1, x4))]
pub fn inst_monad_always_except_state_t(
    inst_monad: Monad<Obj>,
    always: MonadAlwaysExcept<Obj>,
) -> MonadAlwaysExcept<Obj> {
    let (inst_monad, always) = (inst_monad.into_obj(), always.into_obj());
    MonadAlwaysExcept::mk(MonadExceptOf::mk(
        state_t_except_throw(always.clone(), inst_monad).into_obj(),
        state_t_except_try_catch(always).into_obj(),
    ))
}

/// `instance [MonadAlwaysExcept ε m] : MonadAlwaysExcept ε (StateRefT' ω σ m)`.
#[lean_obj::lean_export("Lean.instMonadAlwaysExceptStateRefT'", erased = [0, 1, 2, 3], red_arg(x4))]
pub fn inst_monad_always_except_state_ref_t_prime(
    always: MonadAlwaysExcept<Obj>,
) -> MonadAlwaysExcept<Obj> {
    let always = always.into_obj();
    MonadAlwaysExcept::mk(MonadExceptOf::mk(
        state_ref_t_except_throw(always.clone()).into_obj(),
        state_ref_t_except_try_catch(always).into_obj(),
    ))
}

/// `instance [MonadAlwaysExcept ε m] : MonadAlwaysExcept ε (ReaderT ρ m)`.
#[lean_obj::lean_export("Lean.instMonadAlwaysExceptReaderT", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_always_except_reader_t(always: MonadAlwaysExcept<Obj>) -> MonadAlwaysExcept<Obj> {
    let always = always.into_obj();
    MonadAlwaysExcept::mk(MonadExceptOf::mk(
        reader_t_except_throw(always.clone()).into_obj(),
        reader_t_except_try_catch(always).into_obj(),
    ))
}

/// `instance [MonadAlwaysExcept ε m] [STWorld ω m] [BEq α] [Hashable α] : MonadAlwaysExcept ε
/// (MonadCacheT α β m)`.
#[lean_obj::lean_export("Lean.instMonadAlwaysExceptMonadCacheT", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn inst_monad_always_except_monad_cache_t(
    always: MonadAlwaysExcept<Obj>,
    inst_world: STWorld<Obj>,
    inst_beq: BEq<Obj>,
    inst_hashable: Hashable<Obj>,
) -> MonadAlwaysExcept<Obj> {
    MonadAlwaysExcept::from_obj(monad_cache_t_inst_monad_except_of(
        inst_world.into_obj(),
        inst_beq.into_obj(),
        inst_hashable.into_obj(),
        always.into_obj(),
    ))
}

/// `bombEmoji`.
#[lean_obj::lean_export("Lean.bombEmoji", module = "Lean.Util.Trace")]
pub fn bomb_emoji() -> LString {
    LString::new("💥️")
}

/// `checkEmoji`.
#[lean_obj::lean_export("Lean.checkEmoji", module = "Lean.Util.Trace")]
pub fn check_emoji() -> LString {
    LString::new("✅️")
}

/// `crossEmoji`.
#[lean_obj::lean_export("Lean.crossEmoji", module = "Lean.Util.Trace")]
pub fn cross_emoji() -> LString {
    LString::new("❌️")
}

/// An `ExceptToTraceResult` instance of a Rust function.
fn except_to_trace_result_inst(f: fn(&Obj) -> TraceResult) -> ExceptToTraceResult<Obj, Obj> {
    let c = crate::data::data::lsp::closure_fn(1, move |args| {
        lean_types::Boxed::new(f(&args[0])).into_obj()
    });
    ExceptToTraceResult::mk(c.into_obj())
}

/// The value of an `Except` (`None` for `.error`).
fn except_ok(res: &Obj) -> Option<Obj> {
    let ctor = res.ctor().expect("an Except");
    (ctor.tag() == 1).then(|| ctor.field(0).clone())
}

/// `instance : ExceptToTraceResult ε Bool`: `.error`, `.ok true` a success, `.ok false` a failure.
#[lean_obj::lean_export("Lean.instExceptToTraceResultBool", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_except_to_trace_result_bool() -> ExceptToTraceResult<Obj, Obj> {
    except_to_trace_result_inst(|res| match except_ok(res) {
        None => TraceResult::Error,
        Some(b) if lean_types::Boxed::<bool>::cast_ref(&b).get() => TraceResult::Success,
        Some(_) => TraceResult::Failure,
    })
}

/// `instance : ExceptToTraceResult ε (Option α)`: `.error`, `.ok (some _)` a success, `.ok none` a
/// failure.
#[lean_obj::lean_export("Lean.instExceptToTraceResultOption", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_except_to_trace_result_option() -> ExceptToTraceResult<Obj, Obj> {
    except_to_trace_result_inst(|res| match except_ok(res) {
        None => TraceResult::Error,
        Some(o) if o.ctor().is_some() => TraceResult::Success,
        Some(_) => TraceResult::Failure,
    })
}

/// `instance : ExceptToTraceResult ε Expr`: `.error`, `.ok e` a failure when `e` has a synthetic
/// sorry, else a success.
#[lean_obj::lean_export("Lean.instExceptToTraceResultExpr", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_except_to_trace_result_expr() -> ExceptToTraceResult<Obj, Obj> {
    except_to_trace_result_inst(|res| match except_ok(res) {
        None => TraceResult::Error,
        Some(e) => {
            if crate::data::util::sorry::has_synthetic_sorry(
                lean_types::lean::expr::Expr::cast_ref(&e),
            ) {
                TraceResult::Failure
            } else {
                TraceResult::Success
            }
        }
    })
}

/// `instance (priority := low) : ExceptToTraceResult ε α`: `.error`, else a success.
#[lean_obj::lean_export("Lean.instExceptToTraceResult", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_except_to_trace_result() -> ExceptToTraceResult<Obj, Obj> {
    except_to_trace_result_inst(|res| match except_ok(res) {
        None => TraceResult::Error,
        Some(_) => TraceResult::Success,
    })
}

/// `Lean.Except.toTraceResult e`: the instance's `toTraceResult e`.
#[lean_obj::lean_export("Lean.Except.toTraceResult", erased = [0, 1], boxed, red_arg(x2, x3), red_arg_boxed, ret_repr = u8)]
pub fn except_to_trace_result(
    inst: ExceptToTraceResult<Obj, Obj>,
    e: lean_types::init::prelude::Except<Obj, Obj>,
) -> TraceResult {
    to_trace_result_of(inst.as_obj(), e.into_obj())
}

/// The quotation context `expandTraceMacro`'s syntax is built in: the current reference's
/// `SourceInfo.fromRef` and the macro scope of the main module.
struct TraceQuot {
    info: lean_types::init::prelude::SourceInfo,
    main_module: Name,
    scope: Nat,
}

impl TraceQuot {
    fn atom(&self, s: &str) -> Syntax {
        Syntax::atom(self.info.clone(), LString::new(s))
    }
    fn node(&self, kind: Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), kind, LArray::from_vec(args))
    }
    /// A hygienic identifier: `raw` as written, `val` in the quotation's macro scope.
    fn ident(
        &self,
        raw: &str,
        val: Name,
        pre: Vec<lean_types::init::prelude::Preresolved>,
    ) -> Syntax {
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(LString::new(raw)),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.main_module.clone(),
                val,
                self.scope.clone(),
            ),
            lean_types::List::from_vec(pre),
        )
    }
    /// `hygieneInfo` (the hygienic `(`'s identifier, its preresolution the namespace `Lean`).
    fn hygiene_info(&self) -> Syntax {
        let ns = lean_types::init::prelude::Preresolved::namespace(name("Lean"));
        self.node(
            name("hygieneInfo"),
            vec![self.ident("", Name::anonymous(), vec![ns])],
        )
    }
    /// `(` as the hygienic parenthesis.
    fn lparen(&self) -> Syntax {
        self.node(
            name("Lean.Parser.Term.hygienicLParen"),
            vec![self.atom("("), self.hygiene_info()],
        )
    }
}

/// `quote n` (`Quote Name`): `` `n `` as a name literal when it can be written so, else
/// `quoteNameMk n`.
fn quote_name(n: Name) -> Syntax {
    match slean_init::core_data::init::meta::defs::get_escaped_name_parts_q(
        lean_types::List::from_vec(vec![]),
        n.clone(),
    )
    .get()
    {
        None => {
            Syntax::from_obj(slean_init::core_data::init::meta::defs::quote_name_mk(n).into_obj())
        }
        Some(parts) => {
            let parts: Vec<String> = parts.iter().map(|s| s.as_str().to_string()).collect();
            let lit = slean_init::core_data::init::meta::defs::syntax_mk_name_lit(
                LString::new(&format!("`{}", parts.join("."))),
                lean_types::init::prelude::SourceInfo::none(),
            );
            Syntax::node(
                lean_types::init::prelude::SourceInfo::none(),
                name("Lean.Parser.Term.quotedName"),
                LArray::from_vec(vec![Syntax::from_obj(lit.into_obj())]),
            )
        }
    }
}

/// `expandTraceMacro id s` (private, `trace[id] s`'s expansion): the message (`m! s` for an
/// interpolated string, else `(s : MessageData)`) and
/// `do let cls := `id; if (← Lean.isTracingEnabledFor cls) then Lean.addTrace cls msg`.
#[lean_obj::lean_export("_private.Lean.Util.Trace.0.Lean.expandTraceMacro", boxed)]
pub fn expand_trace_macro(
    id: &Syntax,
    s: Syntax,
    ctx: &lean_types::init::prelude::Context,
    state: lean_types::init::prelude::State,
) -> Obj {
    let c = ctx.as_obj().ctor().expect("a Macro.Context");
    let q = TraceQuot {
        info: slean_init::core_data::init::prelude::source_info_from_ref(
            Syntax::cast_ref(c.field(5)),
            false,
        ),
        main_module: Name::from_obj(c.field(1).clone()),
        scope: Nat::from_obj(c.field(2).clone()),
    };
    let is_interpolated = slean_init::core_data::init::prelude::syntax_get_kind(s.clone())
        == name("interpolatedStrKind");
    let msg = if is_interpolated {
        q.node(name("Lean.termM!_"), vec![q.atom("m!"), s])
    } else {
        let decl = lean_types::init::prelude::Preresolved::decl(
            name("Lean.MessageData"),
            lean_types::List::from_vec(vec![]),
        );
        let ns = lean_types::init::prelude::Preresolved::namespace(name("Lean.MessageData"));
        let ty = q.ident("MessageData", name("MessageData"), vec![decl, ns]);
        q.node(
            name("Lean.Parser.Term.typeAscription"),
            vec![
                q.lparen(),
                s,
                q.atom(":"),
                q.node(name("null"), vec![ty]),
                q.atom(")"),
            ],
        )
    };
    let null = |args: Vec<Syntax>| q.node(name("null"), args);
    let cls = q.ident("cls", name("cls"), vec![]);
    let cls_name = slean_init::core_data::init::prelude::name_erase_macro_scopes(
        &slean_init::core_data::init::prelude::syntax_get_id(id),
    );
    // `let cls := `id`.
    let let_id_decl = q.node(
        name("Lean.Parser.Term.letIdDecl"),
        vec![
            q.node(name("Lean.Parser.Term.letId"), vec![cls.clone()]),
            null(vec![]),
            null(vec![]),
            q.atom(":="),
            quote_name(cls_name),
        ],
    );
    let do_let = q.node(
        name("Lean.Parser.Term.doLet"),
        vec![
            q.atom("let"),
            null(vec![]),
            q.node(name("Lean.Parser.Term.letConfig"), vec![null(vec![])]),
            q.node(name("Lean.Parser.Term.letDecl"), vec![let_id_decl]),
        ],
    );
    let item = |x: Syntax| q.node(name("Lean.Parser.Term.doSeqItem"), vec![x, null(vec![])]);
    let decl = |n: &str| {
        lean_types::init::prelude::Preresolved::decl(name(n), lean_types::List::from_vec(vec![]))
    };
    // `if (← Lean.isTracingEnabledFor cls) then Lean.addTrace cls msg`.
    let enabled = q.node(
        name("Lean.Parser.Term.app"),
        vec![
            q.ident(
                "Lean.isTracingEnabledFor",
                name("Lean.isTracingEnabledFor"),
                vec![decl("Lean.isTracingEnabledFor")],
            ),
            null(vec![cls.clone()]),
        ],
    );
    let nested = q.node(
        name("Lean.Parser.Term.nestedAction"),
        vec![
            q.atom("←"),
            q.node(name("Lean.Parser.Term.doExpr"), vec![enabled]),
        ],
    );
    let cond = q.node(
        name("Lean.Parser.Term.paren"),
        vec![q.lparen(), nested, q.atom(")")],
    );
    let add = q.node(
        name("Lean.Parser.Term.app"),
        vec![
            q.ident(
                "Lean.addTrace",
                name("Lean.addTrace"),
                vec![decl("Lean.addTrace")],
            ),
            null(vec![cls, msg]),
        ],
    );
    let then_seq = q.node(
        name("Lean.Parser.Term.doSeqIndent"),
        vec![null(vec![item(
            q.node(name("Lean.Parser.Term.doExpr"), vec![add]),
        )])],
    );
    let do_if = q.node(
        name("Lean.Parser.Term.doIf"),
        vec![
            q.atom("if"),
            q.node(name("Lean.Parser.Term.doIfProp"), vec![null(vec![]), cond]),
            q.atom("then"),
            then_seq,
            null(vec![]),
            null(vec![]),
        ],
    );
    let body = q.node(
        name("Lean.Parser.Term.doSeqIndent"),
        vec![null(vec![item(do_let), item(do_if)])],
    );
    let stx = q.node(name("Lean.Parser.Term.doNested"), vec![q.atom("do"), body]);
    Obj::new_ctor(0, [stx.into_obj(), state.into_obj()], 0).finish()
}

/// `builtin_initialize registerTraceClass `cls (inherited := b)` blocks' `initFn`s, one line per
/// block, for a module's ported startup code: `builtin_trace_classes! { module ["Lean", "Meta",
/// "Tactic", "Cbv"]; namespace ["Lean"]; init_fn_cbv = 4268171306: "Meta.Tactic.cbv", false; }`
/// defines `pub fn init_fn_cbv()`, which registers the class with `ref := decl_name%`, the
/// `initFn`'s own name (`_private.<module>.0.<namespace>.initFn._@.<module>.<ctx>._hygCtx._hyg.2`).
#[macro_export]
macro_rules! builtin_trace_classes {
    (module $m:expr; namespace $ns:expr; $($(#[$doc:meta])* $init:ident = $ctx:literal : $cls:literal, $inh:literal;)*) => {$(
        $(#[$doc])*
        #[doc = concat!("`builtin_initialize registerTraceClass `", $cls, "` (inherited := ", stringify!($inh), "): its `initFn`.")]
        pub fn $init() -> Result<::lean_obj::Obj, ::lean_types::init::system::io_error::Error> {
            let module: &[&str] = &$m;
            let mut name: ::std::vec::Vec<&str> = (&$ns as &[&str]).to_vec();
            name.push("initFn");
            let r = crate::core::rt::names::hygienic_private_name(module, &name, $ctx, 2);
            $crate::data::util::trace::register_trace_class(
                ::lean_obj::Shared::new($crate::data::data::options::name($cls)).into_inner(),
                $inh,
                r,
            )
        }
    )*};
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.MonadTrace.getInheritedTraceOptions._autoParam", module = "Lean.Util.Trace")] pub c_l_lean_monadtrace_getinheritedtraceoptions_autoparam "Lean.MonadTrace.getInheritedTraceOptions._autoParam" = {
        let v1219_x_1 = boxed(0);
        let v1218_x_1 = s("get");
        let v1218_x_2 = s("inheritedTraceOptions");
        let v1219_x_2 = f_l_lean_name_mkstr2(v1218_x_2.clone(), v1218_x_1.clone());
        let v1215_x_1 = nat(25);
        let v1215_x_2 = nat(0);
        let v1215_x_3 = s("inheritedTraceOptions.get");
        let v1219_x_3 = ctor(0, [v1215_x_3.clone(), v1215_x_2.clone(), v1215_x_1.clone()], 0).finish();
        let v1219_x_4 = boxed(2);
        let v1220_x_1 = ctor(3, [v1219_x_4.clone(), v1219_x_3.clone(), v1219_x_2.clone(), v1219_x_1.clone()], 0).finish();
        let v1220_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_13();
        let v1221_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1220_x_2.clone()).push(v1220_x_1.clone()));
        let v1221_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_11();
        let v1221_x_3 = boxed(2);
        let v1222_x_1 = ctor(1, [v1221_x_3.clone(), v1221_x_2.clone(), v1221_x_1.clone()], 0).finish();
        let v1222_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1223_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1222_x_2.clone()).push(v1222_x_1.clone()));
        let v1223_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_9();
        let v1223_x_3 = boxed(2);
        let v1224_x_1 = ctor(1, [v1223_x_3.clone(), v1223_x_2.clone(), v1223_x_1.clone()], 0).finish();
        let v1224_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1225_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1224_x_2.clone()).push(v1224_x_1.clone()));
        let v1225_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_7();
        let v1225_x_3 = boxed(2);
        let v1226_x_1 = ctor(1, [v1225_x_3.clone(), v1225_x_2.clone(), v1225_x_1.clone()], 0).finish();
        let v1226_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1227_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1226_x_2.clone()).push(v1226_x_1.clone()));
        let v1227_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_4();
        let v1227_x_3 = boxed(2);
        ctor(1, [v1227_x_3.clone(), v1227_x_2.clone(), v1227_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_1 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_10 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_11 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_11" = {
        let x_1 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_10();
        let x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_2();
        let x_3 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_1();
        let x_4 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_13 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_13" = {
        let v1213_x_1 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_10();
        let x_1 = f_l_lean_mkatom(v1213_x_1.clone());
        let x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_2 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_4 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_4" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_2();
        let x_3 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_1();
        let x_4 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_7 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_7" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_2();
        let x_3 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_1();
        let x_4 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_9 "Lean.MonadTrace.getInheritedTraceOptions._autoParam._closed_9" = {
        let x_1 = s("null");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.registerTraceClass._auto_1", module = "Lean.Util.Trace")] pub c_l_lean_registertraceclass_auto_1 "Lean.registerTraceClass._auto_1" = {
        let v1653_x_1 = s("decl_name%");
        let v1654_x_1 = f_l_lean_mkatom(v1653_x_1.clone());
        let v1654_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1655_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1654_x_2.clone()).push(v1654_x_1.clone()));
        let v1651_x_1 = s("declName");
        let v1651_x_2 = s("Term");
        let v1651_x_3 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_1();
        let v1651_x_4 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0();
        let v1655_x_2 = f_l_lean_name_mkstr4(v1651_x_4.clone(), v1651_x_3.clone(), v1651_x_2.clone(), v1651_x_1.clone());
        let v1655_x_3 = boxed(2);
        let v1656_x_1 = ctor(1, [v1655_x_3.clone(), v1655_x_2.clone(), v1655_x_1.clone()], 0).finish();
        let v1656_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_13();
        let v1657_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1656_x_2.clone()).push(v1656_x_1.clone()));
        let v1657_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_11();
        let v1657_x_3 = boxed(2);
        let v1658_x_1 = ctor(1, [v1657_x_3.clone(), v1657_x_2.clone(), v1657_x_1.clone()], 0).finish();
        let v1658_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1646_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1658_x_2.clone()).push(v1658_x_1.clone()));
        let v1646_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_9();
        let v1646_x_3 = boxed(2);
        let v1647_x_1 = ctor(1, [v1646_x_3.clone(), v1646_x_2.clone(), v1646_x_1.clone()], 0).finish();
        let v1647_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1648_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1647_x_2.clone()).push(v1647_x_1.clone()));
        let v1648_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_7();
        let v1648_x_3 = boxed(2);
        let v1649_x_1 = ctor(1, [v1648_x_3.clone(), v1648_x_2.clone(), v1648_x_1.clone()], 0).finish();
        let v1649_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_5();
        let v1650_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1649_x_2.clone()).push(v1649_x_1.clone()));
        let v1650_x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_4();
        let v1650_x_3 = boxed(2);
        ctor(1, [v1650_x_3.clone(), v1650_x_2.clone(), v1650_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.doElemTrace[_]__", module = "Lean.Util.Trace")] pub c_l_lean_doelemtrace_x5b_x5d "Lean.doElemTrace[_]__" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_23();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_0 "Lean.doElemTrace[_]__._closed_0" = {
        let x_1 = s("doElemTrace[_]__");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_1 "Lean.doElemTrace[_]__._closed_1" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_0();
        let x_2 = c_l_lean_monadtrace_getinheritedtraceoptions_autoparam_closed_0();
        let x_3 = f_l_lean_name_mkstr2(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_10 "Lean.doElemTrace[_]__._closed_10" = {
        let x_1 = s("]");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_11 "Lean.doElemTrace[_]__._closed_11" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_10();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_12 "Lean.doElemTrace[_]__._closed_12" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_11();
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_9();
        let x_3 = c_l_lean_doelemtrace_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_13 "Lean.doElemTrace[_]__._closed_13" = {
        let x_1 = s("orelse");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_14 "Lean.doElemTrace[_]__._closed_14" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_13();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_15 "Lean.doElemTrace[_]__._closed_15" = {
        let x_1 = s("interpolatedStr");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_16 "Lean.doElemTrace[_]__._closed_16" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_15();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_17 "Lean.doElemTrace[_]__._closed_17" = {
        let x_1 = s("term");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_18 "Lean.doElemTrace[_]__._closed_18" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_17();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_19 "Lean.doElemTrace[_]__._closed_19" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_18();
        let x_3 = ctor(7, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_2 "Lean.doElemTrace[_]__._closed_2" = {
        let x_1 = s("andthen");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_20 "Lean.doElemTrace[_]__._closed_20" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_19();
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_16();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_21 "Lean.doElemTrace[_]__._closed_21" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_19();
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_20();
        let x_3 = c_l_lean_doelemtrace_x5b_x5d_00_closed_14();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_22 "Lean.doElemTrace[_]__._closed_22" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_21();
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_12();
        let x_3 = c_l_lean_doelemtrace_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_23 "Lean.doElemTrace[_]__._closed_23" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_22();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_doelemtrace_x5b_x5d_00_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_3 "Lean.doElemTrace[_]__._closed_3" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_4 "Lean.doElemTrace[_]__._closed_4" = {
        let x_1 = s("trace[");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_5 "Lean.doElemTrace[_]__._closed_5" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_6 "Lean.doElemTrace[_]__._closed_6" = {
        let x_1 = s("ident");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_7 "Lean.doElemTrace[_]__._closed_7" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_6();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_8 "Lean.doElemTrace[_]__._closed_8" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_7();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_doelemtrace_x5b_x5d_00_closed_9 "Lean.doElemTrace[_]__._closed_9" = {
        let x_1 = c_l_lean_doelemtrace_x5b_x5d_00_closed_8();
        let x_2 = c_l_lean_doelemtrace_x5b_x5d_00_closed_5();
        let x_3 = c_l_lean_doelemtrace_x5b_x5d_00_closed_3();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
