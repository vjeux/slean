//! The calls the monad runtime makes into compiled Lean, over lean-types and lean-obj's handles:
//! thin forwarders to IR's generated `import!` glue (`lean-calls`, SAFETY.md tier 2), with the
//! conversions ported code wants (`()` for `PUnit`, `usize` for small `Nat`s). A call whose glue
//! has not landed yet stops with `todo!` naming the Lean declaration.

use super::core_m::{CoreM, CoreResult};
use super::views::*;
use lean_calls::lean as lc;

/// `Lean.Core.checkSystem moduleName` (src/Lean/CoreM.lean): `checkInterrupted`, then
/// `checkMaxHeartbeats moduleName` against the context's `maxHeartbeats`, in Rust (the module name
/// becomes a `Name` only for the heartbeat error).
pub fn core_check_system(m: &mut CoreM<'_>, module: &str) -> CoreResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    static MAX_HEARTBEATS: lean_obj::LeanLazy<Name> =
        lean_obj::LeanLazy::new(|| Name::str(Name::anonymous(), LString::new("maxHeartbeats")));
    // The context's cold part read once for the token, the limit and the initial count.
    let over = {
        let cold = m.ctx().to_cold();
        if cancel_token_set(cold) {
            return Err(interrupt_exception());
        }
        let max = cold.max_heartbeats();
        heartbeats_over(cold.init_heartbeats(), max).then(|| max.clone())
    };
    match over {
        Some(max) => throw_max_heartbeat_at(m, module, MAX_HEARTBEATS.get(), &max),
        None => Ok(()),
    }
}

/// Whether the context's cancellation token is set (`IO.CancelToken.isSet`).
fn cancel_token_set(cold: &lean_types::lean::core_m::Cold) -> bool {
    use lean_types::lean::core_m::ColdApi as _;
    cold.cancel_tk_q()
        .get()
        .is_some_and(lean_calls::init::system::cancel_token::is_set)
}

/// `Exception.internal interruptExceptionId`.
fn interrupt_exception() -> Exception {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
    use lean_types::lean::exception::ExceptionApi as _;
    let id = crate::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
        .get()
        .clone();
    Exception::internal(id, KVMap::mk(lean_types::List::nil()))
}

/// `checkMaxHeartbeatsCore`'s test: `max != 0` and more than `max` heartbeats since `init`
/// (`IO.getNumHeartbeats - init`, `Nat` subtraction truncating at 0). The counter is the u64 that
/// `IO.getNumHeartbeats` converts, read directly; with `init` and `max` scalars the test runs in
/// u64, otherwise on `Nat`s.
fn heartbeats_over(init: &Nat, max: &Nat) -> bool {
    if max.is_zero() {
        return false;
    }
    match (init.to_u64(), max.to_u64()) {
        (Some(init), Some(max)) => slean_leanobj::abi::heartbeats().saturating_sub(init) > max,
        _ => Nat::sub(&Nat::from_u64(slean_leanobj::abi::heartbeats()), init) > *max,
    }
}

/// `throwMaxHeartbeat (.mkSimple moduleName) optionName max`.
fn throw_max_heartbeat_at(
    m: &mut CoreM<'_>,
    module: &str,
    option_name: &Name,
    max: &Nat,
) -> CoreResult<()> {
    let mn = Name::str(Name::anonymous(), LString::new(module));
    crate::env::core_m_ops::throw_max_heartbeat(m, mn, option_name.clone(), max).map(drop)
}

/// `Lean.Core.checkInterrupted` (src/Lean/CoreM.lean): the interrupt exception once the
/// context's cancellation token is set.
pub fn core_check_interrupted(m: &mut CoreM<'_>) -> CoreResult<()> {
    use lean_types::lean::core_m::ContextApi as _;
    if cancel_token_set(m.ctx().to_cold()) {
        return Err(interrupt_exception());
    }
    Ok(())
}

/// `Lean.Core.checkMaxHeartbeatsCore moduleName optionName max` (src/Lean/CoreM.lean): unless
/// `max` is `0`, the heartbeat error once more than `max` heartbeats ran since the context's
/// initial count.
pub fn core_check_max_heartbeats_core(
    m: &mut CoreM<'_>,
    module: &str,
    option_name: &Name,
    max: &Nat,
) -> CoreResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    if heartbeats_over(m.ctx().to_cold().init_heartbeats(), max) {
        return throw_max_heartbeat_at(m, module, option_name, max);
    }
    Ok(())
}

/// `Lean.replaceRef ref oldRef`: `ref` when it has a position, else `oldRef`.
pub fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    slean_init::core_data::init::prelude::replace_ref(r, old)
}

/// `IO.getNumHeartbeats`.
pub fn get_num_heartbeats() -> Nat {
    lean_calls::init::system::io::get_num_heartbeats()
}

/// `IO.setHeartbeats n`.
pub fn set_num_heartbeats(n: Nat) {
    lean_calls::init::system::io::set_num_heartbeats(n);
}

/// `IO.monoNanosNow`.
pub fn mono_nanos_now() -> u64 {
    let n = lean_calls::init::system::io::mono_nanos_now();
    n.to_small().map_or(u64::MAX, |v| v as u64)
}

/// `Lean.maxRecDepthErrorMessage`.
pub fn max_rec_depth_error_message() -> LString {
    slean_init::lean_globals::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
        .get()
        .clone()
}

/// `Lean.maxRecDepth`'s name and default.
pub fn max_rec_depth_option() -> (Name, usize) {
    nat_option(crate::lean_globals::lean::util::rec_depth::MAX_REC_DEPTH.get())
}

/// A `Lean.Option Nat`'s name and default.
pub fn nat_option(o: &lean_types::lean::data::options::Option<Nat>) -> (Name, usize) {
    (
        o.name().clone(),
        o.def_value().to_small().unwrap_or(usize::MAX),
    )
}

/// A `Lean.Option Bool`'s name and default (`defValue` is boxed: `Lean.Option` is polymorphic).
pub fn bool_option(o: &lean_types::lean::data::options::Option<Boxed<bool>>) -> (Name, bool) {
    (o.name().clone(), o.def_value().get())
}

/// `Lean.Options.getBool opts name default`.
pub fn options_get_bool(opts: &Options, name: &Name, default: bool) -> bool {
    crate::data::data::options::get_bool(opts, name, default)
}

/// `Lean.Options.find? opts name`.
pub fn options_find(opts: &Options, name: &Name) -> lean_types::Option<DataValue> {
    crate::data::data::options::find_q(opts, name)
}

/// `Lean.Options.setBool opts name v`.
pub fn options_set_bool(opts: Options, name: Name, v: bool) -> Options {
    crate::data::data::options::set_bool(opts, name, v)
}

/// `isTracingEnabledFor cls` in `CoreM`: `checkTraceOption` with the context's inherited trace
/// options and the unrestricted options.
pub fn is_trace_class_enabled(ctx: &CoreContext, cls: Name) -> bool {
    let cold = ctx.to_cold();
    crate::data::util::trace::check_trace_option(
        cold.inherited_trace_options(),
        cold.options(),
        cls,
    )
}

/// `Lean.OptionFlags.ofOptions opts` (>= v4.36); in <= v4.35 computes the exact same 10-bit flag
/// mask directly from `opts` so `whnf` / `isDefEq` / `CoreM` see identical semantics (spec 036 FR4).
pub fn option_flags_of_options(opts: &Options) -> u16 {
    slean_version::if_else_ge_4_36!({
        lc::core_m::of_options(opts)
    } else {
        {
            let flag = |parts: &[&str], def: bool, mask: u16| -> u16 {
                if super::options::get_bool(opts, &super::names::name(parts), def) {
                    mask
                } else {
                    0
                }
            };
            flag(&["backward", "isDefEq", "respectTransparency"], true, 0x001)
                | flag(
                    &["backward", "isDefEq", "respectTransparency", "types"],
                    true,
                    0x002,
                )
                | flag(
                    &[
                        "backward",
                        "isDefEq",
                        "respectTransparency",
                        "instanceSearchTypes",
                    ],
                    true,
                    0x004,
                )
                | flag(&["backward", "isDefEq", "implicitBump"], true, 0x008)
                | flag(&["backward", "whnf", "reducibleClassField"], true, 0x010)
                | flag(&["backward", "isDefEq", "lazyProjDelta"], true, 0x020)
                | flag(&["backward", "isDefEq", "lazyWhnfCore"], true, 0x040)
                | flag(&["smartUnfolding"], true, 0x080)
                | flag(
                    &["backward", "isDefEq", "throwOnStuckAfterApp"],
                    false,
                    0x100,
                )
                | flag(&["diagnostics"], false, 0x200)
        }
    })
}

/// `Lean.Kernel.isDiagnosticsEnabled env`.
pub fn kernel_is_diagnostics_enabled(env: &Environment) -> bool {
    crate::env::environment::kernel_is_diagnostics_enabled(env)
}

/// `Lean.Kernel.enableDiag env flag`.
pub fn kernel_enable_diag(env: Environment, flag: bool) -> Environment {
    crate::env::environment::kernel_enable_diag(env, flag)
}

/// `(default : Core.Cache)`.
pub fn core_cache_default() -> CoreCache {
    crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone()
}

/// `(default : MetavarContext)`.
pub fn metavar_context_default() -> MetavarContext {
    // `Inhabited` has one field, so the instance is represented by its `default`.
    let inst = crate::lean_globals::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT.get();
    MetavarContext::cast_ref(inst.as_obj()).clone()
}

/// `Lean.LocalContext.empty`.
pub fn local_context_empty() -> LocalContext {
    crate::lean_globals::lean::local_context::EMPTY
        .get()
        .clone()
}

/// `Lean.stringToMessageData s`.
pub fn string_to_message_data(s: LString) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(s)
}

/// `Lean.MessageData.ofExpr e`.
pub fn message_data_of_expr(e: Expr) -> MessageData {
    crate::data::vocab::message_format::of_expr_port(e)
}

/// `Lean.MessageData.ofName n`.
pub fn message_data_of_name(n: Name) -> MessageData {
    crate::data::vocab::message::message_of_name(n)
}

/// `Lean.MessageData.ofLevel l`.
pub fn message_data_of_level(l: Level) -> MessageData {
    crate::data::vocab::message_format::of_level(l)
}

/// `Lean.MessageData.ofSyntax s`.
pub fn message_data_of_syntax(s: Syntax) -> MessageData {
    crate::data::vocab::message_format::of_syntax(s)
}

/// `Lean.MessageData.ofList msgs`.
pub fn message_data_of_list(l: List<MessageData>) -> MessageData {
    crate::data::vocab::message::message_of_list(l)
}

/// `Lean.indentExpr e`.
pub fn indent_expr(e: Expr) -> MessageData {
    crate::data::vocab::message_format::indent_expr_port(e)
}

/// `Lean.indentD msg`.
pub fn indent_d(m: MessageData) -> MessageData {
    crate::data::vocab::message::indent_d(m)
}

/// `Lean.MessageData.arrayExpr.toMessageData es i acc`.
pub fn message_data_array_expr_to_message_data(
    es: &LArray<Expr>,
    i: Nat,
    acc: MessageData,
) -> MessageData {
    crate::data::vocab::message::message_array_expr(es, i, acc)
}

/// `Lean.MessageData.toString msg` (an `IO String` that cannot fail).
pub fn message_data_to_string(m: MessageData) -> LString {
    crate::data::vocab::message_format::message_to_string(m)
}

/// `Lean.Exception.toMessageData e`.
pub fn exception_to_message_data(e: Exception) -> MessageData {
    crate::env::exception::to_message_data(e)
}

/// `Lean.PersistentArray.push a v`.
pub fn persistent_array_push<T: Value>(a: PersistentArray<T>, v: T) -> PersistentArray<T> {
    crate::data::data::persistent_array::push(a, v)
}

/// `Lean.PersistentArray.append a b`.
pub fn persistent_array_append<T: Value>(
    a: PersistentArray<T>,
    b: &PersistentArray<T>,
) -> PersistentArray<T> {
    crate::data::data::persistent_array::append(a, b)
}

/// `Lean.PersistentArray.toArray a`.
pub fn persistent_array_to_array<T: Value>(a: &PersistentArray<T>) -> LArray<T> {
    ::lean_obj::retype(crate::data::data::persistent_array::to_array(a))
}

/// `Lean.PersistentArray.empty`.
pub fn persistent_array_empty<T: Value>() -> PersistentArray<T> {
    ::lean_obj::retype(crate::data::data::persistent_array::empty())
}

/// `Lean.MessageData.ofFormat f`.
pub fn message_data_of_format(f: Format) -> MessageData {
    crate::data::vocab::message::message_of_format(f)
}

/// `Lean.Environment.setRecordingDeps env recording` (no-op in <= v4.35; spec 036 FR4).
pub fn environment_set_recording_deps(env: Environment, recording: bool) -> Environment {
    let _ = recording;
    slean_version::if_else_ge_4_36!({
        lc::environment::set_recording_deps(env, recording)
    } else {
        env
    })
}
