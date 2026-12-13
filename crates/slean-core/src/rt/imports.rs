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
    core_check_interrupted(m)?;
    let max = m.ctx().to_cold().max_heartbeats().clone();
    core_check_max_heartbeats_core(m, module, MAX_HEARTBEATS.get(), &max)
}

/// `Lean.Core.checkInterrupted` (src/Lean/CoreM.lean): the interrupt exception once the
/// context's cancellation token is set.
pub fn core_check_interrupted(m: &mut CoreM<'_>) -> CoreResult<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::exception::ExceptionApi as _;
    if let Some(tk) = m.ctx().to_cold().cancel_tk_q().get() {
        if lean_calls::init::system::cancel_token::is_set(tk) {
            use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
            let id = lc::exception::INTERRUPT_EXCEPTION_ID.get().clone();
            return Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())));
        }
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
    if max.is_zero() {
        return Ok(());
    }
    let num = lean_calls::init::system::io::get_num_heartbeats();
    let init = m.ctx().to_cold().init_heartbeats().clone();
    if Nat::sub(&num, &init) > *max {
        let mn = Name::str(Name::anonymous(), LString::new(module));
        return lc::core_m::throw_max_heartbeat(m, mn, option_name.clone(), max).map(drop);
    }
    Ok(())
}

/// `Lean.replaceRef ref oldRef`: `ref` when it has a position, else `oldRef`.
pub fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    lean_calls::init::prelude::replace_ref(r, old)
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
    lean_calls::init::prelude::MAX_REC_DEPTH_ERROR_MESSAGE
        .get()
        .clone()
}

/// `Lean.maxRecDepth`'s name and default.
pub fn max_rec_depth_option() -> (Name, usize) {
    nat_option(lean_calls::lean::util::rec_depth::MAX_REC_DEPTH.get())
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
    lc::data::options::options_get_bool(opts, name, default)
}

/// `Lean.Options.find? opts name`.
pub fn options_find(opts: &Options, name: &Name) -> lean_types::Option<DataValue> {
    lc::data::options::find_q(opts, name)
}

/// `Lean.Options.setBool opts name v`.
pub fn options_set_bool(opts: Options, name: Name, v: bool) -> Options {
    lc::data::options::set_bool(opts, name, v)
}

/// `isTracingEnabledFor cls` in `CoreM`: `checkTraceOption` with the context's inherited trace
/// options and the unrestricted options.
pub fn is_trace_class_enabled(ctx: &CoreContext, cls: Name) -> bool {
    let cold = ctx.to_cold();
    lc::util::trace::check_trace_option(cold.inherited_trace_options(), cold.options(), cls)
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
    lc::environment::kernel_is_diagnostics_enabled(env)
}

/// `Lean.Kernel.enableDiag env flag`.
pub fn kernel_enable_diag(env: Environment, flag: bool) -> Environment {
    lc::environment::kernel_enable_diag(env, flag)
}

/// `(default : Core.Cache)`.
pub fn core_cache_default() -> CoreCache {
    lean_calls::lean::core_m::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone()
}

/// `(default : MetavarContext)`.
pub fn metavar_context_default() -> MetavarContext {
    // `Inhabited` has one field, so the instance is represented by its `default`.
    let inst = lean_calls::lean::metavar_context::INST_INHABITED_METAVAR_CONTEXT.get();
    MetavarContext::cast_ref(inst.as_obj()).clone()
}

/// `Lean.LocalContext.empty`.
pub fn local_context_empty() -> LocalContext {
    lean_calls::lean::local_context::EMPTY.get().clone()
}

/// `Lean.stringToMessageData s`.
pub fn string_to_message_data(s: LString) -> MessageData {
    lc::message::string_to_message_data(s)
}

/// `Lean.MessageData.ofExpr e`.
pub fn message_data_of_expr(e: Expr) -> MessageData {
    lc::message::of_expr(e)
}

/// `Lean.MessageData.ofName n`.
pub fn message_data_of_name(n: Name) -> MessageData {
    lc::message::of_name(n)
}

/// `Lean.MessageData.ofLevel l`.
pub fn message_data_of_level(l: Level) -> MessageData {
    lc::message::of_level(l)
}

/// `Lean.MessageData.ofSyntax s`.
pub fn message_data_of_syntax(s: Syntax) -> MessageData {
    lc::message::of_syntax(s)
}

/// `Lean.MessageData.ofList msgs`.
pub fn message_data_of_list(l: List<MessageData>) -> MessageData {
    lc::message::of_list(l)
}

/// `Lean.indentExpr e`.
pub fn indent_expr(e: Expr) -> MessageData {
    lc::message::indent_expr(e)
}

/// `Lean.indentD msg`.
pub fn indent_d(m: MessageData) -> MessageData {
    lc::message::indent_d(m)
}

/// `Lean.MessageData.arrayExpr.toMessageData es i acc`.
pub fn message_data_array_expr_to_message_data(
    es: &LArray<Expr>,
    i: Nat,
    acc: MessageData,
) -> MessageData {
    lc::message::array_expr_to_message_data(es, i, acc)
}

/// `Lean.MessageData.toString msg` (an `IO String` that cannot fail).
pub fn message_data_to_string(m: MessageData) -> LString {
    lc::message::message_data_to_string(m)
}

/// `Lean.Exception.toMessageData e`.
pub fn exception_to_message_data(e: Exception) -> MessageData {
    lc::exception::to_message_data(e)
}

/// `Lean.PersistentArray.push a v`.
pub fn persistent_array_push<T: Value>(a: PersistentArray<T>, v: T) -> PersistentArray<T> {
    lc::data::persistent_array::push(a, v)
}

/// `Lean.PersistentArray.append a b`.
pub fn persistent_array_append<T: Value>(
    a: PersistentArray<T>,
    b: &PersistentArray<T>,
) -> PersistentArray<T> {
    lc::data::persistent_array::append(a, b)
}

/// `Lean.PersistentArray.toArray a`.
pub fn persistent_array_to_array<T: Value>(a: &PersistentArray<T>) -> LArray<T> {
    lc::data::persistent_array::to_array(a)
}

/// `Lean.PersistentArray.empty`.
pub fn persistent_array_empty<T: Value>() -> PersistentArray<T> {
    lc::data::persistent_array::empty()
}

/// `Lean.MessageData.ofFormat f`.
pub fn message_data_of_format(f: Format) -> MessageData {
    lc::message::of_format(f)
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
