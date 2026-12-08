//! The calls the monad runtime makes into compiled Lean, over lean-types and lean-obj's handles:
//! thin forwarders to IR's generated `import!` glue (`lean-calls`, SAFETY.md tier 2), with the
//! conversions ported code wants (`()` for `PUnit`, `usize` for small `Nat`s). A call whose glue
//! has not landed yet stops with `todo!` naming the Lean declaration.

use super::core_m::{CoreM, CoreResult};
use super::views::*;
use lean_calls::lean as lc;

/// `Lean.Core.checkSystem moduleName`.
pub fn core_check_system(m: &mut CoreM<'_>, module: &str) -> CoreResult<()> {
    lc::core_m::check_system(m, LString::new(module)).map(drop)
}

/// `Lean.Core.checkInterrupted`.
pub fn core_check_interrupted(m: &mut CoreM<'_>) -> CoreResult<()> {
    lc::core_m::check_interrupted(m).map(drop)
}

/// `Lean.Core.checkMaxHeartbeatsCore moduleName optionName max`.
pub fn core_check_max_heartbeats_core(
    m: &mut CoreM<'_>,
    module: &str,
    option_name: &Name,
    max: &Nat,
) -> CoreResult<()> {
    lc::core_m::check_max_heartbeats_core(m, LString::new(module), option_name.clone(), max)
        .map(drop)
}

/// `Lean.replaceRef ref oldRef` (Init/Prelude.lean): `ref` when it has a position
/// (`ref.getPos?`), else `oldRef`.
pub fn replace_ref(r: &Syntax, old: &Syntax) -> Syntax {
    match head_info(r) {
        Some(info) if !matches!(info.view(), SourceInfoView::None) => r.clone(),
        _ => old.clone(),
    }
}

/// `Syntax.getHeadInfo? stx` (Init/Prelude.lean): the left-most leaf's source info.
fn head_info(stx: &Syntax) -> Option<&SourceInfo> {
    match stx.view() {
        SyntaxView::Atom { info, .. } | SyntaxView::Ident { info, .. } => Some(info),
        SyntaxView::Node { info, args, .. } => {
            if matches!(info.view(), SourceInfoView::None) {
                args.iter().find_map(head_info)
            } else {
                Some(info)
            }
        }
        _ => None,
    }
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
    todo!("global!: Lean.maxRecDepthErrorMessage")
}

/// `Lean.maxRecDepth`'s name and default.
pub fn max_rec_depth_option() -> (Name, usize) {
    todo!("global!: Lean.maxRecDepth")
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

/// `Lean.OptionFlags.ofOptions opts`.
pub fn option_flags_of_options(opts: &Options) -> u16 {
    lc::core_m::of_options(opts)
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
    todo!("global!: Lean.Core.instInhabitedCache")
}

/// `(default : MetavarContext)`.
pub fn metavar_context_default() -> MetavarContext {
    todo!("global!: Lean.instInhabitedMetavarContext")
}

/// `Lean.LocalContext.empty`.
pub fn local_context_empty() -> LocalContext {
    todo!("global!: Lean.LocalContext.empty")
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
    todo!("global!: Lean.PersistentArray.empty")
}

/// `Lean.MessageData.ofFormat f`.
pub fn message_data_of_format(f: Format) -> MessageData {
    lc::message::of_format(f)
}
