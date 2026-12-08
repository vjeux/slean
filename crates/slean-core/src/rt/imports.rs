//! The calls the monad runtime makes into compiled Lean, typed over lean-types and lean-obj's
//! handles. They forward to IR's generated `import!` glue (SAFETY.md tier 2) as it lands; until
//! then a call that has no glue yet stops with `todo!`, which only code paths using it reach.
//! Each is named after the Lean declaration it calls.

use super::views::*;
use lean_types::monad::CoreM;

pub type CoreResult<T> = Result<T, Exception>;

/// `Lean.Core.checkSystem module` (Lean/CoreM.lean).
pub fn core_check_system(_m: &mut CoreM<'_>, _module: &str) -> CoreResult<()> {
    todo!("import!: Lean.Core.checkSystem")
}

/// `Lean.Core.checkInterrupted`.
pub fn core_check_interrupted(_m: &mut CoreM<'_>) -> CoreResult<()> {
    todo!("import!: Lean.Core.checkInterrupted")
}

/// `Lean.Core.checkMaxHeartbeatsCore module optionName max`.
pub fn core_check_max_heartbeats_core(
    _m: &mut CoreM<'_>,
    _module: &str,
    _option: &Name,
    _max: &Nat,
) -> CoreResult<()> {
    todo!("import!: Lean.Core.checkMaxHeartbeatsCore")
}

/// `Lean.replaceRef ref oldRef`.
pub fn replace_ref(_r: &Syntax, _old: &Syntax) -> Syntax {
    todo!("import!: Lean.replaceRef")
}

/// `IO.getNumHeartbeats`.
pub fn get_num_heartbeats() -> Nat {
    todo!("import!: lean_io_get_num_heartbeats")
}

/// `IO.setNumHeartbeats n`.
pub fn set_num_heartbeats(_n: Nat) {
    todo!("import!: lean_io_set_heartbeats")
}

/// `IO.monoNanosNow`.
pub fn mono_nanos_now() -> u64 {
    todo!("import!: lean_io_mono_nanos_now")
}

/// `Lean.maxRecDepthErrorMessage`.
pub fn max_rec_depth_error_message() -> LString {
    todo!("global!: Lean.maxRecDepthErrorMessage")
}

/// `Lean.maxRecDepth` (the option: its name and default).
pub fn max_rec_depth_option() -> (Name, usize) {
    todo!("global!: Lean.maxRecDepth")
}

/// `Lean.Options.getBool opts name default`.
pub fn options_get_bool(_opts: &Options, _name: &Name, _default: bool) -> bool {
    todo!("import!: Lean.Options.getBool")
}

/// `Lean.Options.find? opts name`.
pub fn options_find(_opts: &Options, _name: &Name) -> lean_types::Option<DataValue> {
    todo!("import!: Lean.Options.find?")
}

/// `Lean.Options.setBool opts name v`.
pub fn options_set_bool(_opts: Options, _name: Name, _v: bool) -> Options {
    todo!("import!: Lean.Options.setBool")
}

/// `Lean.isTraceClassEnabled` (`lean_is_trace_class_enabled`).
pub fn is_trace_class_enabled(_opts: Options, _cls: Name) -> bool {
    todo!("import!: lean_is_trace_class_enabled")
}

/// `Lean.OptionFlags.ofOptions opts`.
pub fn option_flags_of_options(_opts: Options) -> u16 {
    todo!("import!: Lean.OptionFlags.ofOptions")
}

/// `Lean.Kernel.isDiagnosticsEnabled env`.
pub fn kernel_is_diagnostics_enabled(_env: Environment) -> bool {
    todo!("import!: Lean.Kernel.isDiagnosticsEnabled")
}

/// `Lean.Kernel.enableDiag env flag`.
pub fn kernel_enable_diag(_env: Environment, _flag: bool) -> Environment {
    todo!("import!: Lean.Kernel.enableDiag")
}

/// `(default : Lean.Core.Cache)`.
pub fn core_cache_default() -> CoreCache {
    todo!("global!: Lean.Core.instInhabitedCache")
}

/// `(default : MetavarContext)` (`instInhabitedMetavarContext`).
pub fn metavar_context_default() -> MetavarContext {
    todo!("global!: Lean.instInhabitedMetavarContext")
}

/// `LocalContext.empty`.
pub fn local_context_empty() -> LocalContext {
    todo!("global!: Lean.LocalContext.empty")
}

/// `Lean.stringToMessageData s`.
pub fn string_to_message_data(_s: LString) -> MessageData {
    todo!("import!: Lean.stringToMessageData")
}

/// `Lean.MessageData.ofExpr e`.
pub fn message_data_of_expr(_e: Expr) -> MessageData {
    todo!("import!: Lean.MessageData.ofExpr")
}

/// `Lean.MessageData.ofName n`.
pub fn message_data_of_name(_n: Name) -> MessageData {
    todo!("import!: Lean.MessageData.ofName")
}

/// `Lean.MessageData.ofLevel l`.
pub fn message_data_of_level(_l: Level) -> MessageData {
    todo!("import!: Lean.MessageData.ofLevel")
}

/// `Lean.MessageData.ofSyntax s`.
pub fn message_data_of_syntax(_s: Syntax) -> MessageData {
    todo!("import!: Lean.MessageData.ofSyntax")
}

/// `Lean.MessageData.ofList msgs`.
pub fn message_data_of_list(_l: lean_types::List<MessageData>) -> MessageData {
    todo!("import!: Lean.MessageData.ofList")
}

/// `Lean.indentExpr e`.
pub fn indent_expr(_e: Expr) -> MessageData {
    todo!("import!: Lean.indentExpr")
}

/// `Lean.indentD msg`.
pub fn indent_d(_m: MessageData) -> MessageData {
    todo!("import!: Lean.indentD")
}

/// `Lean.MessageData.arrayExpr.toMessageData es i acc`.
pub fn message_data_array_expr_to_message_data(
    _es: &LArray<Expr>,
    _i: Nat,
    _acc: MessageData,
) -> MessageData {
    todo!("import!: Lean.MessageData.arrayExpr.toMessageData")
}

/// `Lean.MessageData.toString msg` (`BaseIO String`).
pub fn message_data_to_string(_m: MessageData) -> LString {
    todo!("import!: Lean.MessageData.toString")
}

/// `Lean.Exception.toMessageData e`.
pub fn exception_to_message_data(_e: Exception) -> MessageData {
    todo!("import!: Lean.Exception.toMessageData")
}

/// `Lean.PersistentArray.push a v`.
pub fn persistent_array_push<T: Value>(_a: PersistentArray<T>, _v: T) -> PersistentArray<T> {
    todo!("import!: Lean.PersistentArray.push")
}

/// `Lean.PersistentArray.append a b`.
pub fn persistent_array_append<T: Value>(
    _a: PersistentArray<T>,
    _b: &PersistentArray<T>,
) -> PersistentArray<T> {
    todo!("import!: Lean.PersistentArray.append")
}

/// `Lean.PersistentArray.toArray a`.
pub fn persistent_array_to_array<T: Value>(_a: &PersistentArray<T>) -> LArray<T> {
    todo!("import!: Lean.PersistentArray.toArray")
}

/// `{}` : `Lean.PersistentArray α`.
pub fn persistent_array_empty<T: Value>() -> PersistentArray<T> {
    todo!("global!: Lean.PersistentArray.empty")
}

/// `Lean.MessageData.ofFormat f`.
pub fn message_data_of_format(_f: Format) -> MessageData {
    todo!("import!: Lean.MessageData.ofFormat")
}

/// `Name.beq a b` (`lean_name_eq`).
pub fn name_eq(_a: &Name, _b: &Name) -> bool {
    todo!("import!: Lean.Name.beq")
}
