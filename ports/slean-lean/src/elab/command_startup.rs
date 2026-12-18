//! Startup code of `Lean.Elab.Command` (`src/Lean/Elab/Command.lean`): its `builtin_initialize`
//! blocks' `initFn`s (the linter references, `commandElabAttribute` and the trace classes).
//! `showPartialSyntaxErrors` (its `register_builtin_option`) is in `options_startup.rs`.
//! Module handed to meta-match by frontend (Dec 11); the coordinator's startup work.

use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::system::io_error::Error as IoError;

/// `IO.mkRef #[]`: a fresh reference holding an empty array.
fn mk_empty_array_ref() -> Result<Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<Obj>::alloc(LArray::<Obj>::new().into_obj())
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize lintersRef : IO.Ref (Array Linter) ← IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.574477298._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_linters_ref() -> Result<Obj, IoError> {
    mk_empty_array_ref()
}

/// `builtin_initialize moduleLintersRef : IO.Ref (Array ModuleLinter) ← IO.mkRef #[]`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.2701237918._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_module_linters_ref() -> Result<Obj, IoError> {
    mk_empty_array_ref()
}

/// `builtin_initialize statefulLintersRef : IO.Ref (Array StatefulLinterEntry) ← IO.mkRef #[]`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.2404603129._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_stateful_linters_ref() -> Result<Obj, IoError> {
    mk_empty_array_ref()
}

/// The trace classes `classes` registered in order, not inherited, with `ref := decl_name%` the
/// `initFn`'s own name (hygiene context `ctx`, `namespace Lean.Elab.Command`).
fn register_trace_classes(ctx: u64, classes: &[&[&str]]) -> Result<Obj, IoError> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Command"],
        &["Lean", "Elab", "Command", "initFn"],
        ctx,
        2,
    );
    for c in classes {
        crate::data::util::trace::register_trace_class(
            Shared::new(crate::core::rt::names::name(c)).into_inner(),
            false,
            r.clone(),
        )?;
    }
    Ok(Obj::boxed(0))
}

/// `builtin_initialize registerTraceClass `Elab.lint`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.1365833295._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_elab_lint() -> Result<Obj, IoError> {
    register_trace_classes(1365833295, &[&["Elab", "lint"]])
}

/// `builtin_initialize registerTraceClass `Elab.command`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.254742214._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_elab_command() -> Result<Obj, IoError> {
    register_trace_classes(254742214, &[&["Elab", "command"]])
}

/// `builtin_initialize registerTraceClass `Elab.input`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.1249141586._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_elab_input() -> Result<Obj, IoError> {
    register_trace_classes(1249141586, &[&["Elab", "input"]])
}

/// `builtin_initialize registerTraceClass `Elab.info; registerTraceClass `Elab.snapshotTree`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.1499345300._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_elab_info() -> Result<Obj, IoError> {
    register_trace_classes(1499345300, &[&["Elab", "info"], &["Elab", "snapshotTree"]])
}

/// Registers a command elaborator for the given syntax node kind.
///
/// A command elaborator should have type `Lean.Elab.Command.CommandElab` (which is
/// `Lean.Syntax → Lean.Elab.Term.CommandElabM Unit`), i.e. should take syntax of the given syntax
/// node kind as a parameter and perform an action.
///
/// The `elab_rules` and `elab` commands should usually be preferred over using this attribute
/// directly.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Command.commandElabAttribute",
    lean_src = "Lean/Elab/Command.lean:643",
    doc,
    doc_end = "\n",
    range = "643:0-655:127",
    selection = "654:26-654:46"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.3618451543._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_command_elab_attribute() -> Result<Obj, IoError> {
    use crate::core::rt::names::name;
    crate::elab::util::mk_elab_attribute(
        Shared::new(name(&["builtin_command_elab"])).into_inner(),
        Shared::new(name(&["command_elab"])).into_inner(),
        Shared::new(name(&["Lean", "Parser", "Command"])).into_inner(),
        Shared::new(name(&["Lean", "Elab", "Command", "CommandElab"])).into_inner(),
        Shared::new(LString::new("command")).into_inner(),
        Shared::new(name(&["Lean", "Elab", "Command", "commandElabAttribute"])).into_inner(),
    )
    .map(|a| a.into_obj())
}
