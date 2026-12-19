//! Startup code of the Extra linters' modules and of GlobalAttributeIn (spec 002 FR24): their
//! `builtin_initialize` blocks as their `initFn`s. Lean sources:
//! src/Lean/Linter/Extra/DupNamespace.lean, src/Lean/Linter/Extra/UnnecessarySeqFocus.lean,
//! src/Lean/Linter/Extra/UnusedDecidableInType.lean, src/Lean/Linter/GlobalAttributeIn.lean.

use lean_obj::Obj;
use lean_obj::monad::LeanRef;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;

fn add_linter(l: lean_types::lean::elab::command::Linter) -> Result<(), IoError> {
    crate::elab::command::add_linter(l).map(drop)
}

/// DupNamespace.lean's `builtin_initialize addLinter DupNamespaceLinter.dupNamespace`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.DupNamespace.0.Lean.Linter.Extra.initFn._@.Lean.Linter.Extra.DupNamespace.528843787._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_dup_namespace() -> Result<(), IoError> {
    add_linter(crate::elab::linter::constants::dup_namespace_linter())
}

/// UnnecessarySeqFocus.lean's `builtin_initialize multigoalKindsRef : IO.Ref Lean.NameSet ←
/// IO.mkRef {}`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.UnnecessarySeqFocus.0.Lean.Linter.Extra.UnnecessarySeqFocus.initFn._@.Lean.Linter.Extra.UnnecessarySeqFocus.3107221289._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_multigoal_kinds_ref() -> Result<Obj, IoError> {
    let empty = crate::lean_globals::lean::data::name_map::basic::NAME_SET_EMPTY
        .get()
        .clone()
        .into_obj();
    Ok(LeanRef::<Obj>::alloc(empty).as_obj().clone())
}

/// UnnecessarySeqFocus.lean's `builtin_initialize addBuiltinMultigoalKinds #[…]`: the core
/// multigoal tactics, in the source's order.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.UnnecessarySeqFocus.0.Lean.Linter.Extra.UnnecessarySeqFocus.initFn._@.Lean.Linter.Extra.UnnecessarySeqFocus.1921352623._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_multigoal_kinds() -> Result<(), IoError> {
    const KINDS: &[&[&str]] = &[
        &["Lean", "Parser", "Tactic", "tacticNext_=>_"],
        &["Lean", "Parser", "Tactic", "allGoals"],
        &["Lean", "Parser", "Tactic", "anyGoals"],
        &["Lean", "Parser", "Tactic", "case"],
        &["Lean", "Parser", "Tactic", "case'"],
        &["Lean", "Parser", "Tactic", "Conv", "convNext__=>_"],
        &["Lean", "Parser", "Tactic", "Conv", "allGoals"],
        &["Lean", "Parser", "Tactic", "Conv", "anyGoals"],
        &["Lean", "Parser", "Tactic", "Conv", "case"],
        &["Lean", "Parser", "Tactic", "Conv", "case'"],
        &["Lean", "Parser", "Tactic", "rotateLeft"],
        &["Lean", "Parser", "Tactic", "rotateRight"],
        &["Lean", "Parser", "Tactic", "show"],
        &["Lean", "Parser", "Tactic", "tacticStop_"],
    ];
    // multi-threaded, as the originals' closed terms are (spec 002 FR25)
    let ks: Vec<Name> = KINDS
        .iter()
        .map(|k| lean_obj::Shared::new(crate::core::rt::names::name(k)).into_inner())
        .collect();
    crate::elab::linter::unnecessary_seq_focus::add_builtin_multigoal_kinds(&ks);
    Ok(())
}

/// UnnecessarySeqFocus.lean's `builtin_initialize addLinter
/// UnnecessarySeqFocus.unnecessarySeqFocusLinter`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.UnnecessarySeqFocus.0.Lean.Linter.Extra.initFn._@.Lean.Linter.Extra.UnnecessarySeqFocus.3917858151._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_unnecessary_seq_focus() -> Result<(), IoError> {
    add_linter(crate::elab::linter::constants::unnecessary_seq_focus_linter())
}

/// UnusedDecidableInType.lean's `builtin_initialize addLinter unusedDecidableInTypeLinter`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.UnusedDecidableInType.0.Lean.Linter.Extra.UnusedDecidableInType.initFn._@.Lean.Linter.Extra.UnusedDecidableInType.1360886744._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_unused_decidable_in_type() -> Result<(), IoError> {
    add_linter(crate::elab::linter::constants::unused_decidable_in_type_linter())
}

/// GlobalAttributeIn.lean's `builtin_initialize addLinter globalAttributeIn`.
#[lean_obj::lean_export(
    "_private.Lean.Linter.GlobalAttributeIn.0.Lean.Linter.initFn._@.Lean.Linter.GlobalAttributeIn.801426259._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_global_attribute_in() -> Result<(), IoError> {
    add_linter(crate::elab::linter::constants::global_attribute_in_linter())
}
