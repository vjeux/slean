//! Startup code of Lean v4.36.0's `src/Lean/PrettyPrinter/Formatter.lean` and
//! `src/Lean/PrettyPrinter/Parenthesizer.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! their trace-class `builtin_initialize` blocks and the alias tables
//! (`formatterAliasesRef`, `parenthesizerAliasesRef`), for the all-Rust start-up (spec 002 FR24).
//! The attributes (formatterAttribute, combinatorFormatterAttribute, parenthesizerAttribute,
//! categoryParenthesizerAttribute, combinatorParenthesizerAttribute) are separate.

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `IO.mkRef {}` for a `NameMap`: a fresh reference holding the empty tree map
/// (`Std.DTreeMap.Internal.Impl.leaf`, the scalar constructor 1).
fn mk_empty_name_map_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(1))
        .as_obj()
        .clone())
}

/// Formatter.lean:667, `builtin_initialize registerTraceClass `PrettyPrinter.format` (and
/// `.backtrack`, `.input`, inherited): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Formatter.1511140997._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_formatter_1511140997() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("PrettyPrinter.format"), false),
            (name!("PrettyPrinter.format.backtrack"), true),
            (name!("PrettyPrinter.format.input"), true),
        ],
        hygienic_private_name(
            &["Lean", "PrettyPrinter", "Formatter"],
            &["Lean", "PrettyPrinter", "initFn"],
            1511140997,
            2,
        ),
    )
}

/// Parenthesizer.lean:615, `builtin_initialize registerTraceClass `PrettyPrinter.parenthesize`
/// (and `.backtrack`, `.input`, inherited): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.initFn._@.Lean.PrettyPrinter.Parenthesizer.2865724961._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_parenthesizer_2865724961() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("PrettyPrinter.parenthesize"), false),
            (name!("PrettyPrinter.parenthesize.backtrack"), true),
            (name!("PrettyPrinter.parenthesize.input"), true),
        ],
        hygienic_private_name(
            &["Lean", "PrettyPrinter", "Parenthesizer"],
            &["Lean", "PrettyPrinter", "initFn"],
            2865724961,
            2,
        ),
    )
}

/// Formatter.lean:585, `builtin_initialize formatterAliasesRef : IO.Ref (NameMap
/// FormatterAliasValue) ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Formatter.0.Lean.PrettyPrinter.Formatter.initFn._@.Lean.PrettyPrinter.Formatter.4236035296._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_formatter_aliases_ref() -> Result<Obj, IoError> {
    mk_empty_name_map_ref()
}

/// Parenthesizer.lean:581, `builtin_initialize parenthesizerAliasesRef : IO.Ref (NameMap
/// ParenthesizerAliasValue) ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Parenthesizer.0.Lean.PrettyPrinter.Parenthesizer.initFn._@.Lean.PrettyPrinter.Parenthesizer.2754683709._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_parenthesizer_aliases_ref() -> Result<Obj, IoError> {
    mk_empty_name_map_ref()
}
