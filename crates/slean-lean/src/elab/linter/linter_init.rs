//! The linter modules' `builtin_initialize addLinter …` blocks (src/Lean/Linter/*.lean): their
//! `initFn`s, each adding its module's linter to the builtin linters, and `MissingDocs`'s
//! `builtinHandlersRef`'s.

#![forbid(unsafe_code)]

use lean_types::init::system::io_error::Error as IoError;

fn add(linter: lean_types::lean::elab::command::Linter) -> Result<(), IoError> {
    crate::elab::command::add_linter(linter).map(drop)
}

/// `builtin_initialize addLinter checkUnivsLinter` (src/Lean/Linter/CheckUnivs.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.CheckUnivs.0.Lean.Linter.CheckUnivs.initFn._@.Lean.Linter.CheckUnivs.3475882223._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_check_univs_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::check_univs_linter())
}

/// `builtin_initialize addLinter coeLinter` (src/Lean/Linter/Coe.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.Coe.0.Lean.Linter.Coe.initFn._@.Lean.Linter.Coe.650813316._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_coe_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::coe_linter())
}

/// `builtin_initialize addLinter constructorNameAsVariable`
/// (src/Lean/Linter/ConstructorAsVariable.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.ConstructorAsVariable.0.Lean.Linter.initFn._@.Lean.Linter.ConstructorAsVariable.3137021433._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_constructor_name_as_variable() -> Result<(), IoError> {
    add(crate::elab::linter::constants::constructor_name_as_variable())
}

/// `builtin_initialize addLinter defPropLinter` (src/Lean/Linter/DefProp.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.DefProp.0.Lean.Linter.DefProp.initFn._@.Lean.Linter.DefProp.3668228144._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_def_prop_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::def_prop_linter())
}

/// `builtin_initialize addLinter internalModuleLinter` (src/Lean/Linter/InternalModule.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.InternalModule.0.Lean.Linter.InternalModule.initFn._@.Lean.Linter.InternalModule.2150894783._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_internal_module_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::internal_module_linter())
}

/// `builtin_initialize addLinter missingDocs` (src/Lean/Linter/MissingDocs.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._@.Lean.Linter.MissingDocs.2727349317._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_missing_docs() -> Result<(), IoError> {
    add(crate::elab::linter::constants::missing_docs())
}

/// `builtin_initialize addLinter unusedSimpArgs` (src/Lean/Linter/UnusedSimpArgs.lean).
#[lean_obj::lean_export(
    "_private.Lean.Linter.UnusedSimpArgs.0.Lean.Linter.initFn._@.Lean.Linter.UnusedSimpArgs.2198311501._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_add_unused_simp_args() -> Result<(), IoError> {
    add(crate::elab::linter::constants::unused_simp_args())
}

/// `builtin_initialize builtinHandlersRef : IO.Ref (NameMap Handler) ← IO.mkRef {}`
/// (src/Lean/Linter/MissingDocs.lean:52): its `initFn`, a reference to the empty map (a tree map's
/// leaf, `box(1)`).
#[lean_obj::lean_export(
    "_private.Lean.Linter.MissingDocs.0.Lean.Linter.MissingDocs.initFn._@.Lean.Linter.MissingDocs.537855421._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_missing_docs_builtin_handlers_ref() -> Result<lean_obj::Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(1))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize addBuiltinLinterSet `linter.extra <| NameSet.empty |>.insert … ` (src/Lean/
/// Linter/Extra.lean): its `initFn`, the extra linters' set in insertion order.
#[lean_obj::lean_export(
    "_private.Lean.Linter.Extra.0.Lean.Linter.initFn._@.Lean.Linter.Extra.4111276407._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_linter_extra_set() -> Result<(), IoError> {
    let set = [
        "dupNamespace",
        "unnecessarySeqFocus",
        "unreachableTactic",
        "unusedDecidableInType",
    ]
    .iter()
    .fold(
        crate::data::data::name_map::basic::name_set_empty(),
        |s, n| {
            crate::data::data::name_map::basic::name_set_insert(
                s,
                crate::core::rt::names::name(&["linter", "extra", n]),
            )
        },
    );
    crate::elab::linter::init::add_builtin_linter_set(
        crate::core::rt::names::name(&["linter", "extra"]),
        lean_obj::Value::from_obj(set.into_obj()),
    )
}
