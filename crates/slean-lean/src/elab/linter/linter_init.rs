//! The linter modules' `builtin_initialize addLinter …` blocks (src/Lean/Linter/*.lean): their
//! `initFn`s, each adding its module's linter to the builtin linters, and `MissingDocs`'s
//! `builtinHandlersRef`'s.

#![forbid(unsafe_code)]

use lean_types::init::system::io_error::Error as IoError;

fn add(linter: lean_types::lean::elab::command::Linter) -> Result<(), IoError> {
    crate::elab::command::add_linter(linter).map(drop)
}

/// `builtin_initialize addLinter checkUnivsLinter` (src/Lean/Linter/CheckUnivs.lean).
pub fn init_fn_add_check_univs_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::check_univs_linter())
}

/// `builtin_initialize addLinter coeLinter` (src/Lean/Linter/Coe.lean).
pub fn init_fn_add_coe_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::coe_linter())
}

/// `builtin_initialize addLinter constructorNameAsVariable`
/// (src/Lean/Linter/ConstructorAsVariable.lean).
pub fn init_fn_add_constructor_name_as_variable() -> Result<(), IoError> {
    add(crate::elab::linter::constants::constructor_name_as_variable())
}

/// `builtin_initialize addLinter defPropLinter` (src/Lean/Linter/DefProp.lean).
pub fn init_fn_add_def_prop_linter() -> Result<(), IoError> {
    add(crate::elab::linter::constants::def_prop_linter())
}

slean_version::if_ge_4_34! {
    /// `builtin_initialize addLinter internalModuleLinter` (src/Lean/Linter/InternalModule.lean).
    pub fn init_fn_add_internal_module_linter() -> Result<(), IoError> {
        add(crate::elab::linter::constants::internal_module_linter())
    }
}

/// `builtin_initialize addLinter missingDocs` (src/Lean/Linter/MissingDocs.lean).
pub fn init_fn_add_missing_docs() -> Result<(), IoError> {
    add(crate::elab::linter::constants::missing_docs())
}

/// `builtin_initialize addLinter unusedSimpArgs` (src/Lean/Linter/UnusedSimpArgs.lean).
pub fn init_fn_add_unused_simp_args() -> Result<(), IoError> {
    add(crate::elab::linter::constants::unused_simp_args())
}

/// `builtin_initialize builtinHandlersRef : IO.Ref (NameMap Handler) ← IO.mkRef {}`
/// (src/Lean/Linter/MissingDocs.lean:52): its `initFn`, a reference to the empty map (a tree map's
/// leaf, `box(1)`).
pub fn init_fn_missing_docs_builtin_handlers_ref() -> Result<lean_obj::Obj, IoError> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(1))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize addBuiltinLinterSet `linter.extra <| NameSet.empty |>.insert … ` (src/Lean/
/// Linter/Extra.lean): its `initFn`, the extra linters' set in insertion order.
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
