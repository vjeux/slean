//! Startup code of `Lean.Linter.Init` (`src/Lean/Linter/Init.lean`): its
//! `register_builtin_option`s' `initFn`s and `builtinLinterSetsRef`'s. Ported by compiler-ir for
//! elaborator core (the coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_all = "linter.all": Bool = false, "enable all linters";
    init_fn_linter_extra = "linter.extra": Bool = false,
        "enables the set of extra linters — linters that are turned off by default and only available via `lake lint`. An extra linter early-returns unless this option is true.";
    init_fn_linter_core_internal = "linter.coreInternal": Bool = false,
        "enables the set of core-internal linters — linters that enforce conventions of the Lean repository itself and are not intended for use by non-core projects.";
}

/// `builtin_initialize builtinLinterSetsRef : IO.Ref (Array (Name × NameSet)) ← IO.mkRef #[]`:
/// its `initFn`.
pub fn init_fn_builtin_linter_sets_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// `builtin_initialize envLinterOptionsRef : IO.Ref (Array (Lean.Option Bool)) ← IO.mkRef #[]`:
/// its `initFn`.
pub fn init_fn_env_linter_options_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// `builtin_initialize addBuiltinLinterSet `linter.coreInternal <| NameSet.empty |>.insert
/// `linter.coreInternal.internalModule` (src/Lean/Linter/CoreInternal.lean): its `initFn`.
pub fn init_fn_core_internal_linter_set() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_containers::TreeSetExt as _;
    let set = lean_types::lean_std::data::tree_set::basic::TreeSet::<lean_types::init::prelude::Name>::empty()
        .insert(
            lean_containers::name::quick_cmp,
            slean_core::rt::names::name(&["linter", "coreInternal", "internalModule"]),
        );
    crate::init::add_builtin_linter_set(
        lean_obj::Shared::new(slean_core::rt::names::name(&["linter", "coreInternal"]))
            .into_inner(),
        lean_obj::Shared::new(set).into_inner(),
    )
}
