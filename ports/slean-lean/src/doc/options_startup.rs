//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
// src/Lean/Elab/DocString/Builtin/Postponed.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.initFn._@.Lean.Elab.DocString.Builtin.Postponed.3257731387._hygCtx._hyg.4", io, boxed)] init_fn_linter_doc_deferred = "linter.doc.deferred": Bool = true,
        "if true, run the deferred checks recorded while elaborating Verso docstrings";
}

// src/Lean/Elab/DocString.lean
crate::builtin_options! {
    namespace "Lean.Doc";
    private "Lean.Elab.DocString";
    #[lean_obj::lean_export("_private.Lean.Elab.DocString.0.Lean.Doc.initFn._@.Lean.Elab.DocString.2573617544._hygCtx._hyg.4", io, boxed)] init_fn_doc_verso_suggestions = "doc.verso.suggestions": Bool = true,
        "whether to provide suggestions for code elements";
}

/// `src/Lean/Elab/DocString/Builtin/Postponed.lean`'s `builtin_initialize builtinHandlers : IO.Ref
/// (NameMap DeferredCheckHandler) ← IO.mkRef {}`: its `initFn` (`{}` is `Std.TreeMap`'s leaf).
#[lean_obj::lean_export(
    "_private.Lean.Elab.DocString.Builtin.Postponed.0.Lean.Doc.DeferredCheck.initFn._@.Lean.Elab.DocString.Builtin.Postponed.3985216099._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_handlers_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let empty = slean_rt::containers::tree_map::raw::empty();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

// `builtin_initialize deferredCheckExt : PersistentEnvExtension DeferredCheck DeferredCheck (Array
// DeferredCheck) ← registerPersistentEnvExtension { mkInitial := pure #[], addImportedFn := fun _ =>
// pure #[], addEntryFn := Array.push, exportEntriesFn := id, asyncMode := .sync }`
// (src/Lean/DocString/DeferredCheck.lean:68): its `initFn` and the descriptor's compiled lambdas.

lean_obj::import! {
    fn register_persistent_env_extension_red_arg(descr: lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> =
        "l_Lean_registerPersistentEnvExtensionUnsafe___redArg"(descr);
    pap fn deferred_check_ext_export_entries() -> lean_obj::closure::Closure =
        "l___private_Lean_DocString_DeferredCheck_0__Lean_Doc_initFn___lam__0_00___x40_Lean_DocString_DeferredCheck_4160150515____hygCtx___hyg_2____boxed" / 1;
    pap fn deferred_check_ext_export_entries_ex() -> lean_obj::closure::Closure =
        "l___private_Lean_DocString_DeferredCheck_0__Lean_Doc_initFn___lam__1_00___x40_Lean_DocString_DeferredCheck_4160150515____hygCtx___hyg_2____boxed" / 2;
    pap fn deferred_check_ext_stats() -> lean_obj::closure::Closure =
        "l___private_Lean_DocString_DeferredCheck_0__Lean_Doc_initFn___lam__2_00___x40_Lean_DocString_DeferredCheck_4160150515____hygCtx___hyg_2____boxed" / 1;
    pap fn deferred_check_ext_mk_initial(empty: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_DocString_DeferredCheck_0__Lean_Doc_initFn___lam__3_00___x40_Lean_DocString_DeferredCheck_4160150515____hygCtx___hyg_2____boxed" / 2;
    pap fn deferred_check_ext_add_imported(empty: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_DocString_DeferredCheck_0__Lean_Doc_initFn___lam__4_00___x40_Lean_DocString_DeferredCheck_4160150515____hygCtx___hyg_2____boxed" / 4;
    pap fn array_push(erased: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Array_push___boxed" / 3;
}

/// `deferredCheckExt`'s `initFn`: the descriptor as the compiled code builds it (`mkInitial` and
/// `addImportedFn` close over `#[]`, `addEntryFn` is `Array.push`, `exportEntriesFnEx` and `statsFn`
/// the defaults), registered.
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_deferred_check_ext() -> Result<
    lean_types::lean::environment::PersistentEnvExtension<
        lean_types::lean::doc_string::deferred_check::DeferredCheck,
        lean_types::lean::doc_string::deferred_check::DeferredCheck,
        lean_obj::LArray<lean_types::lean::doc_string::deferred_check::DeferredCheck>,
    >,
    lean_types::init::system::io_error::Error,
> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    use lean_types::{Option as LOption, OptionApi as _};
    let empty = || lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::mk(
        crate::core::rt::names::name(&["Lean", "Doc", "deferredCheckExt"]),
        deferred_check_ext_mk_initial(empty()).into_obj(),
        deferred_check_ext_add_imported(empty()).into_obj(),
        array_push(lean_obj::Obj::boxed(0)).into_obj(),
        deferred_check_ext_export_entries_ex().into_obj(),
        deferred_check_ext_stats().into_obj(),
        AsyncMode::sync(),
        LOption::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::mk(
        core,
        deferred_check_ext_export_entries().into_obj(),
    );
    register_persistent_env_extension_red_arg(lean_obj::Shared::new(descr).into_inner().into_obj())
        .map(lean_obj::Value::from_obj)
}

/// `exportEntriesFn := id`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._lam_0._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    boxed
)]
pub fn deferred_check_ext_lam_0(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

/// `exportEntriesFnEx`, the default from `exportEntriesFn`: the same entries at every level.
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._lam_1._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    boxed
)]
pub fn deferred_check_ext_lam_1(_env: &lean_obj::Obj, s: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    OLeanEntries::<lean_obj::Obj>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `statsFn`, the default `fun _ => .nil`.
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._lam_2._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    boxed
)]
pub fn deferred_check_ext_lam_2(_s: &lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `mkInitial := pure #[]` (the `#[]` closed over).
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._lam_3._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn deferred_check_ext_lam_3(empty: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// `addImportedFn := fun _ => pure #[]` (the `#[]` closed over; the `ImportM` context unused).
#[lean_obj::lean_export(
    "_private.Lean.DocString.DeferredCheck.0.Lean.Doc.initFn._lam_4._@.Lean.DocString.DeferredCheck.4160150515._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn deferred_check_ext_lam_4(
    empty: lean_obj::Obj,
    _entries: &lean_obj::Obj,
    _ctx: &lean_obj::Obj,
) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(empty))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "options_startup/derived.rs"]
pub mod derived;
