//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Tactic.AC.Main Lean.Meta.Tactic.Acyclic Lean.Meta.Tactic.Cases
//! Lean.Meta.Tactic.Contradiction Lean.Meta.Tactic.Induction Lean.Meta.Tactic.Injection
//! Lean.Meta.Tactic.LibrarySearch Lean.Meta.Tactic.NormCast Lean.Meta.Tactic.Rewrites
//! Lean.Meta.Tactic.SolveByElim Lean.Meta.Tactic.SplitIf Lean.Meta.Tactic.Subst

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "AC", "Main"];
    namespace ["Lean", "Meta", "AC"];
    init_fn_meta_a_c = 4236260923: "Meta.AC", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Acyclic"];
    namespace ["Lean", "MVarId"];
    init_fn_meta_tactic_acyclic = 1360063758: "Meta.Tactic.acyclic", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Cases"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_cases = 4241171151: "Meta.Tactic.cases", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Contradiction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_contradiction = 911661800: "Meta.Tactic.contradiction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Induction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_induction = 2221195325: "Meta.Tactic.induction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Injection"];
    namespace [];
    init_fn_meta_tactic_injection = 1583609249: "Meta.Tactic.injection", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "LibrarySearch"];
    namespace ["Lean", "Meta", "LibrarySearch"];
    init_fn_tactic_library_search = 4259869437: "Tactic.librarySearch", false;
    init_fn_tactic_library_search_lemmas = 472600257: "Tactic.librarySearch.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Rewrites"];
    namespace ["Lean", "Meta", "Rewrites"];
    init_fn_tactic_rewrites = 2316440083: "Tactic.rewrites", false;
    init_fn_tactic_rewrites_lemmas = 414759425: "Tactic.rewrites.lemmas", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SolveByElim"];
    namespace ["Lean", "Meta", "SolveByElim"];
    init_fn_meta_tactic_solve_by_elim = 1979843508: "Meta.Tactic.solveByElim", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "SplitIf"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_split_if = 3526097586: "Meta.Tactic.splitIf", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Subst"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_subst = 1630641459: "Meta.Tactic.subst", false;
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_2955776588()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_library_search_ref_858108106()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `Lean.Meta.LibrarySearch.abortSpeculation` (Lean.Meta.Tactic.LibrarySearch): its `initFn`.
pub fn init_fn_lean_meta_library_search_abort_speculation_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "Lean",
            "Meta",
            "LibrarySearch",
            "abortSpeculation",
        ]))
        .into_inner(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `push_cast` (Lean.Meta.Tactic.NormCast): its `initFn`.
pub fn init_fn_push_cast_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["push_cast"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("The `push_cast` simp attribute uses `norm_cast` lemmas to move casts toward the leaf nodes of the expression.")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&["Lean", "Meta", "NormCast", "pushCastExt"])).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize … : IO.Ref (Option …) ← IO.mkRef none` (Lean.Meta.Tactic.Rewrites): its `initFn`.
pub fn init_fn_rewrites_ref_1824551397()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(lean_obj::Obj::boxed(0))
            .as_obj()
            .clone(),
    )
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `registerEnvExtension (pure initial) (asyncMode := mode) (logWrites := log_writes)` with
/// `name := decl_name%` and no replay: the `IO` action returning `initial`, as the `initFn`'s
/// `_lam_0` pap is.
#[allow(dead_code)]
fn register_pure_env_extension(
    initial: lean_obj::Obj,
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
    log_writes: bool,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let initial = lean_obj::Shared::new(initial).into_inner();
    let mk_initial = lean_obj::closure::Closure::from_fn_with(vec![initial], 1, |caps, _world| {
        lean_obj::closure::est_out(Ok(caps[0].clone()))
    });
    lean_calls::lean::environment::register_env_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(lean_obj::Value::into_obj(mk_initial)).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        mode,
        lean_obj::Shared::new(name).into_inner(),
        false,
        log_writes,
    )
    .map(lean_obj::Value::into_obj)
}

/// `mkTagDeclarationExtension name (asyncMode := mode)` (no `logWrites`).
#[allow(dead_code)]
fn mk_tag_declaration_extension(
    name: lean_types::init::prelude::Name,
    mode: lean_types::lean::environment::AsyncMode,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::env_extension::mk_tag_declaration_extension(
        lean_obj::Shared::new(name).into_inner(),
        mode,
        false,
    )
}

/// `mkMapDeclarationExtension name` (`asyncMode := .async .mainEnv`, no `logWrites`) with this
/// `exportEntriesFn : Environment → NameMap α → OLeanEntries (Array (Name × α))`.
#[allow(dead_code)]
fn mk_map_declaration_extension(
    name: lean_types::init::prelude::Name,
    export_entries: impl Fn(lean_obj::Obj, &lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    let f = lean_obj::closure::Closure::from_fn_with(vec![], 2, move |_, args| {
        let mut it = args.into_iter();
        let env = it.next().expect("the environment");
        let s = it.next().expect("the map");
        export_entries(env, &s)
    });
    lean_calls::lean::env_extension::mk_map_declaration_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(name).into_inner(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        false,
        lean_obj::Shared::new(lean_obj::Value::into_obj(f)).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `_private.<module>.0.<name>`: a private declaration's name, multi-threaded.
#[allow(dead_code)]
fn private_name(module: &[&str], name: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi as _};
    let mut n = Name::str(Name::anonymous(), lean_obj::LString::new("_private"));
    for p in module {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    n = Name::num(n, lean_obj::Nat::from_u64(0));
    for p in name {
        n = Name::str(n, lean_obj::LString::new(p));
    }
    lean_obj::Shared::new(n).into_inner()
}

/// The empty `PHashMap` (`{}`: an entries root of 32 nulls).
#[allow(dead_code)]
fn empty_phash_map() -> lean_obj::Obj {
    use lean_containers::PersistentHashMapExt as _;
    lean_obj::Value::into_obj(
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<
            lean_types::init::prelude::Name,
            lean_obj::Obj,
        >::empty(),
    )
}

/// `builtin_initialize funIndInfoExt : MapDeclarationExtension FunIndInfo ←
/// mkMapDeclarationExtension` (Lean.Meta.Tactic.FunIndInfo; the default `exportEntriesFn`): its
/// `initFn`.
pub fn init_fn_fun_ind_info_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    mk_map_declaration_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "funIndInfoExt"]),
        |env, s| slean_meta::eqns_startup::init_fn_eqn_options_ext_lam_0(env, s),
    )
}
