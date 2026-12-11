//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.AppBuilder Lean.Meta.Basic Lean.Meta.Check Lean.Meta.Closure
//! Lean.Meta.CongrTheorems Lean.Meta.DecLevel Lean.Meta.Eqns Lean.Meta.Injective
//! Lean.Meta.Instances Lean.Meta.LetToHave Lean.Meta.LevelDefEq Lean.Meta.MethodSpecs
//! Lean.Meta.MkIffOfInductiveProp Lean.Meta.UnificationHint Lean.Meta.WrapInstance

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Check"];
    namespace ["Lean", "Meta"];
    init_fn_meta_check = 395883478: "Meta.check", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Closure"];
    namespace ["Lean", "Meta"];
    init_fn_meta_closure = 210311863: "Meta.Closure", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "CongrTheorems"];
    namespace ["Lean", "Meta"];
    init_fn_congr_thm = 3482611248: "congr.thm", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "DecLevel"];
    namespace ["Lean", "Meta"];
    init_fn_meta_is_level_def_eq_step = 3263537904: "Meta.isLevelDefEq.step", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Injective"];
    namespace ["Lean", "Meta"];
    init_fn_meta_injective = 4172903888: "Meta.injective", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "MethodSpecs"];
    namespace ["Lean"];
    init_fn_meta_method_specs = 2329740376: "Meta.MethodSpecs", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "MkIffOfInductiveProp"];
    namespace ["Lean", "Meta"];
    init_fn_meta_mk_iff_of_inductive_prop = 3649998058: "Meta.MkIffOfInductiveProp", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "UnificationHint"];
    namespace ["Lean", "Meta"];
    init_fn_meta_is_def_eq_hint = 2674080740: "Meta.isDefEq.hint", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "WrapInstance"];
    namespace ["Lean", "Meta"];
    init_fn_meta_wrap_instance = 3246864463: "Meta.wrapInstance", false;
}

/// `builtin_initialize` of 3 `registerTraceClass`es (Lean.Meta.AppBuilder): its `initFn`.
pub fn init_fn_meta_app_builder() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "AppBuilder"],
        &["Lean", "Meta", "initFn"],
        902289040,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.appBuilder")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.appBuilder.result"))
            .into_inner(),
        true,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.appBuilder.error"))
            .into_inner(),
        true,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.Basic): its `initFn`.
pub fn init_fn_meta_is_level_def_eq_postponed()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Basic"],
        &["Lean", "initFn"],
        2682336532,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name(
            "Meta.isLevelDefEq.postponed",
        ))
        .into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.realizeConst")).into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `isDefEqStuck` (Lean.Meta.Basic): its `initFn`.
pub fn init_fn_is_def_eq_stuck_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&["isDefEqStuck"])).into_inner(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.Basic): its `initFn`.
pub fn init_fn_meta() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Basic"],
        &["Lean", "Meta", "initFn"],
        4196696338,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.debug")).into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.LetToHave): its `initFn`.
pub fn init_fn_meta_let_to_have() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "LetToHave"],
        &["Lean", "Meta", "initFn"],
        1606831773,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.letToHave")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.letToHave.debug")).into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.LevelDefEq): its `initFn`.
pub fn init_fn_meta_is_level_def_eq()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "LevelDefEq"],
        &["Lean", "Meta", "initFn"],
        1935786688,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.isLevelDefEq")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.isLevelDefEq.stuck"))
            .into_inner(),
        true,
        r.clone(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `method_specs_simp` (Lean.Meta.MethodSpecs): its `initFn`.
pub fn init_fn_method_specs_simp_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["method_specs_simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "simp lemma used to post-process the theorem created by `@[method_specs]`.",
        ))
        .into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[
            "_private",
            "Lean",
            "Meta",
            "MethodSpecs",
            "0",
            "Lean",
            "methodSpecsSimpExtension",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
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

/// `builtin_initialize completionBlackListExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension` (Lean.Meta.CompletionName; `.mainOnly`): its `initFn`.
pub fn init_fn_completion_black_list_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "completionBlackListExt"]),
        AsyncMode::main_only(),
    )
}

/// `builtin_initialize recExt : TagDeclarationExtension ← mkTagDeclarationExtension `recExt
/// (asyncMode := .async .asyncEnv)` (Lean.Meta.RecExt): its `initFn`.
pub fn init_fn_rec_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        slean_core::rt::names::name(&["recExt"]),
        AsyncMode::r#async(AsyncBranch::AsyncEnv),
    )
}

/// `builtin_initialize congrKindsExt : MapDeclarationExtension (Array CongrArgKind) ←
/// mkMapDeclarationExtension` (Lean.Meta.CongrTheorems; the default `exportEntriesFn`): its
/// `initFn`.
pub fn init_fn_congr_kinds_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    mk_map_declaration_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "congrKindsExt"]),
        |env, s| crate::eqns_startup::init_fn_eqn_options_ext_lam_0(env, s),
    )
}
