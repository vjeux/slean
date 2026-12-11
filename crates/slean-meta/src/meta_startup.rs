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
        private_name(
            &["Lean", "Meta", "MethodSpecs"],
            &["Lean", "methodSpecsSimpExtension"],
        ),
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

// ---- Reserved-name predicates: the environment's extension state holds them, so each is an
// exported function (its `initFn` lambda's entry) and the registration a pap of its symbol,
// never a Rust closure (an external object would keep the heap image from saving).

/// `.str p s`'s parts, if `n` is a string name.
fn str_parts(
    n: &lean_types::init::prelude::Name,
) -> Option<(lean_types::init::prelude::Name, String)> {
    use lean_types::init::prelude::NameView;
    match n.view() {
        NameView::Str { pre, str: s } => Some((pre.clone(), s.as_str().to_string())),
        _ => None,
    }
}

/// CongrTheorems' predicate (`_lam_0`): `.str p s` with `s` an `hcongr_<n>` or `congr_simp`
/// suffix of a declaration `p` the environment has.
pub fn congr_theorems_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    congr_theorems_reserved_name_predicate_core(env, n) as u8
}

fn congr_theorems_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    let Some((p, s)) = str_parts(&lean_types::init::prelude::Name::from_obj(n)) else {
        return false;
    };
    (crate::congr_theorems::is_hcongr_reserved_name_suffix(&s) || s == "congr_simp")
        && lean_calls::lean::environment::contains(env, p, false)
}

/// CtorIdxHInj's predicate (`_lam_0`): `.str p "hinj"` with `p` a `ctorIdx` declaration.
pub fn ctor_idx_hinj_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    ctor_idx_hinj_reserved_name_predicate_core(env, n) as u8
}

fn ctor_idx_hinj_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    match str_parts(&lean_types::init::prelude::Name::from_obj(n)) {
        Some((p, s)) if s == "hinj" => {
            use lean_types::OptionApi as _;
            lean_calls::lean::meta::constructions::ctor_idx::is_ctor_idx_core_q(env, p)
                .get()
                .is_some()
        }
        _ => false,
    }
}

/// Eqns' predicate (`_lam_0`): an equation-like name exactly as `mkEqLikeNameFor` builds it for
/// its declaration and suffix (the private prefix included).
pub fn eqns_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    eqns_reserved_name_predicate_core(env, n) as u8
}

fn eqns_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    let n = lean_types::init::prelude::Name::from_obj(n);
    match crate::eqns::decl_from_eq_like_name(&env, &n) {
        Some((decl, suffix)) => lean_calls::init::prelude::name_beq(
            &n,
            &crate::eqns::mk_eq_like_name_for(&env, &decl, &suffix),
        ),
        None => false,
    }
}

/// Injective's predicate (`_lam_0`): `.str p "hinj"` with `p` a constructor.
pub fn injective_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    injective_reserved_name_predicate_core(env, n) as u8
}

fn injective_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    use lean_types::lean::declaration::ConstantInfoView;
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    match str_parts(&lean_types::init::prelude::Name::from_obj(n)) {
        Some((p, s)) if s == "hinj" => matches!(
            crate::imports::environment_find_q(&env, &p)
                .as_ref()
                .map(|ci| ci.view()),
            Some(ConstantInfoView::CtorInfo { .. })
        ),
        _ => false,
    }
}

/// MethodSpecs' predicate (`_lam_0`): a spec theorem name of an instance.
pub fn method_specs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    method_specs_reserved_name_predicate_core(env, n) as u8
}

fn method_specs_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    let env = lean_types::lean::environment::LeanEnvironment::from_obj(env);
    crate::method_specs::is_spec_thm_name_for(&env, &lean_types::init::prelude::Name::from_obj(n))
        .is_some()
}

/// `registerReservedNamePredicate p` for a predicate closure over an exported entry.
#[allow(dead_code)]
fn register_reserved_name_predicate(
    p: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::resolve_name::register_reserved_name_predicate(
        lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
    )
}

/// CongrTheorems' `builtin_initialize registerReservedNamePredicate …`: its `initFn`.
pub fn init_fn_congr_theorems_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(congr_theorems_predicate_pap())
}

/// CtorIdxHInj's `builtin_initialize registerReservedNamePredicate …`: its `initFn`.
pub fn init_fn_ctor_idx_hinj_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(ctor_idx_hinj_predicate_pap())
}

/// Eqns' `builtin_initialize registerReservedNamePredicate …`: its `initFn`.
pub fn init_fn_eqns_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(eqns_predicate_pap())
}

/// Injective's `builtin_initialize registerReservedNamePredicate …`: its `initFn`.
pub fn init_fn_injective_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(injective_predicate_pap())
}

lean_obj::import! {
    pap fn congr_theorems_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1395845979____hygCtx___hyg_2____boxed" / 2;
    pap fn ctor_idx_hinj_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_3745005406____hygCtx___hyg_2____boxed" / 2;
    pap fn eqns_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_758090479____hygCtx___hyg_2____boxed" / 2;
    pap fn injective_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2395338317____hygCtx___hyg_2____boxed" / 2;
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `registerReservedNameAction act` (`act : Name → CoreM Bool`).
fn register_reserved_name_action(
    act: impl Fn(&mut lean_types::monad::CoreM<'_>, lean_types::init::prelude::Name) -> CoreR<bool>
    + Send
    + Sync
    + 'static,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let c = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![],
        1,
        move |c, _, mut args| {
            let n = lean_types::init::prelude::Name::from_obj(args.pop().expect("the name"));
            act(c, n)
                .map(|b| lean_obj::Obj::boxed(b as usize))
                .map_err(lean_obj::Value::into_obj)
        },
    );
    lean_calls::lean::reserved_name_action::register_reserved_name_action(
        lean_obj::Shared::new(c.into_obj()).into_inner(),
    )
}

/// `MetaM.run' x` (the default context and state).
fn run_meta<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut crate::basic::MetaM<'_>) -> CoreR<T>,
) -> CoreR<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = lean_calls::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = lean_calls::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        f(&mut m3)
    });
    r
}

/// `realizeConst forConst constName do addDecl (← mkThmOrUnsafeDef (← mk captures))`; the
/// captures are the realizing closure's fixed Lean arguments (Lean values never cross threads in
/// Rust state).
fn realize_theorem(
    m: &mut crate::basic::MetaM<'_>,
    for_const: lean_types::init::prelude::Name,
    const_name: lean_types::init::prelude::Name,
    captures: Vec<lean_obj::Obj>,
    mk: fn(
        &mut crate::basic::MetaM<'_>,
        &[lean_obj::Obj],
    ) -> CoreR<lean_types::lean::declaration::TheoremVal>,
) -> CoreR<()> {
    use crate::basic::MetaOps as _;
    use lean_obj::Value as _;
    let realize = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        captures,
        0,
        move |m, caps, _| {
            let thm = mk(m, caps).map_err(lean_obj::Value::into_obj)?;
            let decl = crate::eqns::mk_thm_or_unsafe_def(&m.env(), thm);
            lean_calls::lean::add_decl::lean_add_decl(m.inner_mut(), decl, false)
                .map_err(lean_obj::Value::into_obj)?;
            Ok(lean_obj::Obj::boxed(0))
        },
    );
    crate::realize::realize_const(m, for_const, const_name, realize.into_obj())
}

/// Injective's action: `.str p "hinj"` of a constructor `p`, its `hinj` theorem realized.
pub fn init_fn_injective_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::declaration::ConstantInfoView;
    register_reserved_name_action(|c, name| {
        let Some((p, s)) = str_parts(&name) else {
            return Ok(false);
        };
        if s != "hinj" {
            return Ok(false);
        }
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let Some(ci) = crate::imports::environment_find_q(&env, &p) else {
            return Ok(false);
        };
        let ConstantInfoView::CtorInfo { val: ctor } = ci.view() else {
            return Ok(false);
        };
        let ctor = ctor.clone();
        run_meta(c, |m| {
            let Some(thm) = crate::injective::mk_hinjective_theorem_q(m, &name, &ctor)? else {
                return Ok(false);
            };
            realize_theorem(
                m,
                p.clone(),
                name.clone(),
                vec![thm.into_obj()],
                |_, caps| Ok(lean_obj::Value::from_obj(caps[0].clone())),
            )?;
            Ok(true)
        })
    })
}

/// CtorIdxHInj's action: `.str p "hinj"` of a `ctorIdx` declaration `p`, its `hinj` theorem
/// realized.
pub fn init_fn_ctor_idx_hinj_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        use lean_types::OptionApi as _;
        let Some((p, s)) = str_parts(&name) else {
            return Ok(false);
        };
        if s != "hinj" {
            return Ok(false);
        }
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let Some(ind) =
            lean_calls::lean::meta::constructions::ctor_idx::is_ctor_idx_core_q(env, p.clone())
                .get()
                .cloned()
        else {
            return Ok(false);
        };
        run_meta(c, |m| {
            realize_theorem(
                m,
                p.clone(),
                name.clone(),
                vec![name.clone().into_obj(), ind.clone().into_obj()],
                |m, caps| {
                    use lean_obj::Value as _;
                    crate::ctor_idx_hinj::mk_hinjective_theorem_q(
                        m,
                        lean_types::init::prelude::Name::cast_ref(&caps[0]),
                        lean_types::lean::declaration::InductiveVal::cast_ref(&caps[1]),
                    )
                },
            )?;
            Ok(true)
        })
    })
}

/// MethodSpecs' `builtin_initialize` of its reserved-name predicate and action: its `initFn`.
pub fn init_fn_method_specs_reserved_names()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(method_specs_predicate_pap())?;
    register_reserved_name_action(|c, name| {
        let env = slean_core::rt::core_m::CoreOps::env(c);
        match crate::method_specs::is_spec_thm_name_for(&env, &name) {
            Some(inst) => {
                run_meta(c, |m| crate::method_specs::gen_specs(m, &inst))?;
                Ok(true)
            }
            None => Ok(false),
        }
    })
}

/// Eqns' `builtin_initialize` of its reserved-name action (equation and unfold theorems, under a
/// `ReservedNameAction` trace node) and the `Elab.definition.eqns` trace class: its `initFn`.
pub fn init_fn_eqns_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        let cls = slean_core::rt::names::name(&["ReservedNameAction"]);
        let n2 = name.clone();
        slean_core::rt::trace::with_trace_node(
            c,
            &cls,
            slean_core::rt::trace::bool_trace_result,
            move |_, _| {
                Ok(slean_core::m!(
                    "Lean.Meta.Eqns reserved name action for ",
                    lean_calls::lean::message::of_name(n2.clone())
                ))
            },
            |c| {
                let env = slean_core::rt::core_m::CoreOps::env(c);
                if let Some((decl, suffix)) = crate::eqns::decl_from_eq_like_name(&env, &name) {
                    if lean_calls::init::prelude::name_beq(
                        &name,
                        &crate::eqns::mk_eq_like_name_for(&env, &decl, &suffix),
                    ) {
                        if crate::eqns::is_eqn_reserved_name_suffix(&suffix) {
                            return Ok(
                                run_meta(c, |m| crate::eqns::get_eqns_for_q(m, &decl))?.is_some()
                            );
                        }
                        if suffix == "eq_def" {
                            return Ok(run_meta(c, |m| {
                                crate::eqns::get_unfold_eqn_for_q(m, &decl, true)
                            })?
                            .is_some());
                        }
                    }
                }
                Ok(false)
            },
            true,
            "",
        )
    })?;
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Eqns"],
        &["Lean", "Meta", "initFn"],
        3137104340,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Elab.definition.eqns")).into_inner(),
        false,
        r,
    )
}

lean_obj::import! {
    pap fn method_specs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_initFn___lam__0_00___x40_Lean_Meta_MethodSpecs_784571591____hygCtx___hyg_2____boxed" / 2;
}
