//! Startup code of this crate's Lean.Meta.* modules (Lean v4.37.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.AppBuilder Lean.Meta.Basic Lean.Meta.Check Lean.Meta.Closure
//! Lean.Meta.CongrTheorems Lean.Meta.DecLevel Lean.Meta.Eqns Lean.Meta.Injective
//! Lean.Meta.Instances Lean.Meta.LetToHave Lean.Meta.LevelDefEq Lean.Meta.MethodSpecs
//! Lean.Meta.MkIffOfInductiveProp Lean.Meta.UnificationHint Lean.Meta.WrapInstance

#[allow(unused_imports)]
use crate::meta::startup::*;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Check"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Check.0.Lean.Meta.initFn._@.Lean.Meta.Check.395883478._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_check = 395883478: "Meta.check", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Closure"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Closure.0.Lean.Meta.initFn._@.Lean.Meta.Closure.210311863._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_closure = 210311863: "Meta.Closure", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "CongrTheorems"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.CongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.CongrTheorems.3482611248._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_congr_thm = 3482611248: "congr.thm", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "DecLevel"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.DecLevel.0.Lean.Meta.initFn._@.Lean.Meta.DecLevel.3263537904._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_is_level_def_eq_step = 3263537904: "Meta.isLevelDefEq.step", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Injective"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Injective.0.Lean.Meta.initFn._@.Lean.Meta.Injective.4172903888._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_injective = 4172903888: "Meta.injective", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "MethodSpecs"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.MethodSpecs.0.Lean.initFn._@.Lean.Meta.MethodSpecs.2329740376._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_method_specs = 2329740376: "Meta.MethodSpecs", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "MkIffOfInductiveProp"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.MkIffOfInductiveProp.0.Lean.Meta.initFn._@.Lean.Meta.MkIffOfInductiveProp.3649998058._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_mk_iff_of_inductive_prop = 3649998058: "Meta.MkIffOfInductiveProp", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "UnificationHint"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.UnificationHint.0.Lean.Meta.initFn._@.Lean.Meta.UnificationHint.2674080740._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_is_def_eq_hint = 2674080740: "Meta.isDefEq.hint", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "WrapInstance"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.initFn._@.Lean.Meta.WrapInstance.3246864463._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_wrap_instance = 3246864463: "Meta.wrapInstance", false;
}

/// `builtin_initialize` of 3 `registerTraceClass`es (Lean.Meta.AppBuilder): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.AppBuilder.0.Lean.Meta.initFn._@.Lean.Meta.AppBuilder.902289040._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_app_builder() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "AppBuilder"],
        &["Lean", "Meta", "initFn"],
        902289040,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.appBuilder")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.appBuilder.result"))
            .into_inner(),
        true,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.appBuilder.error"))
            .into_inner(),
        true,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.Basic): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Basic.0.Lean.initFn._@.Lean.Meta.Basic.2682336532._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_is_level_def_eq_postponed()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Basic"],
        &["Lean", "initFn"],
        2682336532,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name(
            "Meta.isLevelDefEq.postponed",
        ))
        .into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.realizeConst")).into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize … ← registerInternalExceptionId `isDefEqStuck` (Lean.Meta.Basic): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Basic.0.Lean.Meta.initFn._@.Lean.Meta.Basic.4017134330._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_is_def_eq_stuck_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["isDefEqStuck"])).into_inner(),
    )
}

/// `builtin_initialize stringLitToCtorExceptionId : InternalExceptionId ← registerInternalExceptionId
/// `stringLitToCtor` (Lean.Meta.Basic, see `Config.stringLitToCtor`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Basic.0.Lean.Meta.initFn._@.Lean.Meta.Basic.703952611._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_string_lit_to_ctor_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["stringLitToCtor"])).into_inner(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.Basic): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Basic.0.Lean.Meta.initFn._@.Lean.Meta.Basic.4196696338._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Basic"],
        &["Lean", "Meta", "initFn"],
        4196696338,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.debug")).into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.LetToHave): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.LetToHave.0.Lean.Meta.initFn._@.Lean.Meta.LetToHave.1606831773._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_let_to_have() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "LetToHave"],
        &["Lean", "Meta", "initFn"],
        1606831773,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.letToHave")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.letToHave.debug"))
            .into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.LevelDefEq): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.LevelDefEq.0.Lean.Meta.initFn._@.Lean.Meta.LevelDefEq.1935786688._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_is_level_def_eq()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "LevelDefEq"],
        &["Lean", "Meta", "initFn"],
        1935786688,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.isLevelDefEq")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.isLevelDefEq.stuck"))
            .into_inner(),
        true,
        r.clone(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `method_specs_simp` (Lean.Meta.MethodSpecs): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._@.Lean.Meta.MethodSpecs.2970555752._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_method_specs_simp_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["method_specs_simp"])).into_inner(),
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

/// `builtin_initialize completionBlackListExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension` (Lean.Meta.CompletionName; `.mainOnly`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CompletionName.0.Lean.Meta.initFn._@.Lean.Meta.CompletionName.3302084676._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_completion_black_list_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "completionBlackListExt"]),
        AsyncMode::main_only(),
    )
}

/// `builtin_initialize recExt : TagDeclarationExtension ← mkTagDeclarationExtension `recExt
/// (asyncMode := .async .asyncEnv)` (Lean.Meta.RecExt): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.RecExt.0.Lean.Meta.initFn._@.Lean.Meta.RecExt.2067193597._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_rec_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        crate::core::rt::names::name(&["recExt"]),
        AsyncMode::r#async(AsyncBranch::AsyncEnv),
    )
}

/// `builtin_initialize congrKindsExt : MapDeclarationExtension (Array CongrArgKind) ←
/// mkMapDeclarationExtension` (Lean.Meta.CongrTheorems; the default `exportEntriesFn`): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.CongrTheorems.118617060._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_congr_kinds_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    mk_map_declaration_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "congrKindsExt"]),
        |env, s| crate::meta::eqns_startup::init_fn_eqn_options_ext_lam_0(env, s),
    )
}

// ---- Reserved-name predicates: the environment's extension state holds them, so each is an
// exported function (its `initFn` lambda's entry) and the registration a pap of its symbol,
// never a Rust closure (an external object would keep the heap image from saving).

/// CongrTheorems' predicate (`_lam_0`): `.str p s` with `s` an `hcongr_<n>` or `congr_simp`
/// suffix of a declaration `p` the environment has.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.CongrTheorems.1460259042._hygCtx._hyg.2",
    boxed
)]
pub fn congr_theorems_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    congr_theorems_reserved_name_predicate_core(env, n) as u8
}

fn congr_theorems_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    congr_theorems_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    )
}

/// [`congr_theorems_reserved_name_predicate`] over borrowed arguments.
fn congr_theorems_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    let Some((p, s)) = str_parts(n) else {
        return false;
    };
    (crate::meta::congr_theorems::is_hcongr_reserved_name_suffix(s) || s == "congr_simp")
        && crate::env::environment::contains(env.clone(), p.clone(), false)
}

/// CtorIdxHInj's candidate filter (`_lam_0`): `(· == "hinj")`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.CtorIdxHInj.3092447631._hygCtx._hyg.2",
    boxed
)]
pub fn ctor_idx_hinj_reserved_name_candidate(s: &lean_obj::LString) -> bool {
    s.as_str() == "hinj"
}

/// CtorIdxHInj's predicate (`_lam_1`): `.str p "hinj"` with `p` a `ctorIdx` declaration.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.CtorIdxHInj.3092447631._hygCtx._hyg.2",
    boxed
)]
pub fn ctor_idx_hinj_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    ctor_idx_hinj_reserved_name_predicate_core(env, n) as u8
}

fn ctor_idx_hinj_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    ctor_idx_hinj_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    )
}

/// [`ctor_idx_hinj_reserved_name_predicate`] over borrowed arguments.
fn ctor_idx_hinj_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    match str_parts(n) {
        Some((p, s)) if s == "hinj" => {
            use lean_types::OptionApi as _;
            crate::meta_match::constructions::ctor_idx::exports::is_ctor_idx_core_q(
                env.clone(),
                p.clone(),
            )
            .get()
            .is_some()
        }
        _ => false,
    }
}

/// Eqns' predicate (`_lam_0`): an equation-like name exactly as `mkEqLikeNameFor` builds it for
/// its declaration and suffix (the private prefix included).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Eqns.293013915._hygCtx._hyg.2",
    boxed
)]
pub fn eqns_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    eqns_reserved_name_predicate_core(env, n) as u8
}

fn eqns_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    eqns_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    )
}

/// [`eqns_reserved_name_predicate`] over borrowed arguments.
fn eqns_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    match crate::meta::eqns::decl_from_eq_like_name(env, n) {
        Some((decl, suffix)) => lean_types::externs::init::prelude::name_beq(
            n,
            &crate::meta::eqns::mk_eq_like_name_for(env, &decl, &suffix),
        ),
        None => false,
    }
}

/// Injective's candidate filter (`_lam_0`): `(· == hinjSuffix)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Injective.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Injective.2160816523._hygCtx._hyg.2",
    boxed
)]
pub fn injective_reserved_name_candidate(s: &lean_obj::LString) -> bool {
    s.as_str() == "hinj"
}

/// Injective's predicate (`_lam_1`): `.str p "hinj"` with `p` a constructor.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Injective.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.Injective.2160816523._hygCtx._hyg.2",
    boxed
)]
pub fn injective_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    injective_reserved_name_predicate_core(env, n) as u8
}

fn injective_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    injective_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    )
}

/// [`injective_reserved_name_predicate`] over borrowed arguments.
fn injective_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    use lean_types::lean::declaration::ConstantInfoView;
    match str_parts(n) {
        Some((p, s)) if s == "hinj" => matches!(
            crate::meta::imports::environment_find_q(env, p)
                .as_ref()
                .map(|ci| ci.view()),
            Some(ConstantInfoView::CtorInfo { .. })
        ),
        _ => false,
    }
}

/// MethodSpecs' predicate (`_lam_0`): a spec theorem name of an instance.
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._lam_0._@.Lean.Meta.MethodSpecs.1656109947._hygCtx._hyg.2",
    boxed
)]
pub fn method_specs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    method_specs_reserved_name_predicate_core(env, n) as u8
}

fn method_specs_reserved_name_predicate_core(env: lean_obj::Obj, n: lean_obj::Obj) -> bool {
    method_specs_reserved_name_predicate_ref(
        &lean_types::lean::environment::LeanEnvironment::from_obj(env),
        &lean_types::init::prelude::Name::from_obj(n),
    )
}

/// [`method_specs_reserved_name_predicate`] over borrowed arguments.
fn method_specs_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    crate::meta::method_specs::is_spec_thm_name_for(env, n).is_some()
}

/// CongrTheorems' `builtin_initialize registerReservedNamePredicate isCongrReservedNameSuffix …`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.CongrTheorems.1460259042._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_congr_theorems_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(
        is_congr_reserved_name_suffix_pap(),
        congr_theorems_predicate_pap(),
    )
}

/// CtorIdxHInj's `builtin_initialize registerReservedNamePredicate (· == "hinj") …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.initFn._@.Lean.Meta.CtorIdxHInj.3092447631._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_ctor_idx_hinj_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(
        ctor_idx_hinj_candidate_pap(),
        ctor_idx_hinj_predicate_pap(),
    )
}

/// Eqns' `builtin_initialize registerReservedNamePredicate isEqnLikeSuffix …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.293013915._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_eqns_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(is_eqn_like_suffix_pap(), eqns_predicate_pap())
}

/// Injective's `builtin_initialize registerReservedNamePredicate (· == hinjSuffix) …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Injective.0.Lean.Meta.initFn._@.Lean.Meta.Injective.2160816523._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_injective_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(injective_candidate_pap(), injective_predicate_pap())
}

lean_obj::import! {
    pap fn congr_theorems_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed" / 2;
    pap fn is_congr_reserved_name_suffix_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_isCongrReservedNameSuffix___boxed" / 1;
    pap fn ctor_idx_hinj_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_3092447631____hygCtx___hyg_2____boxed" / 1;
    pap fn ctor_idx_hinj_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_3092447631____hygCtx___hyg_2____boxed" / 2;
    pap fn eqns_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Eqns_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Eqns_293013915____hygCtx___hyg_2____boxed" / 2;
    pap fn is_eqn_like_suffix_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_isEqnLikeSuffix___boxed" / 1;
    pap fn injective_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Injective_2160816523____hygCtx___hyg_2____boxed" / 1;
    pap fn injective_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Injective_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Injective_2160816523____hygCtx___hyg_2____boxed" / 2;
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

/// `realizeConst forConst constName do addDecl (← mkThmOrUnsafeDef (← mk captures))`; the
/// captures are the realizing closure's fixed Lean arguments (Lean values never cross threads in
/// Rust state).
fn realize_theorem(
    m: &mut crate::meta::basic::MetaM<'_>,
    for_const: lean_types::init::prelude::Name,
    const_name: lean_types::init::prelude::Name,
    captures: Vec<lean_obj::Obj>,
    mk: fn(
        &mut crate::meta::basic::MetaM<'_>,
        &[lean_obj::Obj],
    ) -> CoreR<lean_types::lean::declaration::TheoremVal>,
) -> CoreR<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    let realize = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        captures,
        0,
        move |m, caps, _| {
            let thm = mk(m, caps).map_err(lean_obj::Value::into_obj)?;
            let decl = crate::meta::eqns::mk_thm_or_unsafe_def(&m.env(), thm);
            crate::env::add_decl::add_decl(m.inner_mut(), decl, false)
                .map_err(lean_obj::Value::into_obj)?;
            Ok(lean_obj::Obj::boxed(0))
        },
    );
    crate::meta::realize::realize_const(m, for_const, const_name, realize.into_obj())
}

/// Injective's action: `.str p "hinj"` of a constructor `p`, its `hinj` theorem realized.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Injective.0.Lean.Meta.initFn._@.Lean.Meta.Injective.677622092._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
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
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let Some(ci) = crate::meta::imports::environment_find_q(&env, p) else {
            return Ok(false);
        };
        let ConstantInfoView::CtorInfo { val: ctor } = ci.view() else {
            return Ok(false);
        };
        let ctor = ctor.clone();
        run_meta(c, |m| {
            let Some(thm) = crate::meta::injective::mk_hinjective_theorem_q(m, &name, &ctor)?
            else {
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.CtorIdxHInj.0.Lean.Meta.initFn._@.Lean.Meta.CtorIdxHInj.1686831688._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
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
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let Some(ind) =
            crate::meta_match::constructions::ctor_idx::exports::is_ctor_idx_core_q(env, p.clone())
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
                    crate::meta::ctor_idx_hinj::mk_hinjective_theorem_q(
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

/// MethodSpecs' `builtin_initialize` of its reserved-name predicate (candidates
/// `isSpecThmLikeSuffixCandidate`) and action: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._@.Lean.Meta.MethodSpecs.1656109947._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_method_specs_reserved_names()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(
        is_spec_thm_like_suffix_candidate_pap(),
        method_specs_predicate_pap(),
    )?;
    register_reserved_name_action(|c, name| {
        let env = crate::core::rt::core_m::CoreOps::env(c);
        match crate::meta::method_specs::is_spec_thm_name_for(&env, &name) {
            Some(inst) => {
                run_meta(c, |m| crate::meta::method_specs::gen_specs(m, &inst))?;
                Ok(true)
            }
            None => Ok(false),
        }
    })
}

/// Eqns' `builtin_initialize` of its reserved-name action (equation and unfold theorems, under a
/// `ReservedNameAction` trace node) and the `Elab.definition.eqns` trace class: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Eqns.0.Lean.Meta.initFn._@.Lean.Meta.Eqns.3137104340._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_eqns_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        let cls = crate::core::rt::names::name(&["ReservedNameAction"]);
        let n2 = name.clone();
        crate::core::rt::trace::with_trace_node(
            c,
            &cls,
            crate::core::rt::trace::bool_trace_result,
            move |_, _| {
                Ok(crate::m!(
                    "Lean.Meta.Eqns reserved name action for ",
                    crate::data::vocab::message::message_of_name(n2.clone())
                ))
            },
            |c| {
                let env = crate::core::rt::core_m::CoreOps::env(c);
                if let Some((decl, suffix)) = crate::meta::eqns::decl_from_eq_like_name(&env, &name)
                {
                    if lean_types::externs::init::prelude::name_beq(
                        &name,
                        &crate::meta::eqns::mk_eq_like_name_for(&env, &decl, &suffix),
                    ) {
                        if crate::meta::eqns::is_eqn_reserved_name_suffix(&suffix) {
                            return Ok(run_meta(c, |m| {
                                crate::meta::eqns::get_eqns_for_q(m, &decl)
                            })?
                            .is_some());
                        }
                        if suffix == "eq_def" {
                            return Ok(run_meta(c, |m| {
                                crate::meta::eqns::get_unfold_eqn_for_q(m, &decl, true)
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
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Eqns"],
        &["Lean", "Meta", "initFn"],
        3137104340,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Elab.definition.eqns"))
            .into_inner(),
        false,
        r,
    )
}

lean_obj::import! {
    pap fn method_specs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_initFn___lam__0_00___x40_Lean_Meta_MethodSpecs_1656109947____hygCtx___hyg_2____boxed" / 2;
    pap fn is_spec_thm_like_suffix_candidate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_isSpecThmLikeSuffixCandidate___boxed" / 1;
}

/// Coe's `coe_decl` tag attribute's `validate` (`_lam_0`, the default `fun _ => pure ()`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Coe.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Coe.1863807188._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn coe_decl_attr_validate(
    _c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(0))
}

/// Tags declarations to be unfolded during coercion elaboration.
///
/// This is mostly used to hide coercion implementation details and show the coerced result instead of
/// an application of auxiliary definitions (e.g. `CoeT.coe`, `Coe.coe`). This attribute only works on
/// reducible functions and instance projections.
#[lean_obj::builtin_doc(
    decl = "Lean.Meta.coeDeclAttr",
    lean_src = "Lean/Meta/Coe.lean:13",
    doc,
    range = "13:0-22:112",
    selection = "21:19-21:30"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Coe.0.Lean.Meta.initFn._@.Lean.Meta.Coe.1863807188._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_coe_decl_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::attributes::register_tag_attribute(
        lean_obj::Shared::new(crate::core::rt::names::name(&["coe_decl"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "auxiliary definition used to implement coercion (unfolded during elaboration)",
        ))
        .into_inner(),
        lean_obj::Shared::new(lean_obj::Value::into_obj(coe_decl_attr_validate_pap())).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Meta",
            "coeDeclAttr",
        ]))
        .into_inner(),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        AsyncMode::main_only(),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn coe_decl_attr_validate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed" / 4;
}

/// UnificationHint's `builtin_initialize unificationHintExtension : SimpleScopedEnvExtension
/// UnificationHintEntry UnificationHints ← registerSimpleScopedEnvExtension { addEntry :=
/// UnificationHints.add, initial := {}, trackGen := true }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.UnificationHint.0.Lean.Meta.initFn._@.Lean.Meta.UnificationHint.3890461423._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_unification_hint_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::meta::unification_hint::{UnificationHintEntry, UnificationHints};
    register_simple_scoped_env_extension_ex(
        crate::core::rt::names::name(&["Lean", "Meta", "unificationHintExtension"]),
        |s, e| {
            crate::meta::unification_hint::unification_hints_add(
                UnificationHints::from_obj(s),
                &UnificationHintEntry::from_obj(e),
            )
            .into_obj()
        },
        lean_obj::Value::into_obj(crate::meta::discr_tree::basic::empty()),
        |s| s,
        export_uniform,
        true,
        false,
    )
}

/// UnificationHint's `unification_hint` attribute's `add` (`_lam_0`; two hoisted constants
/// first): no arguments, then `addUnificationHint declName kind` at `MetaM.run`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.UnificationHint.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.UnificationHint.3033092106._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn unification_hint_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    crate::env::attributes::ensure_no_args(c, lean_types::init::prelude::Syntax::from_obj(stx))?;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    run_meta(c, |m| {
        crate::meta::unification_hint::add_unification_hint(m, &decl, kind)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// UnificationHint's `unification_hint` attribute's `erase` (`_lam_1`; the attribute's name
/// captured): the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.UnificationHint.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.UnificationHint.3033092106._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn unification_hint_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// UnificationHint's `builtin_initialize registerBuiltinAttribute { name := `unification_hint,
/// … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.UnificationHint.0.Lean.Meta.initFn._@.Lean.Meta.UnificationHint.3033092106._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_unification_hint_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "UnificationHint"],
        &["Lean", "Meta", "initFn"],
        3033092106,
        2,
    );
    let name = crate::core::rt::names::name(&["unification_hint"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "unification hint",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        unification_hint_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        unification_hint_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

/// CoeAttr's `initialize coeExt : SimpleScopedEnvExtension (Name × CoeFnInfo) (NameMap CoeFnInfo)
/// ← registerSimpleScopedEnvExtension { addEntry := fun st (n, i) => st.insert n i, initial :=
/// {} }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CoeAttr.0.Lean.Meta.initFn._@.Lean.Meta.CoeAttr.477343235._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_coe_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::{Prod, ProdApi as _};
    register_simple_scoped_env_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "coeExt"]),
        |st, e| {
            let e = Prod::<lean_obj::Obj, lean_obj::Obj>::from_obj(e);
            slean_rt::containers::tree_map::raw::insert(
                &|a: &lean_obj::Obj, b: &lean_obj::Obj| {
                    slean_rt::containers::name::quick_cmp(
                        lean_types::init::prelude::Name::cast_ref(a),
                        lean_types::init::prelude::Name::cast_ref(b),
                    )
                },
                st,
                e.fst().clone(),
                e.snd().clone(),
            )
        },
        lean_obj::Obj::boxed(1),
        |s| s,
        export_uniform,
    )
}

/// CoeAttr's `coe` attribute's `add` (`_lam_1`; three hoisted constants first): global only, then
/// `registerCoercion decl` at `MetaM.run'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CoeAttr.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.CoeAttr.3842861879._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn coe_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    _x2: lean_obj::Obj,
    decl: lean_obj::Obj,
    _stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    run_meta(c, |m| {
        if kind != lean_types::lean::attributes::AttributeKind::Global as u8 {
            return throw_attr_must_be_global(m, &crate::core::rt::names::name(&["coe"]), kind);
        }
        crate::meta::coe_attr::register_coercion(m, &decl, None)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// CoeAttr's `coe` attribute's `erase` (`_lam_2`; the attribute's name captured): the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CoeAttr.0.Lean.Meta.initFn._lam_2._@.Lean.Meta.CoeAttr.3842861879._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn coe_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// CoeAttr's `builtin_initialize registerBuiltinAttribute { name := `coe, … }`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.CoeAttr.0.Lean.Meta.initFn._@.Lean.Meta.CoeAttr.3842861879._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_coe_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "CoeAttr"],
        &["Lean", "Meta", "initFn"],
        3842861879,
        2,
    );
    let name = crate::core::rt::names::name(&["coe"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "Adds a definition as a coercion",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        coe_attr_add_pap(
            lean_obj::Obj::boxed(0),
            lean_obj::Obj::boxed(1),
            lean_obj::Value::into_obj(lean_obj::Shared::new(name.clone()).into_inner()),
        ),
        coe_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn unification_hint_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_UnificationHint_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_UnificationHint_3033092106____hygCtx___hyg_2____boxed" / 8;
    pap fn unification_hint_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_UnificationHint_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_UnificationHint_3033092106____hygCtx___hyg_2____boxed" / 5;
    pap fn coe_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_CoeAttr_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CoeAttr_3842861879____hygCtx___hyg_2____boxed" / 9;
    pap fn coe_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_CoeAttr_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CoeAttr_3842861879____hygCtx___hyg_2____boxed" / 5;
}

/// `{}` of `Instances`: the empty discrimination tree, instance-name map and erased set.
fn empty_instances() -> lean_types::lean::meta::instances::Instances {
    // The derived default: an empty discrimination tree, instance-name map (`DeclKeyedMap`),
    // erased set and class change log.
    <lean_types::lean::meta::instances::Instances as lean_types::derive::Inhabited>::default_value()
}

/// Instances' `builtin_initialize instanceExtension : SimpleScopedEnvExtension InstanceEntry
/// Instances ← registerSimpleScopedEnvExtensionWithSummaries (build :=
/// InstanceModuleSummary.ofEntries) (addImported := InstanceModuleSummary.addImported) { initial :=
/// {}, addEntry := addInstanceEntry, addImportedEntry := addImportedInstanceEntry, exportEntry? :=
/// …, trackGen := true }`: its `initFn`. An instance exports at every level unless it has no
/// global name or a private one (then at the private level only).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._@.Lean.Meta.Instances.3357444920._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_instance_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::meta::instances::Instances;
    use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescrApi as _;
    let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<
        lean_obj::Obj,
        Instances,
    >(
        crate::core::rt::names::name(&["Lean", "Meta", "instanceExtension"]),
        instance_add_entry_pap().into_obj(),
        empty_instances(),
        instance_finalize_import_pap().into_obj(),
        instance_export_entry_pap().into_obj(),
        true,
        false,
        lean_types::Option::none(),
    )
    .with_add_imported_entry(instance_add_imported_entry_pap().into_obj());
    crate::env::scoped_env_extension::register_simple_scoped_env_extension_with_summaries(
        lean_obj::Value::from_obj(lean_obj::Value::into_obj(descr)),
        instance_summary_of_entries_pap().into_obj(),
        instance_summary_add_imported_pap().into_obj(),
    )
}

/// `instanceExtension`'s `exportEntry?` (`initFn._lam_2`): every level for an instance with a
/// public global name, the private level only otherwise.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_2._@.Lean.Meta.Instances.3357444920._hygCtx._hyg.2",
    boxed
)]
pub fn instance_export_entry(_env: &lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
    let public = InstanceEntry::cast_ref(&e)
        .global_name_q()
        .get()
        .is_some_and(|n| !crate::core::private_name::is_private_name(n));
    let some = lean_types::Option::<lean_obj::Obj>::some(e).into_obj();
    if public {
        OLeanEntries::<lean_obj::Obj>::mk(some.clone(), some.clone(), some)
    } else {
        let none = lean_types::Option::<lean_obj::Obj>::none().into_obj();
        OLeanEntries::<lean_obj::Obj>::mk(none.clone(), none, some)
    }
    .into_obj()
}

/// `instanceExtension`'s `finalizeImport` (the field's default, `id`; `initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Instances.3357444920._hygCtx._hyg.2",
    boxed
)]
pub fn instance_finalize_import(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

lean_obj::import! {
    pap fn instance_add_entry_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_addInstanceEntry" / 2;
    pap fn instance_add_imported_entry_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_addImportedInstanceEntry" / 2;
    pap fn instance_finalize_import_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Instances_3357444920____hygCtx___hyg_2____boxed" / 1;
    pap fn instance_export_entry_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Instances_3357444920____hygCtx___hyg_2____boxed" / 2;
    pap fn instance_summary_of_entries_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_InstanceModuleSummary_ofEntries" / 2;
    pap fn instance_summary_add_imported_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_InstanceModuleSummary_addImported___boxed" / 4;
}

/// Instances' `instance` attribute's `add` (`_lam_2`; two hoisted constants first): the priority
/// from `stx[1]`, then `addInstance declName attrKind prio` at `MetaM.run`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_2._@.Lean.Meta.Instances.1841422150._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn instance_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let prio = crate::env::attributes::get_attr_param_opt_prio(
        c,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(1)),
    )?;
    run_meta(c, |m| {
        crate::meta::instances::add_instance(m, &decl, kind, &prio)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// Instances' `instance` attribute's `erase` (`_lam_1`; the state's `Inhabited` instance
/// captured): `Instances.erase` of `instanceExtension`'s state (an error when the declaration is
/// no instance), written back with `modifyState`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.Instances.1841422150._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn instance_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    _inst: &lean_obj::Obj,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use crate::core::rt::trace::TraceM as _;
    use lean_obj::Value as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let ext = crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION
        .get()
        .clone();
    let env = crate::core::rt::core_m::CoreOps::env(c);
    let s = crate::meta::instances::instances_state(&env);
    if !crate::meta::instances::is_instance_core(&env, &name) {
        let msg = crate::m!(
            "`",
            crate::data::vocab::message_format::of_const_name_port(name, false),
            "` does not have [instance] attribute"
        );
        let r = crate::core::rt::core_m::CoreOps::ref_(c);
        let msg = c.add_message_context(msg)?;
        return Err(lean_types::lean::exception::Exception::error(r, msg));
    }
    let s = crate::meta::instances::instances_erase_core(s, name);
    let f =
        lean_obj::closure::Closure::from_fn_with(vec![s.into_obj()], 1, |caps, _| caps[0].clone());
    crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::env::scoped_env_extension::modify_state(
            lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
                lean_obj::Obj,
                lean_obj::Obj,
                lean_obj::Obj,
            >::from_obj(ext),
            env,
            f.into_obj(),
        )
    });
    Ok(lean_obj::Obj::boxed(0))
}

/// Instances' `builtin_initialize registerBuiltinAttribute { name := `instance, … }`: its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._@.Lean.Meta.Instances.1841422150._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_instance_attr() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Instances"],
        &["Lean", "Meta", "initFn"],
        1841422150,
        2,
    );
    register_builtin_attribute(
        r,
        crate::core::rt::names::name(&["instance"]),
        "type class instance",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        instance_attr_add_pap(lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(1)),
        instance_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(empty_instances()).into_inner(),
        )),
    )
}

/// Instances' `builtin_initialize defaultInstanceExtension : SimplePersistentEnvExtension
/// DefaultInstanceEntry DefaultInstances ← registerSimplePersistentEnvExtension { addEntryFn :=
/// addDefaultInstanceEntry, addImportedFn := fun es => mkStateFromImportedEntries
/// addDefaultInstanceEntry {} es, exportEntriesFnEx? := … }`: its `initFn`. A default instance
/// exports at the exported and server levels only when the exported environment has it.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._@.Lean.Meta.Instances.1412103510._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_default_instance_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, LeanEnvironment, OLeanEntries, OLeanEntriesApi as _,
    };
    use lean_types::lean::meta::instances::{
        DefaultInstanceEntry, DefaultInstanceEntryApi as _, DefaultInstances,
        DefaultInstancesApi as _,
    };
    use lean_types::{ListApi as _, OptionApi as _};
    fn empty() -> DefaultInstances {
        DefaultInstances::mk(
            lean_obj::Obj::boxed(1),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(1)),
        )
    }
    fn add(s: lean_obj::Obj, e: &lean_obj::Obj) -> lean_obj::Obj {
        crate::meta::instances::add_default_instance_entry(
            DefaultInstances::from_obj(s),
            DefaultInstanceEntry::cast_ref(e),
        )
        .into_obj()
    }
    let add_entry_fn = Closure::from_fn_with(vec![], 2, |_, mut args| {
        let e = args.pop().expect("two arguments");
        let s = args.pop().expect("two arguments");
        add(s, &e)
    });
    let add_imported_fn = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let entries = args.pop().expect("one argument");
        LArray::<LArray<lean_obj::Obj>>::cast_ref(&entries)
            .iter()
            .fold(empty().into_obj(), |s, es| {
                es.iter().fold(s, |s, e| add(s, e))
            })
    });
    let to_array_fn = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let es = args.pop().expect("one argument");
        LArray::from_vec(
            lean_types::List::<lean_obj::Obj>::from_obj(es)
                .iter()
                .cloned()
                .collect(),
        )
        .into_obj()
    });
    let export_fn = Closure::from_fn_with(vec![], 3, |_, mut args| {
        let entries = args.pop().expect("three arguments");
        let _state = args.pop();
        let env = LeanEnvironment::from_obj(args.pop().expect("three arguments"));
        let exporting = crate::env::environment::set_exporting(env, true);
        let all: Vec<lean_obj::Obj> = lean_types::List::<lean_obj::Obj>::from_obj(entries)
            .iter()
            .cloned()
            .collect();
        let exported: Vec<lean_obj::Obj> = all
            .iter()
            .filter(|e| {
                crate::env::environment::contains(
                    exporting.clone(),
                    DefaultInstanceEntry::cast_ref(e).instance_name().clone(),
                    false,
                )
            })
            .cloned()
            .collect();
        let exported = LArray::from_vec(exported);
        OLeanEntries::<LArray<lean_obj::Obj>>::mk(exported.clone(), exported, LArray::from_vec(all))
            .into_obj()
    });
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::mk(
        crate::core::rt::names::name(&["Lean", "Meta", "defaultInstanceExtension"]),
        add_entry_fn.into_obj(),
        add_imported_fn.into_obj(),
        to_array_fn.into_obj(),
        lean_types::Option::some(export_fn.into_obj()),
        AsyncMode::main_only(),
        lean_types::Option::none(),
        false,
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &lean_types::init::prelude::Inhabited::mk(empty().into_obj()),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// Instances' `default_instance` attribute's `add` (`_lam_0`; three hoisted constants first): the
/// priority from `stx[1]`, global only, then `addDefaultInstance declName prio` at `MetaM.run`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.Instances.397728026._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn default_instance_attr_add(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    _x1: lean_obj::Obj,
    _x2: lean_obj::Obj,
    decl: lean_obj::Obj,
    stx: &lean_obj::Obj,
    kind: u8,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let prio = crate::env::attributes::get_attr_param_opt_prio(
        c,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(1)),
    )?;
    run_meta(c, |m| {
        if kind != lean_types::lean::attributes::AttributeKind::Global as u8 {
            return throw_attr_must_be_global(
                m,
                &crate::core::rt::names::name(&["default_instance"]),
                kind,
            );
        }
        crate::meta::instances::add_default_instance(m, &decl, prio)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// Instances' `default_instance` attribute's `erase` (`_lam_1`; the attribute's name captured):
/// the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.Instances.397728026._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn default_instance_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// Instances' `builtin_initialize` of the `default_instance` attribute and the `Meta.synthOrder`
/// trace class: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._@.Lean.Meta.Instances.397728026._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_default_instance_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Instances"],
        &["Lean", "Meta", "initFn"],
        397728026,
        2,
    );
    let name = crate::core::rt::names::name(&["default_instance"]);
    register_builtin_attribute(
        r.clone(),
        name.clone(),
        "type class default instance",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        default_instance_attr_add_pap(
            lean_obj::Obj::boxed(0),
            lean_obj::Obj::boxed(1),
            lean_obj::Value::into_obj(lean_obj::Shared::new(name.clone()).into_inner()),
        ),
        default_instance_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.synthOrder")).into_inner(),
        false,
        r,
    )
}

lean_obj::import! {
    pap fn instance_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_Instances_1841422150____hygCtx___hyg_2____boxed" / 8;
    pap fn instance_attr_erase_pap(inst: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Instances_1841422150____hygCtx___hyg_2____boxed" / 5;
    pap fn default_instance_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Instances_397728026____hygCtx___hyg_2____boxed" / 9;
    pap fn default_instance_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Instances_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_Instances_397728026____hygCtx___hyg_2____boxed" / 5;
}

/// RecursorInfo's `recursor` attribute's `getParam` (`_lam_0`): `Attribute.Recursor.getMajorPos
/// stx` at `AttrM`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.RecursorInfo.0.Lean.Meta.initFn._lam_0._@.Lean.Meta.RecursorInfo.3248140585._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn recursor_attr_get_param(
    c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
    stx: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    crate::meta::recursor_info::attribute_recursor_get_major_pos(
        c,
        lean_types::init::prelude::Syntax::cast_ref(&stx),
    )
    .map(lean_obj::Value::into_obj)
}

/// RecursorInfo's `recursor` attribute's `afterSet` (`_lam_1`; a hoisted constant first):
/// `discard <| mkRecursorInfoCore declName (some majorPos) |>.run'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.RecursorInfo.0.Lean.Meta.initFn._lam_1._@.Lean.Meta.RecursorInfo.3248140585._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn recursor_attr_after_set(
    c: &mut lean_types::monad::CoreM<'_>,
    _x0: lean_obj::Obj,
    decl: lean_obj::Obj,
    major_pos: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_obj::Value as _;
    let decl = lean_types::init::prelude::Name::from_obj(decl);
    let major_pos = lean_obj::Nat::from_obj(major_pos)
        .to_small()
        .unwrap_or(usize::MAX);
    run_meta(c, |m| {
        crate::meta::recursor_info::mk_recursor_info_core(m, &decl, Some(major_pos))
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// RecursorInfo's `recursor` attribute's `filterExport` (`_lam_2`, the default; `skipRealize`
/// captured): the declarations the environment has.
#[lean_obj::lean_export(
    "_private.Lean.Meta.RecursorInfo.0.Lean.Meta.initFn._lam_2._@.Lean.Meta.RecursorInfo.3248140585._hygCtx._hyg.2",
    boxed
)]
pub fn recursor_attr_filter_export(
    skip_realize: u8,
    env: lean_obj::Obj,
    n: lean_obj::Obj,
    _param: &lean_obj::Obj,
) -> u8 {
    crate::env::environment::contains(
        lean_obj::Value::from_obj(env),
        lean_types::init::prelude::Name::from_obj(n),
        skip_realize != 0,
    ) as u8
}

/// RecursorInfo's `builtin_initialize recursorAttribute : ParametricAttribute Nat ←
/// registerParametricAttribute { name := `recursor, descr, getParam, afterSet }`: its `initFn`.
/// `getParam`, `afterSet` and `filterExport` end up in the attribute's implementation (in the
/// environment), so they are paps of the exported lambdas (spec 002 FR26).
#[lean_obj::lean_export(
    "_private.Lean.Meta.RecursorInfo.0.Lean.Meta.initFn._@.Lean.Meta.RecursorInfo.3248140585._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_recursor_attribute()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
        ParametricAttributeImpl, ParametricAttributeImplApi as _,
    };
    let core = AttributeImplCore::mk(
        crate::core::rt::names::name(&["Lean", "Meta", "recursorAttribute"]),
        crate::core::rt::names::name(&["recursor"]),
        lean_obj::LString::new(
            "user defined recursor, numerical parameter specifies position of the major premise",
        ),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let imp = ParametricAttributeImpl::<lean_obj::Obj>::mk(
        core,
        recursor_attr_get_param_pap().into_obj(),
        recursor_attr_after_set_pap(lean_obj::Obj::boxed(1)).into_obj(),
        false,
        recursor_attr_filter_export_pap(lean_obj::Obj::boxed(0)).into_obj(),
    );
    crate::env::attributes::register_parametric_attribute(lean_obj::Shared::new(imp).into_inner())
        .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn recursor_attr_get_param_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_RecursorInfo_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_RecursorInfo_3248140585____hygCtx___hyg_2____boxed" / 5;
    pap fn recursor_attr_after_set_pap(x0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_RecursorInfo_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_RecursorInfo_3248140585____hygCtx___hyg_2____boxed" / 6;
    pap fn recursor_attr_filter_export_pap(skip_realize: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_RecursorInfo_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_RecursorInfo_3248140585____hygCtx___hyg_2____boxed" / 4;
}

/// MethodSpecs' `method_specs` attribute's `afterSet` (`_lam_0`, the default `fun _ _ => pure
/// ()`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._lam_0._@.Lean.Meta.MethodSpecs.2656789414._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn method_specs_attr_after_set(
    _c: &mut lean_types::monad::CoreM<'_>,
    _decl: &lean_obj::Obj,
    _param: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    Ok(lean_obj::Obj::boxed(0))
}

/// MethodSpecs' `method_specs` attribute's `filterExport` (`_lam_1`, the default; `skipRealize`
/// captured): the declarations the environment has.
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._lam_1._@.Lean.Meta.MethodSpecs.2656789414._hygCtx._hyg.2",
    boxed
)]
pub fn method_specs_attr_filter_export(
    skip_realize: u8,
    env: lean_obj::Obj,
    n: lean_obj::Obj,
    _param: &lean_obj::Obj,
) -> u8 {
    crate::env::environment::contains(
        lean_obj::Value::from_obj(env),
        lean_obj::Value::from_obj(n),
        skip_realize != 0,
    ) as u8
}

/// Generate method specification theorems for the methods of the given type class instance.
///
/// This expects all (non-proof) methods of the instance to be defined via separate helper functions,
/// which must take the same arguments as the instance itself, in the same order.
///
/// If it is applied to an instance
/// ```
/// instance instClsT : Cls T where op := opImpl
/// ```
/// it produces a theorem `instClsT.op_spec` based on `opImpl.eq_def`, but phrased in terms of the
/// overloaded `Cls.op` operation, and similarly `instClsT.op_spec_<n>` based on the equational theorems
/// `opImpl.eq_<n>`.
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
    lean_src = "Lean/Meta/MethodSpecs.lean:100",
    doc,
    range = "100:0-124:44",
    selection = "115:19-115:34"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.MethodSpecs.0.Lean.initFn._@.Lean.Meta.MethodSpecs.2656789414._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_method_specs_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImplCore, AttributeImplCoreApi as _,
        ParametricAttributeImpl, ParametricAttributeImplApi as _,
    };
    let r = private_name(
        &["Lean", "Meta", "MethodSpecs"],
        &["Lean", "methodSpecsAttr"],
    );
    let core = AttributeImplCore::mk(
        r.clone(),
        crate::core::rt::names::name(&["method_specs"]),
        lean_obj::LString::new("generate method specification theorems"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let filter = method_specs_attr_filter_export_pap(lean_obj::Obj::boxed(0)).into_obj();
    let imp = ParametricAttributeImpl::<lean_obj::Obj>::mk(
        core,
        method_specs_get_param_pap().into_obj(),
        method_specs_attr_after_set_pap().into_obj(),
        false,
        filter.clone(),
    );
    // spec 036 FR4: v4.33 registers it with its own `registerParametricAttribute` (no `...Ext`).

    #[allow(unreachable_code)]
    let ext = crate::env::attributes::register_parametric_attribute_ext(
        lean_obj::Shared::new(r).into_inner(),
        false,
        lean_obj::Shared::new(filter).into_inner(),
        true,
    )?;
    crate::env::attributes::register_parametric_attribute_for_ext(
        lean_obj::Shared::new(imp).into_inner(),
        ext,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn method_specs_get_param_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_getParam___boxed" / 5;
    pap fn method_specs_attr_after_set_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_initFn___lam__0_00___x40_Lean_Meta_MethodSpecs_2656789414____hygCtx___hyg_2____boxed" / 5;
    pap fn method_specs_attr_filter_export_pap(skip_realize: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_MethodSpecs_0__Lean_initFn___lam__1_00___x40_Lean_Meta_MethodSpecs_2656789414____hygCtx___hyg_2____boxed" / 4;
}

crate::static_name! {
    C_CONGR_THM_STARTUP = "congr.thm";
}

/// CongrTheorems' `realizeConst p name do addDecl (← mkThmOrUnsafeDef { name, type, value,
/// levelParams }); trace[congr.thm] "declared `{name}`"; modifyEnv fun env =>
/// congrKindsExt.insert env name congrThm.argKinds` (the realizing closure's values are its fixed
/// Lean arguments).
fn realize_congr_theorem(
    m: &mut crate::meta::basic::MetaM<'_>,
    p: lean_types::init::prelude::Name,
    name: lean_types::init::prelude::Name,
    level_params: lean_types::List<lean_types::init::prelude::Name>,
    thm: lean_types::lean::meta::congr_theorems::CongrTheorem,
) -> CoreR<()> {
    use crate::meta::basic::MetaOps as _;
    use lean_obj::Value as _;
    use lean_types::ListApi as _;
    let realize = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![
            name.clone().into_obj(),
            level_params.into_obj(),
            thm.into_obj(),
        ],
        0,
        move |m, caps, _| {
            use lean_types::lean::declaration::{
                ConstantVal, ConstantValApi as _, TheoremVal, TheoremValApi as _,
            };
            use lean_types::lean::meta::congr_theorems::{CongrTheorem, CongrTheoremApi as _};
            let name = lean_types::init::prelude::Name::from_obj(caps[0].clone());
            let level_params = lean_types::List::from_obj(caps[1].clone());
            let thm = CongrTheorem::from_obj(caps[2].clone());
            let val = TheoremVal::mk(
                ConstantVal::mk(name.clone(), level_params, thm.r#type().clone()),
                thm.proof().clone(),
                lean_types::List::cons(name.clone(), lean_types::List::nil()),
            );
            let decl = crate::meta::eqns::mk_thm_or_unsafe_def(&m.env(), val);
            crate::env::add_decl::add_decl(m.inner_mut(), decl, false)
                .map_err(lean_obj::Value::into_obj)?;
            if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_CONGR_THM_STARTUP.get())
            {
                let msg = crate::m!("declared `", crate::core::rt::message::of_name(&name), "`");
                crate::core::rt::trace::add_trace(m, C_CONGR_THM_STARTUP.get(), msg)
                    .map_err(lean_obj::Value::into_obj)?;
            }
            let kinds = thm.arg_kinds().clone();
            crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::typed::map_ext_insert(
                    crate::lean_globals::lean::meta::congr_theorems::CONGR_KINDS_EXT
                        .get()
                        .clone(),
                    env,
                    name,
                    kinds,
                    false,
                )
            });
            Ok(lean_obj::Obj::boxed(0))
        },
    );
    crate::meta::realize::realize_const(m, p, name, realize.into_obj())
}

/// CongrTheorems' action: `.str p s` of a declaration `p`. `hcongr_<n>` realizes
/// `mkHCongrWithArity f n`'s theorem and `congr_simp` `mkCongrSimpCore? f info kinds`'s (`f` the
/// constant at its level parameters), each recording its argument kinds; any failure gives false
/// (`try MetaM.run' … catch _ => return false`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.initFn._@.Lean.Meta.CongrTheorems.4172217453._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_congr_theorems_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    #[allow(unused_imports)]
    use crate::core::rt::views::*;
    register_reserved_name_action(|c, name| {
        let Some((p, s)) = str_parts(&name) else {
            return Ok(false);
        };
        let env = crate::core::rt::core_m::CoreOps::env(c);
        if !crate::env::environment::contains(env, p.clone(), false) {
            return Ok(false);
        }
        let hcongr = crate::meta::congr_theorems::is_hcongr_reserved_name_suffix(s);
        if !hcongr && s != "congr_simp" {
            return Ok(false);
        }
        lean_obj::except::try_catch(
            c,
            |c| {
                run_meta(c, |m| {
                    let info = crate::core::rt::monad_env::get_const_info(m, p.clone())?;
                    let lps = crate::data::vocab::declaration::level_params(&info);
                    let us = lps
                        .iter()
                        .map(|n| lean_types::lean::level::Level::param(n.clone()))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .rev()
                        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
                    let f = lean_types::lean::expr::Expr::r#const(p.clone(), us);
                    let thm = if hcongr {
                        // `(s.drop 7).toNat!`
                        let num_args = s[7..].parse::<usize>().unwrap_or(0);
                        crate::meta::congr_theorems::mk_hcongr_with_arity(m, &f, num_args)?
                    } else {
                        let info = crate::meta::fun_info::get_fun_info(m, &f, None)?;
                        let kinds =
                            crate::meta::congr_theorems::get_congr_simp_kinds(m, &f, &info)?;
                        let Some(thm) = crate::meta::congr_theorems::mk_congr_simp_core_q(
                            m, &f, &info, &kinds, true,
                        )?
                        else {
                            return Ok(false);
                        };
                        thm
                    };
                    realize_congr_theorem(m, p.clone(), name.clone(), lps, thm)?;
                    Ok(true)
                })
            },
            |_, _| Ok(false),
        )
    })
}

/// Lean.Meta.Instances's attribute `initFn`'s doc string (`@[builtin_doc]`, the `_regBuiltin….docString_1`
/// entry): `addBuiltinDocString` on the `initFn`'s name (spec 002 FR24).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Instances.0.Lean.Meta.initFn._regBuiltin._private.Lean.Meta.Instances.0.Lean.Meta.initFn.docString_1._@.Lean.Meta.Instances.1841422150._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_instance_attr_doc() -> Result<(), lean_types::init::system::io_error::Error> {
    let n = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Instances"],
        &["Lean", "Meta", "initFn"],
        1841422150,
        2,
    );
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        lean_obj::Shared::new(n).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(DOC_INIT_FN_INSTANCE_ATTR_DOC)).into_inner(),
    )
    .map(drop)
}

const DOC_INIT_FN_INSTANCE_ATTR_DOC: &str = "Registers type class instances.\n\nThe `instance` command, which expands to `@[instance] def`, is usually preferred over using this\nattribute directly. However it might sometimes still be necessary to use this attribute directly,\nin particular for `opaque` instances.\n\nTo assign priorities to instances, `@[instance prio]` can be used (where `prio` is a priority).\nThis corresponds to the `instance (priority := prio)` notation.";

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_insttoformatname_lean_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToFormatName__lean___lam__0" / 1;
        pap fn p_l_lean_meta_insttoformatunificationhints_lam_0_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_instToFormatUnificationHints___lam__0" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instToFormatUnificationHints", module = "Lean.Meta.UnificationHint")] pub c_l_lean_meta_insttoformatunificationhints "Lean.Meta.instToFormatUnificationHints" = {
        let v990_x_1 = obj(p_l_lean_insttoformatname_lean_lam_0_0());
        obj(p_l_lean_meta_insttoformatunificationhints_lam_0_1(v990_x_1.clone()))
    } }
}
