//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Constructions.BRecOn Lean.Meta.Constructions.CasesOn
//! Lean.Meta.Constructions.NoConfusion Lean.Meta.IndPredBelow Lean.Meta.Match.MatchEqs
//! Lean.Meta.SizeOf

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "BRecOn"];
    namespace ["Lean"];
    init_fn_meta_mk_b_rec_on = 2304625798: "Meta.mkBRecOn", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "CasesOn"];
    namespace ["Lean"];
    init_fn_meta_mk_cases_on = 989523109: "Meta.mkCasesOn", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "NoConfusion"];
    namespace ["Lean"];
    init_fn_meta_mk_no_confusion = 1240126624: "Meta.mkNoConfusion", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Match", "MatchEqs"];
    namespace ["Lean", "Meta", "Match"];
    init_fn_meta_match_match_eqs = 3248161880: "Meta.Match.matchEqs", false;
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.IndPredBelow): its `initFn`.
pub fn init_fn_meta_ind_pred_below()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "IndPredBelow"],
        &["Lean", "Meta", "IndPredBelow", "initFn"],
        3441964792,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.IndPredBelow")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.IndPredBelow.match"))
            .into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 5 `registerTraceClass`es (Lean.Meta.SizeOf): its `initFn`.
pub fn init_fn_meta_size_of() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "SizeOf"],
        &["Lean", "Meta", "initFn"],
        726572898,
        2,
    );
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.sizeOf")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.sizeOf.minor")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.sizeOf.minor.step"))
            .into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.sizeOf.aux")).into_inner(),
        false,
        r.clone(),
    )?;
    slean_data::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_data::data::options::name("Meta.sizeOf.loop")).into_inner(),
        false,
        r.clone(),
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

/// `builtin_initialize matchEqnsExt : EnvExtension MatchEqnsExtState ← registerEnvExtension
/// (pure {}) (asyncMode := .local) (logWrites := true)` (Lean.Meta.Match.MatchEqsExt): its
/// `initFn`.
pub fn init_fn_match_eqns_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::meta::r#match::match_eqs_ext::{
        MatchEqnsExtState, MatchEqnsExtStateApi as _,
    };
    let initial = MatchEqnsExtState::mk(empty_phash_map(), empty_phash_map());
    register_pure_env_extension(
        lean_obj::Value::into_obj(initial),
        slean_core::rt::names::name(&["Lean", "Meta", "Match", "matchEqnsExt"]),
        AsyncMode::local(),
        true,
    )
}

const SPARSE_CASES_ON: &[&str] = &["Lean", "Meta", "Constructions", "SparseCasesOn"];

/// `builtin_initialize sparseCasesOnCacheExt : EnvExtension (PHashMap SparseCasesOnKey Name) ←
/// registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)`
/// (Lean.Meta.Constructions.SparseCasesOn, a private declaration): its `initFn`.
pub fn init_fn_sparse_cases_on_cache_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    register_pure_env_extension(
        empty_phash_map(),
        private_name(SPARSE_CASES_ON, &["Lean", "Meta", "sparseCasesOnCacheExt"]),
        AsyncMode::local(),
        true,
    )
}

/// `sparseCasesOnInfoExt`'s `exportEntriesFn` (its `_lam_1`): every entry privately, the
/// declarations with an exposed body at the exported and server levels.
fn sparse_cases_on_info_export(env: lean_obj::Obj, s: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{LeanEnvironment, OLeanEntries, OLeanEntriesApi as _};
    use lean_types::{Prod, ProdApi as _};
    let env = LeanEnvironment::from_obj(env);
    let pairs: Vec<(lean_obj::Obj, lean_obj::Obj)> =
        lean_containers::tree_map::raw::foldl(s, Vec::new(), |mut acc, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        });
    let exported: Vec<lean_obj::Obj> = pairs
        .iter()
        .filter(|(n, _)| {
            lean_calls::lean::environment::has_exposed_body(
                env.clone(),
                lean_types::init::prelude::Name::cast_ref(n).clone(),
            )
        })
        .map(|(n, v)| Prod::<lean_obj::Obj, lean_obj::Obj>::new(n.clone(), v.clone()).into_obj())
        .collect();
    let all: Vec<lean_obj::Obj> = pairs
        .into_iter()
        .map(|(n, v)| Prod::<lean_obj::Obj, lean_obj::Obj>::new(n, v).into_obj())
        .collect();
    let exported = lean_obj::LArray::from_iter(exported);
    OLeanEntries::<lean_obj::LArray<lean_obj::Obj>>::mk(
        exported.clone(),
        exported,
        lean_obj::LArray::from_iter(all),
    )
    .into_obj()
}

/// `builtin_initialize sparseCasesOnInfoExt : MapDeclarationExtension SparseCasesOnInfo ←
/// mkMapDeclarationExtension (exportEntriesFn := …)` (Lean.Meta.Constructions.SparseCasesOn, a
/// private declaration): its `initFn`.
pub fn init_fn_sparse_cases_on_info_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_map_declaration_extension(
        private_name(SPARSE_CASES_ON, &["Lean", "Meta", "sparseCasesOnInfoExt"]),
        sparse_cases_on_info_export,
    )
}

/// `builtin_initialize matcherLikeExt : TagDeclarationExtension ← mkTagDeclarationExtension
/// (asyncMode := .sync)` (Lean.Meta.Match.MatcherInfo): its `initFn`.
pub fn init_fn_matcher_like_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        slean_core::rt::names::name(&["Lean", "Meta", "matcherLikeExt"]),
        AsyncMode::sync(),
    )
}

// ---- Reserved-name predicates: the environment's extension state holds them, so each is an
// exported function (its `initFn` lambda's entry, or a declaration's) and the registration a pap
// of its symbol, never a Rust closure (an external object would keep the heap image from saving).

/// `registerReservedNamePredicate p` for a predicate closure over an exported entry.
fn register_reserved_name_predicate(
    p: lean_obj::closure::Closure,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::resolve_name::register_reserved_name_predicate(
        lean_obj::Shared::new(lean_obj::Value::into_obj(p)).into_inner(),
    )
}

/// MatchEqs' first predicate (`_lam_0`): `(isMatchEqName? · · |>.isSome)`.
pub fn match_eqs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    use lean_types::OptionApi as _;
    crate::match_::match_eqs::private_entries::is_match_eq_name_q(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(n),
    )
    .get()
    .is_some() as u8
}

/// MatchEqs' second predicate (`_lam_0`): `(isMatchCongrEqName? · · |>.isSome)`.
pub fn match_congr_eqs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    use lean_types::OptionApi as _;
    crate::match_::match_eqs::private_entries::is_match_congr_eq_name_q(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(n),
    )
    .get()
    .is_some() as u8
}

/// MatchEqs' `builtin_initialize registerReservedNamePredicate (isMatchEqName? · · |>.isSome)`:
/// its `initFn`.
pub fn init_fn_match_eqs_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(match_eqs_predicate_pap())
}

/// MatchEqs' `builtin_initialize registerReservedNamePredicate (isMatchCongrEqName? · ·
/// |>.isSome)`: its `initFn`.
pub fn init_fn_match_congr_eqs_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(match_congr_eqs_predicate_pap())
}

/// SparseCasesOnEq's `builtin_initialize registerReservedNamePredicate isName` (its private
/// `isName`, an entry): its `initFn`.
pub fn init_fn_sparse_cases_on_eq_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_predicate(sparse_cases_on_eq_is_name_pap())
}

lean_obj::import! {
    pap fn match_eqs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchEqs_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqs_1597551399____hygCtx___hyg_2____boxed" / 2;
    pap fn match_congr_eqs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchEqs_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqs_136844199____hygCtx___hyg_2____boxed" / 2;
    pap fn sparse_cases_on_eq_is_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Constructions_SparseCasesOnEq_0__Lean_Meta_isName___boxed" / 2;
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

type CoreR<T> = Result<T, lean_types::lean::exception::Exception>;

/// `registerReservedNameAction act` (`act : Name → CoreM Bool`).
#[allow(dead_code)]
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
#[allow(dead_code)]
fn run_meta<T>(
    c: &mut lean_types::monad::CoreM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> CoreR<T>,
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

/// MatchEqs' first action: a match equation name's equations generated
/// (`getEquationsForImpl`).
pub fn init_fn_match_eqs_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        use lean_types::OptionApi as _;
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let Some(p) = crate::match_::match_eqs::private_entries::is_match_eq_name_q(env, name)
            .get()
            .cloned()
        else {
            return Ok(false);
        };
        run_meta(c, |m| {
            crate::match_::match_eqs::get_equations_for_impl(m, &p)
        })?;
        Ok(true)
    })
}

/// MatchEqs' second action: a match congruence equation name's equations generated
/// (`genMatchCongrEqnsImpl`).
pub fn init_fn_match_congr_eqs_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        use lean_types::OptionApi as _;
        let env = slean_core::rt::core_m::CoreOps::env(c);
        let Some(p) =
            crate::match_::match_eqs::private_entries::is_match_congr_eq_name_q(env, name)
                .get()
                .cloned()
        else {
            return Ok(false);
        };
        run_meta(c, |m| {
            crate::match_::match_eqs::gen_match_congr_eqns_impl(m, &p)
        })?;
        Ok(true)
    })
}

/// SparseCasesOnEq's action: its equation realized for the sparse `casesOn` the name extends
/// (`assert! name = name'`).
pub fn init_fn_sparse_cases_on_eq_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        let env = slean_core::rt::core_m::CoreOps::env(c);
        if !crate::constructions::sparse_cases_on_eq::exports::is_name(env, name.clone()) {
            return Ok(false);
        }
        let prefix = lean_calls::lean::data::name::get_prefix(&name);
        let name2 = run_meta(c, |m| {
            crate::constructions::sparse_cases_on_eq::get_sparse_cases_on_eq(m, &prefix)
        })?;
        if !lean_calls::init::prelude::name_beq(&name, &name2) {
            let inst = lean_types::init::prelude::Inhabited::<lean_obj::Obj>::from_obj(
                lean_obj::Obj::boxed(0),
            );
            let _: lean_obj::Obj = lean_calls::init::prelude::panic_core(
                &inst,
                lean_obj::LString::new(
                    "PANIC at Lean.Meta.initFn Lean.Meta.Constructions.SparseCasesOnEq:97:4: assertion violation: name = name'\n    ",
                ),
            );
        }
        Ok(true)
    })
}
