//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Constructions.BRecOn Lean.Meta.Constructions.CasesOn
//! Lean.Meta.Constructions.NoConfusion Lean.Meta.IndPredBelow Lean.Meta.Match.MatchEqs
//! Lean.Meta.SizeOf

#[allow(unused_imports)]
use slean_meta::startup::*;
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

/// MatchPatternAttr's `match_pattern` tag attribute's `validate` (`_lam_0`): at the export
/// level a public declaration has, the declaration must be a definition.
pub fn match_pattern_attr_validate(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use lean_types::lean::exception::ExceptionApi as _;
    use slean_core::rt::core_m::CoreOps as _;
    use slean_core::rt::trace::TraceM as _;
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let is_exporting = !lean_calls::lean::private_name::is_private_name(&name);
    let env = c.env();
    let old = {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        env.is_exporting()
    };
    let switch = {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        lean_calls::lean::environment::header(&env).is_module()
    } && old != is_exporting;
    if switch {
        c.modify_env(|env| lean_calls::lean::environment::set_exporting(env, is_exporting));
    }
    let r = (|| -> CoreR<lean_obj::Obj> {
        let info = slean_core::rt::monad_env::get_const_info(c, name.clone())?;
        if !lean_calls::lean::declaration::is_definition(&info) {
            let msg = slean_core::m!(
                "invalid `@[match_pattern]` attribute, `",
                lean_calls::lean::message::of_const_name(name.clone(), false),
                "` is not an exposed definition"
            );
            let r = c.ref_();
            let msg = c.add_message_context(msg)?;
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
        Ok(lean_obj::Obj::boxed(0))
    })();
    if switch {
        c.modify_env(|env| lean_calls::lean::environment::set_exporting(env, old));
    }
    r
}

/// MatchPatternAttr's `builtin_initialize matchPatternAttr : TagAttribute ← registerTagAttribute
/// (logWrites := true) `match_pattern … (validate := …)`: its `initFn`.
pub fn init_fn_match_pattern_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    lean_calls::lean::attributes::register_tag_attribute(
        lean_obj::Shared::new(slean_core::rt::names::name(&["match_pattern"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "mark that a definition can be used in a pattern (remark: the dependent pattern matching compiler will unfold the definition)",
        ))
        .into_inner(),
        lean_obj::Shared::new(lean_obj::Value::into_obj(match_pattern_attr_validate_pap()))
            .into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&["Lean", "matchPatternAttr"]))
            .into_inner(),
        0,
        AsyncMode::main_only(),
        true,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn match_pattern_attr_validate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchPatternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Match_MatchPatternAttr_2799799417____hygCtx___hyg_2____boxed" / 4;
}
