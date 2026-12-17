//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Constructions.BRecOn Lean.Meta.Constructions.CasesOn
//! Lean.Meta.Constructions.NoConfusion Lean.Meta.IndPredBelow Lean.Meta.Match
//! Lean.Meta.Match.MatchEqs Lean.Meta.SizeOf

#[allow(unused_imports)]
use crate::meta::startup::*;
crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "BRecOn"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.BRecOn.0.Lean.initFn._@.Lean.Meta.Constructions.BRecOn.2304625798._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_mk_b_rec_on = 2304625798: "Meta.mkBRecOn", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "CasesOn"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CasesOn.0.Lean.initFn._@.Lean.Meta.Constructions.CasesOn.989523109._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_mk_cases_on = 989523109: "Meta.mkCasesOn", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "NoConfusion"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.initFn._@.Lean.Meta.Constructions.NoConfusion.1240126624._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_mk_no_confusion = 1240126624: "Meta.mkNoConfusion", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Match", "MatchEqs"];
    namespace ["Lean", "Meta", "Match"];
    #[lean_obj::lean_export("_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqs.3248161880._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_match_match_eqs = 3248161880: "Meta.Match.matchEqs", false;
}

/// `builtin_initialize` of 2 `registerTraceClass`es (Lean.Meta.IndPredBelow): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.IndPredBelow.0.Lean.Meta.IndPredBelow.initFn._@.Lean.Meta.IndPredBelow.3441964792._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_ind_pred_below()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "IndPredBelow"],
        &["Lean", "Meta", "IndPredBelow", "initFn"],
        3441964792,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.IndPredBelow")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.IndPredBelow.match"))
            .into_inner(),
        false,
        r.clone(),
    )
}

/// `builtin_initialize` of 5 `registerTraceClass`es (Lean.Meta.SizeOf): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.SizeOf.0.Lean.Meta.initFn._@.Lean.Meta.SizeOf.726572898._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_meta_size_of() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "SizeOf"],
        &["Lean", "Meta", "initFn"],
        726572898,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.sizeOf")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.sizeOf.minor")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.sizeOf.minor.step"))
            .into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.sizeOf.aux")).into_inner(),
        false,
        r.clone(),
    )?;
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::data::data::options::name("Meta.sizeOf.loop")).into_inner(),
        false,
        r.clone(),
    )
}

// ---- Extensions (their descriptors and initial states are global, so built `Shared`) ----

/// `builtin_initialize matchEqnsExt : EnvExtension MatchEqnsExtState ← registerEnvExtension
/// (pure {}) (asyncMode := .local) (logWrites := true)` (Lean.Meta.Match.MatchEqsExt): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqsExt.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqsExt.3224184366._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_match_eqns_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean::meta::r#match::match_eqs_ext::{
        MatchEqnsExtState, MatchEqnsExtStateApi as _,
    };
    let initial = MatchEqnsExtState::mk(empty_phash_map(), empty_phash_map());
    register_pure_env_extension(
        lean_obj::Value::into_obj(initial),
        crate::core::rt::names::name(&["Lean", "Meta", "Match", "matchEqnsExt"]),
        AsyncMode::local(),
        true,
    )
}

const SPARSE_CASES_ON: &[&str] = &["Lean", "Meta", "Constructions", "SparseCasesOn"];

/// `builtin_initialize sparseCasesOnCacheExt : EnvExtension (PHashMap SparseCasesOnKey Name) ←
/// registerEnvExtension (pure {}) (asyncMode := .local) (logWrites := true)`
/// (Lean.Meta.Constructions.SparseCasesOn, a private declaration): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.initFn._@.Lean.Meta.Constructions.SparseCasesOn.2982463813._hygCtx._hyg.2",
    io,
    boxed
)]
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
            crate::env::environment::has_exposed_body(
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.initFn._@.Lean.Meta.Constructions.SparseCasesOn.1625393638._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sparse_cases_on_info_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    mk_map_declaration_extension(
        private_name(SPARSE_CASES_ON, &["Lean", "Meta", "sparseCasesOnInfoExt"]),
        sparse_cases_on_info_export,
    )
}

/// `builtin_initialize matcherLikeExt : TagDeclarationExtension ← mkTagDeclarationExtension
/// (asyncMode := .sync)` (Lean.Meta.Match.MatcherInfo): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatcherInfo.0.Lean.Meta.initFn._@.Lean.Meta.Match.MatcherInfo.3189009982._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_matcher_like_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    mk_tag_declaration_extension(
        crate::core::rt::names::name(&["Lean", "Meta", "matcherLikeExt"]),
        AsyncMode::sync(),
    )
}

// ---- Reserved-name predicates: the environment's extension state holds them, so each is an
// exported function (its `initFn` lambda's entry, or a declaration's) and the registration a pap
// of its symbol, never a Rust closure (an external object would keep the heap image from saving).

/// MatchEqs' first predicate (`_lam_0`): `(isMatchEqName? · · |>.isSome)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._lam_0._@.Lean.Meta.Match.MatchEqs.1597551399._hygCtx._hyg.2",
    boxed
)]
pub fn match_eqs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    use lean_types::OptionApi as _;
    crate::meta_match::match_::match_eqs::private_entries::is_match_eq_name_q(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(n),
    )
    .get()
    .is_some() as u8
}

/// MatchEqs' second predicate (`_lam_0`): `(isMatchCongrEqName? · · |>.isSome)`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._lam_0._@.Lean.Meta.Match.MatchEqs.136844199._hygCtx._hyg.2",
    boxed
)]
pub fn match_congr_eqs_reserved_name_predicate(env: lean_obj::Obj, n: lean_obj::Obj) -> u8 {
    use lean_types::OptionApi as _;
    crate::meta_match::match_::match_eqs::private_entries::is_match_congr_eq_name_q(
        lean_types::lean::environment::LeanEnvironment::from_obj(env),
        lean_types::init::prelude::Name::from_obj(n),
    )
    .get()
    .is_some() as u8
}

/// [`match_eqs_reserved_name_predicate`] over borrowed arguments:
/// `isMatchEqName?`'s first test (`.str p s` with an equation suffix or `splitter`) read in place,
/// the whole function only for a name that passes it.
fn match_eqs_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    use lean_types::OptionApi as _;
    match str_parts(n) {
        Some((_, s)) if crate::meta::eqns::is_eqn_reserved_name_suffix(s) || s == "splitter" => {
            crate::meta_match::match_::match_eqs::private_entries::is_match_eq_name_q(
                env.clone(),
                n.clone(),
            )
            .get()
            .is_some()
        }
        _ => false,
    }
}

/// [`match_congr_eqs_reserved_name_predicate`] over borrowed arguments: `isMatchCongrEqName?`'s
/// first test (`.str p s` with a `congr_eq_<n>` suffix) read in place, the whole function only for
/// a name that passes it.
fn match_congr_eqs_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    use lean_types::OptionApi as _;
    match str_parts(n) {
        Some((_, s)) if crate::meta_match::match_::basic::is_congr_eqn_reserved_name_suffix(s) => {
            crate::meta_match::match_::match_eqs::private_entries::is_match_congr_eq_name_q(
                env.clone(),
                n.clone(),
            )
            .get()
            .is_some()
        }
        _ => false,
    }
}

/// SparseCasesOnEq's `isName` over borrowed arguments:
/// `.str p "else_eq"` with sparse `casesOn` information for `p`.
fn sparse_cases_on_eq_reserved_name_predicate_ref(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &lean_types::init::prelude::Name,
) -> bool {
    match str_parts(n) {
        Some((p, "else_eq")) => {
            crate::meta_match::constructions::sparse_cases_on::get_sparse_cases_on_info_core(env, p)
                .is_some()
        }
        _ => false,
    }
}

// Up to v4.36: v4.37 passes an `isCandidate` filter to `registerReservedNamePredicate` and these
// initFns are held there (their `_lam_0` is now that filter).

/// MatchEqs' `builtin_initialize registerReservedNamePredicate (isMatchEqName? · · |>.isSome)`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqs.1597551399._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_match_eqs_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(match_eqs_predicate_pap())
}

/// MatchEqs' `builtin_initialize registerReservedNamePredicate (isMatchCongrEqName? · ·
/// |>.isSome)`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqs.136844199._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_match_congr_eqs_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(match_congr_eqs_predicate_pap())
}

/// SparseCasesOnEq's `builtin_initialize registerReservedNamePredicate isName` (its private
/// `isName`, an entry): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.SparseCasesOnEq.0.Lean.Meta.initFn._@.Lean.Meta.Constructions.SparseCasesOnEq.3147303576._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_sparse_cases_on_eq_reserved_name_predicate()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_builtin_reserved_name_predicate(sparse_cases_on_eq_is_name_pap())
}

lean_obj::import! {
    pap fn match_eqs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchEqs_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqs_1597551399____hygCtx___hyg_2____boxed" / 2;
    pap fn match_congr_eqs_predicate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchEqs_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_MatchEqs_136844199____hygCtx___hyg_2____boxed" / 2;
}

lean_obj::import! {
    pap fn sparse_cases_on_eq_is_name_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Constructions_SparseCasesOnEq_0__Lean_Meta_isName___boxed" / 2;
}

// ---- Reserved-name actions: they live in a global ref (outside the environment), so they are
// Rust closures, built `Shared`.

/// MatchEqs' first action: a match equation name's equations generated
/// (`getEquationsForImpl`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqs.3170112230._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_match_eqs_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        use lean_types::OptionApi as _;
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let Some(p) =
            crate::meta_match::match_::match_eqs::private_entries::is_match_eq_name_q(env, name)
                .get()
                .cloned()
        else {
            return Ok(false);
        };
        run_meta(c, |m| {
            crate::meta_match::match_::match_eqs::get_equations_for_impl(m, &p)
        })?;
        Ok(true)
    })
}

/// MatchEqs' second action: a match congruence equation name's equations generated
/// (`genMatchCongrEqnsImpl`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchEqs.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.MatchEqs.2767730534._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_match_congr_eqs_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        use lean_types::OptionApi as _;
        let env = crate::core::rt::core_m::CoreOps::env(c);
        let Some(p) =
            crate::meta_match::match_::match_eqs::private_entries::is_match_congr_eq_name_q(
                env, name,
            )
            .get()
            .cloned()
        else {
            return Ok(false);
        };
        run_meta(c, |m| {
            crate::meta_match::match_::match_eqs::gen_match_congr_eqns_impl(m, &p)
        })?;
        Ok(true)
    })
}

/// SparseCasesOnEq's action: its equation realized for the sparse `casesOn` the name extends
/// (`assert! name = name'`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.SparseCasesOnEq.0.Lean.Meta.initFn._@.Lean.Meta.Constructions.SparseCasesOnEq.1213293720._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_sparse_cases_on_eq_reserved_name_action()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    register_reserved_name_action(|c, name| {
        let env = crate::core::rt::core_m::CoreOps::env(c);
        if !crate::meta_match::constructions::sparse_cases_on_eq::exports::is_name(
            env,
            name.clone(),
        ) {
            return Ok(false);
        }
        let prefix = crate::data::data::name::get_prefix(&name);
        let name2 = run_meta(c, |m| {
            crate::meta_match::constructions::sparse_cases_on_eq::get_sparse_cases_on_eq(m, &prefix)
        })?;
        if !lean_types::externs::init::prelude::name_beq(&name, &name2) {
            let inst = lean_types::init::prelude::Inhabited::<lean_obj::Obj>::from_obj(
                lean_obj::Obj::boxed(0),
            );
            let _: lean_obj::Obj = lean_types::externs::init::prelude::panic_core(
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchPatternAttr.0.Lean.initFn._lam_0._@.Lean.Meta.Match.MatchPatternAttr.2799799417._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn match_pattern_attr_validate(
    c: &mut lean_types::monad::CoreM<'_>,
    decl: lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::exception::ExceptionApi as _;
    let name = lean_types::init::prelude::Name::from_obj(decl);
    let is_exporting = !crate::core::private_name::is_private_name(&name);
    let env = c.env();
    let old = {
        use lean_types::lean::environment::LeanEnvironmentApi as _;
        env.is_exporting()
    };
    let switch = {
        use lean_types::lean::environment::EnvironmentHeaderApi as _;
        crate::env::environment::header(&env).is_module()
    } && old != is_exporting;
    if switch {
        c.modify_env(|env| crate::env::environment::set_exporting(env, is_exporting));
    }
    let r = (|| -> CoreR<lean_obj::Obj> {
        let info = crate::core::rt::monad_env::get_const_info(c, name.clone())?;
        if !crate::data::vocab::declaration::is_definition(&info) {
            let msg = crate::m!(
                "invalid `@[match_pattern]` attribute, `",
                crate::data::vocab::message_format::of_const_name_port(name.clone(), false),
                "` is not an exposed definition"
            );
            let r = c.ref_();
            let msg = c.add_message_context(msg)?;
            return Err(lean_types::lean::exception::Exception::error(r, msg));
        }
        Ok(lean_obj::Obj::boxed(0))
    })();
    if switch {
        c.modify_env(|env| crate::env::environment::set_exporting(env, old));
    }
    r
}

/// Instructs the pattern matcher to unfold occurrences of this definition.
///
/// By default, only constructors and literals can be used for pattern matching. Using
/// `@[match_pattern]` allows using other definitions, as long as they eventually reduce to
/// constructors and literals.
///
/// Example:
/// ```
/// @[match_pattern]
/// def yellowString : String := "yellow"
///
/// def isYellow (color : String) : Bool :=
///   match color with
///   | yellowString => true
///   | _ => false
/// ```
#[lean_obj::builtin_doc(
    decl = "Lean.matchPatternAttr",
    lean_src = "Lean/Meta/Match/MatchPatternAttr.lean:15",
    doc,
    range = "15:0-40:116",
    selection = "34:19-34:35"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatchPatternAttr.0.Lean.initFn._@.Lean.Meta.Match.MatchPatternAttr.2799799417._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_match_pattern_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    crate::env::attributes::register_tag_attribute(
        lean_obj::Shared::new(crate::core::rt::names::name(&["match_pattern"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(
            "mark that a definition can be used in a pattern (remark: the dependent pattern matching compiler will unfold the definition)",
        ))
        .into_inner(),
        lean_obj::Shared::new(lean_obj::Value::into_obj(match_pattern_attr_validate_pap()))
            .into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&["Lean", "matchPatternAttr"]))
            .into_inner(),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        AsyncMode::main_only(),
        true,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn match_pattern_attr_validate_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_MatchPatternAttr_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Match_MatchPatternAttr_2799799417____hygCtx___hyg_2____boxed" / 4;
}

/// `Extension.State.addEntry s e`: `{ map := s.map.insert e.name e.info }` (the state is its
/// `SMap`).
fn matcher_ext_add_entry(s: lean_obj::Obj, e: &lean_obj::Obj) -> lean_obj::Obj {
    use lean_containers::SMapExt as _;
    use lean_obj::Value as _;
    use lean_types::lean::meta::r#match::matcher_info::{Entry, EntryApi as _};
    let e = Entry::cast_ref(e);
    lean_types::lean::data::s_map::SMap::<lean_types::init::prelude::Name, lean_obj::Obj>::from_obj(
        s,
    )
    .insert(e.name().clone(), e.info().clone().into_obj())
    .into_obj()
}

/// MatcherInfo's `builtin_initialize extension : SimplePersistentEnvExtension Entry State ←
/// registerSimplePersistentEnvExtension { addEntryFn := State.addEntry, addImportedFn := fun es =>
/// (mkStateFromImportedEntries State.addEntry {} es).switch, asyncMode := .async .mainEnv,
/// logWrites := true, exportEntriesFnEx? := … }`: its `initFn`. A private matcher's info exports
/// at the private level only.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.MatcherInfo.0.Lean.Meta.Match.Extension.initFn._@.Lean.Meta.Match.MatcherInfo.367541193._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_matcher_extension()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_containers::SMapExt as _;
    use lean_obj::closure::Closure;
    use lean_obj::{LArray, Value as _};
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
    use lean_types::lean::environment::{
        AsyncBranch, AsyncMode, AsyncModeApi as _, LeanEnvironment, OLeanEntries,
        OLeanEntriesApi as _,
    };
    use lean_types::lean::meta::r#match::matcher_info::{Entry, EntryApi as _};
    use lean_types::{ListApi as _, OptionApi as _};
    type S = lean_types::lean::data::s_map::SMap<lean_types::init::prelude::Name, lean_obj::Obj>;
    let add_entry_fn = Closure::from_fn_with(vec![], 2, |_, mut args| {
        let e = args.pop().expect("two arguments");
        let s = args.pop().expect("two arguments");
        matcher_ext_add_entry(s, &e)
    });
    let add_imported_fn = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let entries = args.pop().expect("one argument");
        let s = LArray::<LArray<lean_obj::Obj>>::cast_ref(&entries)
            .iter()
            .fold(S::empty().into_obj(), |s, es| {
                es.iter().fold(s, |s, e| matcher_ext_add_entry(s, e))
            });
        S::from_obj(s).switch().into_obj()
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
                    Entry::cast_ref(e).name().clone(),
                    false,
                )
            })
            .cloned()
            .collect();
        let exported = LArray::from_vec(exported);
        OLeanEntries::<LArray<lean_obj::Obj>>::mk(exported.clone(), exported, LArray::from_vec(all))
            .into_obj()
    });
    let descr = lean_types::compat::simple_persistent_env_ext_descr_mk(
        crate::core::rt::names::name(&["Lean", "Meta", "Match", "Extension", "extension"]),
        add_entry_fn.into_obj(),
        add_imported_fn.into_obj(),
        to_array_fn.into_obj(),
        lean_types::Option::some(export_fn.into_obj()),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        lean_types::Option::none(),
        true,
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &lean_types::init::prelude::Inhabited::mk(S::empty().into_obj()),
        lean_obj::Shared::new(descr).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// CtorElim's `gen_constructor_elims` attribute's `add` (`_lam_1`; three hoisted constants
/// first): global only, then `mkCtorIdx decl` and `mkCtorElim decl` at `MetaM.run'`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.CtorElim.0.Lean.initFn._lam_1._@.Lean.Meta.Constructions.CtorElim.299025572._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn gen_constructor_elims_attr_add(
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
            return throw_attr_must_be_global(
                m,
                &crate::core::rt::names::name(&["gen_constructor_elims"]),
                kind,
            );
        }
        crate::meta_match::constructions::ctor_idx::mk_ctor_idx(m, &decl)?;
        crate::meta_match::constructions::ctor_elim::mk_ctor_elim(m, &decl)
    })?;
    Ok(lean_obj::Obj::boxed(0))
}

/// CtorElim's `gen_constructor_elims` attribute's `erase` (`_lam_2`; the attribute's name
/// captured): the default.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.CtorElim.0.Lean.initFn._lam_2._@.Lean.Meta.Constructions.CtorElim.299025572._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn gen_constructor_elims_attr_erase(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: lean_obj::Obj,
    _decl: &lean_obj::Obj,
) -> CoreR<lean_obj::Obj> {
    attr_cannot_be_erased(c, &attr)
}

/// CtorElim's `builtin_initialize registerBuiltinAttribute { name := `gen_constructor_elims, … }`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.CtorElim.0.Lean.initFn._@.Lean.Meta.Constructions.CtorElim.299025572._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_gen_constructor_elims_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Constructions", "CtorElim"],
        &["Lean", "initFn"],
        299025572,
        2,
    );
    let name = crate::core::rt::names::name(&["gen_constructor_elims"]);
    register_builtin_attribute(
        r,
        name.clone(),
        "generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        gen_constructor_elims_attr_add_pap(
            lean_obj::Obj::boxed(0),
            lean_obj::Obj::boxed(1),
            lean_obj::Value::into_obj(lean_obj::Shared::new(name.clone()).into_inner()),
        ),
        gen_constructor_elims_attr_erase_pap(lean_obj::Value::into_obj(
            lean_obj::Shared::new(name).into_inner(),
        )),
    )
}

lean_obj::import! {
    pap fn gen_constructor_elims_attr_add_pap(x0: lean_obj::Obj, x1: lean_obj::Obj, x2: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed" / 9;
    pap fn gen_constructor_elims_attr_erase_pap(attr: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed" / 5;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Match"];
    namespace ["Lean"];
    #[lean_obj::lean_export("_private.Lean.Meta.Match.0.Lean.initFn._@.Lean.Meta.Match.3442551600._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_match = 3442551600: "Meta.Match", false;
}

/// Lean.Meta.Constructions.CtorElim's attribute `initFn`'s doc string (`@[builtin_doc]`, the `_regBuiltin….docString_1`
/// entry): `addBuiltinDocString` on the `initFn`'s name (spec 002 FR24).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Constructions.CtorElim.0.Lean.initFn._regBuiltin._private.Lean.Meta.Constructions.CtorElim.0.Lean.initFn.docString_1._@.Lean.Meta.Constructions.CtorElim.299025572._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_ctor_elim_attr_doc() -> Result<(), lean_types::init::system::io_error::Error> {
    let n = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Constructions", "CtorElim"],
        &["Lean", "initFn"],
        299025572,
        2,
    );
    crate::parser::safe::doc_extension::rest::add_builtin_doc_string(
        lean_obj::Shared::new(n).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(DOC_INIT_FN_CTOR_ELIM_ATTR_DOC)).into_inner(),
    )
    .map(drop)
}

const DOC_INIT_FN_CTOR_ELIM_ATTR_DOC: &str = "Generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive.\n\nThis attribute is only meant to be used in `Init.Prelude` to build these constructions for\ntypes where we did not generate them immediately (due to `set_option genCtorIdx false`).";
