//! Startup code of `Lean.Meta.Match.Match` (`src/Lean/Meta/Match/Match.lean`): its
//! `register_builtin_option`s' `initFn`s and its trace classes'. Ported by compiler-ir for
//! meta-match (the coordinator's startup work).

crate::builtin_options! {
    namespace "Lean.Meta.Match";
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.Match.3141877250._hygCtx._hyg.4", io, boxed)] init_fn_backward_match_sparse_cases = "backward.match.sparseCases": Bool = true,
        "if true (the default), generate and use sparse case constructs when splitting inductive\n    types. In some cases this will prevent Lean from noticing that a match statement is complete\n    because it performs less case-splitting for the unreachable case. In this case, give explicit\n    patterns to perform the deeper split with `by contradiction` as the right-hand side.\n     ,";
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.Match.275925455._hygCtx._hyg.4", io, boxed)] init_fn_backward_match_row_major = "backward.match.rowMajor": Bool = true,
        "If true (the default), match compilation will split the discrimnants based on position of the first constructor pattern in the first alternative. If false, it splits them from left to right, which can lead to unnecessary code bloat.";
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.Match.3332127226._hygCtx._hyg.4", io, boxed)] init_fn_match_max_counter_examples = "match.maxCounterExamples": Nat = 5,
        "Maximum number of missing-case counter-examples to generate. When this limit is reached, the match compiler stops exploring further case splits for counter-example generation. Increase if you need to see all missing cases.";
    #[lean_obj::lean_export("_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.Match.276520709._hygCtx._hyg.4", io, boxed)] init_fn_bootstrap_gen_matcher_code = "bootstrap.genMatcherCode": Bool = true,
        "disable code generation for auxiliary matcher function";
}

/// `builtin_initialize registerTraceClass `Meta.Match.match; …debug; …unify` (`namespace
/// Lean.Meta`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.Match.0.Lean.Meta.initFn._@.Lean.Meta.Match.Match.1562246840._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_classes() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Match", "Match"],
        &["Lean", "Meta", "initFn"],
        1562246840,
        2,
    );
    for last in ["match", "debug", "unify"] {
        crate::data::util::trace::register_trace_class(
            lean_obj::Shared::new(crate::core::rt::names::name(&["Meta", "Match", last]))
                .into_inner(),
            false,
            r.clone(),
        )?;
    }
    Ok(lean_obj::Obj::boxed(0))
}

/// `private builtin_initialize matcherExt : EnvExtension (PHashMap MatcherKey Name) ←
/// registerEnvExtension (pure {}) (asyncMode := .local)` (`name := decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._@.Lean.Meta.Match.Match.1983382909._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_matcher_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Name, NameApi as _};
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    let empty =
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Name>::empty();
    let n = crate::core::rt::names::name(&["_private", "Lean", "Meta", "Match", "Match"]);
    let n = Name::num(n, lean_obj::Nat::from_u64(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Meta"));
    let n = Name::str(n, lean_obj::LString::new("Match"));
    let n = Name::str(n, lean_obj::LString::new("matcherExt"));
    crate::env::environment::register_env_extension(
        lean_obj::Shared::new(matcher_ext_mk_initial(empty.into_obj()).into_obj()).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        AsyncMode::local(),
        lean_obj::Shared::new(n).into_inner(),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `matcherExt`'s `pure {}`, the empty map passed in (an `IO` action's result).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.initFn._lam_0._@.Lean.Meta.Match.Match.1983382909._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_matcher_ext_lam_0(initial: lean_obj::Obj) -> lean_obj::Obj {
    lean_obj::closure::est_out(Ok(initial))
}

lean_obj::import! {
    pap fn matcher_ext_mk_initial(initial: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Match_Match_0__Lean_Meta_Match_initFn___lam__0_00___x40_Lean_Meta_Match_Match_1983382909____hygCtx___hyg_2____boxed" / 2;
}
