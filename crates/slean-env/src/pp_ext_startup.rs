//! Startup code of `Lean.Util.PPExt` (`src/Lean/Util/PPExt.lean`): its `register_builtin_option`s'
//! `initFn`s (each registers the option and returns it). Ported by compiler-ir for runtime (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_pp_raw = "pp.raw": Bool = false,
        "(pretty printer) print raw expression/syntax tree";
    init_fn_pp_raw_show_info = "pp.raw.showInfo": Bool = false,
        "(pretty printer) print `SourceInfo` metadata with raw printer";
    init_fn_pp_raw_max_depth = "pp.raw.maxDepth": Nat = 32,
        "(pretty printer) maximum `Syntax` depth for raw printer";
    init_fn_pp_raw_on_error = "pp.rawOnError": Bool = false,
        "(pretty printer) fallback to 'raw' printer when pretty printer fails";
}

/// `builtin_initialize ppFnsRef : IO.Ref PPFns ← IO.mkRef { ppExprWithInfos := fun _ e => return
/// format (toString e), ppConstNameWithInfos := …, ppTerm := …, ppLevel := …, ppGoal := … }`: its
/// `initFn` (the five raw printers are the compiled `initFn` lambdas).
pub fn init_fn_pp_fns_ref() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::util::pp_ext::{PPFns, PPFnsApi as _};
    let fns = PPFns::mk(
        pp_fns_expr().into_obj(),
        pp_fns_const_name().into_obj(),
        pp_fns_term().into_obj(),
        pp_fns_level().into_obj(),
        pp_fns_goal().into_obj(),
    );
    let fns = lean_obj::Shared::new(fns).into_inner();
    Ok(
        lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(fns.into_obj())
            .as_obj()
            .clone(),
    )
}

/// `builtin_initialize ppExt : EnvExtension PPFns ← registerEnvExtension ppFnsRef.get` (`name :=
/// decl_name%`): its `initFn`; the initial state is read from the ref (the compiled `_lam_0`).
pub fn init_fn_pp_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let r = lean_calls::lean::util::pp_ext::PP_FNS_REF.get().clone();
    lean_calls::lean::environment::register_env_extension::<lean_obj::Obj>(
        lean_obj::Shared::new(pp_ext_mk_initial(r).into_obj()).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        AsyncMode::main_only(),
        lean_obj::Shared::new(slean_data::data::options::name("Lean.ppExt")).into_inner(),
        false,
        false,
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn pp_fns_expr() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__0_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_const_name() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__1_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_term() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__2_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_level() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__3_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_fns_goal() -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__4_00___x40_Lean_Util_PPExt_491208886____hygCtx___hyg_2____boxed" / 3;
    pap fn pp_ext_mk_initial(r: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Util_PPExt_0__Lean_initFn___lam__0_00___x40_Lean_Util_PPExt_1764952756____hygCtx___hyg_2____boxed" / 2;
}
