//! Startup code of `Lean.ResolveName` (`src/Lean/ResolveName.lean`): its
//! `register_builtin_option`s' `initFn`s. Ported by compiler-ir for meta-match (the coordinator's
//! startup work).

crate::builtin_options! {
    namespace "Lean.ResolveName";
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.ResolveName.initFn._@.Lean.ResolveName.3045884420._hygCtx._hyg.4", io, boxed)] init_fn_backward_private_in_public = "backward.privateInPublic": Bool = false,
        "(module system) Export `private` declarations, allowing for arbitrary access to them while code is being ported to the module system. Such accesses will generate warnings\n    unless `backward.privateInPublic.warn` is disabled.";
    #[lean_obj::lean_export("_private.Lean.ResolveName.0.Lean.ResolveName.initFn._@.Lean.ResolveName.2661638853._hygCtx._hyg.4", io, boxed)] init_fn_backward_private_in_public_warn = "backward.privateInPublic.warn": Bool = true,
        "(module system) Warn on accesses to `private` declarations that are allowed only by `backward.privateInPublic` being enabled.";
}

/// `private builtin_initialize reservedNamePredsRef : IO.Ref (Array ReservedNamePredicate) ←
/// IO.mkRef #[]`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._@.Lean.ResolveName.3911018964._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reserved_name_preds_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}

/// `private builtin_initialize reservedNamePredsExt : EnvExtension (Array ReservedNamePredicate) ←
/// registerEnvExtension reservedNamePredsRef.get (logWrites := true)` (`name := decl_name%`, the
/// private name): its `initFn`. The initial state is read from the ref when an environment is made
/// (the compiled `_lam_0` over the ref).
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._@.Lean.ResolveName.1415357087._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_reserved_name_preds_ext()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let r = crate::lean_globals::lean::resolve_name::RESERVED_NAME_PREDS_REF
        .get()
        .clone();
    crate::env::environment::register_env_extension(
        lean_obj::Shared::new(reserved_name_preds_ext_mk_initial(r).into_obj()).into_inner(),
        <lean_types::Option<lean_obj::Obj> as lean_types::OptionApi<lean_obj::Obj>>::none(),
        AsyncMode::main_only(),
        lean_obj::Shared::new(crate::data::data::options::private_name(
            "Lean.ResolveName",
            "Lean.reservedNamePredsExt",
        ))
        .into_inner(),
        false,
        true,
    )
    .map(lean_obj::Value::into_obj)
}

/// `reservedNamePredsExt`'s `reservedNamePredsRef.get`: the ref's value.
#[lean_obj::lean_export(
    "_private.Lean.ResolveName.0.Lean.initFn._lam_0._@.Lean.ResolveName.1415357087._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_reserved_name_preds_ext_lam_0(r: &lean_obj::Obj) -> lean_obj::Obj {
    let v = lean_obj::monad::LeanRef::<lean_obj::Obj>::new(r.clone())
        .expect("reservedNamePredsRef: an IO.Ref")
        .get();
    lean_obj::closure::est_out(Ok(v))
}

lean_obj::import! {
    pap fn reserved_name_preds_ext_mk_initial(r: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed" / 2;
}
