//! Startup code of `Lean.ResolveName` (`src/Lean/ResolveName.lean`): its
//! `register_builtin_option`s' `initFn`s. Ported by compiler-ir for meta-match (the coordinator's
//! startup work).

slean_data::builtin_options! {
    namespace "Lean.ResolveName";
    init_fn_backward_private_in_public = "backward.privateInPublic": Bool = false,
        "(module system) Export `private` declarations, allowing for arbitrary access to them while code is being ported to the module system. Such accesses will generate warnings\n    unless `backward.privateInPublic.warn` is disabled.";
    init_fn_backward_private_in_public_warn = "backward.privateInPublic.warn": Bool = true,
        "(module system) Warn on accesses to `private` declarations that are allowed only by `backward.privateInPublic` being enabled.";
}

/// `builtin_initialize reservedNamePredicatesRef : IO.Ref (Array (Environment → Name → Bool)) ←
/// IO.mkRef #[]`: its `initFn`.
pub fn init_fn_reserved_name_predicates_ref()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}
