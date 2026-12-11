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
