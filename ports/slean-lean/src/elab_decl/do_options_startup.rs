//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Do/Switch.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.Do.Switch.0.Lean.Elab.Term.initFn._@.Lean.Elab.Do.Switch.1835640568._hygCtx._hyg.4", io, boxed)] init_fn_backward_do_legacy = "backward.do.legacy": Bool = false,
        "Use the legacy `do` elaborator instead of the new, extensible implementation.";
}
