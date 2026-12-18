//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Elab/Tactic/Do/VCGen/Basic.lean
crate::builtin_options! {
    namespace "Lean.Elab.Tactic.Do";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.initFn._@.Lean.Elab.Tactic.Do.VCGen.Basic.1593450264._hygCtx._hyg.4", io, boxed)] init_fn_mvcgen_warning = "mvcgen.warning": Bool = true,
        "disable `mvcgen` usage warning";
}
