//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Tactic/Simp/Simproc.lean
crate::builtin_options! {
    namespace "Lean.Meta.Simp";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Simproc.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Simproc.1784667116._hygCtx._hyg.4", io, boxed)] init_fn_simprocs = "simprocs": Bool = true,
        "Enable/disable `simproc`s (simplification procedures).";
}

// src/Lean/Meta/Tactic/Simp/LoopProtection.lean
crate::builtin_options! {
    namespace "Lean.Meta.Simp";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.LoopProtection.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.LoopProtection.3636494630._hygCtx._hyg.4", io, boxed)] init_fn_linter_looping_simp_args = "linter.loopingSimpArgs": Bool = false,
        "When enabled, `simp` will check if the theorems passed as simp arguments (`simp [thm1]`) are possibly looping in the current simp set.\n\nMore precisely, it tries to simplify the right-hand side of the theorem and complains if that fails, which it typically does because of running out of recursion depth.\n\nThis is a relatively expensive check, so it i disabled by default, and only run after a `simp` call actually failed with a recursion depth error.";
}

// src/Lean/Meta/Tactic/Simp/Types.lean
crate::builtin_options! {
    namespace "Lean.Meta.Simp";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Types.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Types.1833177992._hygCtx._hyg.4", io, boxed)] init_fn_backward_dsimp_instances = "backward.dsimp.instances": Bool = false,
        "Let `dsimp` and `simp` simplify instance terms";
}

// src/Lean/Meta/Tactic/Simp/Main.lean
crate::builtin_options! {
    namespace "Lean.Meta.Simp";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Main.2384327777._hygCtx._hyg.4", io, boxed)] init_fn_backward_dsimp_proofs = "backward.dsimp.proofs": Bool = false,
        "Let `dsimp` simplify proof terms";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Simp.Main.0.Lean.Meta.Simp.initFn._@.Lean.Meta.Tactic.Simp.Main.3634004939._hygCtx._hyg.4", io, boxed)] init_fn_debug_simp_check_have = "debug.simp.check.have": Bool = false,
        "(simp) enable consistency checks for `have` telescope simplification";
}
