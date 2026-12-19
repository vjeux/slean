//! Startup code of `Lean.Elab.Tactic.Simp` (`src/Lean/Elab/Tactic/Simp.lean`): its
//! `register_builtin_option`s' `initFn`s. Ported by compiler-ir for tactics and tactic-meta (the
//! coordinator's startup work); `Lean.Meta.Tactic.Util`'s are slean-meta's `tactic_util_startup`.

crate::builtin_options! {
    namespace "Lean.Elab.Tactic";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.271252928._hygCtx._hyg.4", io, boxed)] init_fn_tactic_simp_user_example_bool = "tactic.simp.user.exampleBool": Bool = false,
        "(simp user option) example Bool-valued option, for testing";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.2643535988._hygCtx._hyg.4", io, boxed)] init_fn_tactic_simp_user_example_nat = "tactic.simp.user.exampleNat": Nat = 0,
        "(simp user option) example Nat-valued option, for testing";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.2800514583._hygCtx._hyg.4", io, boxed)] init_fn_tactic_simp_user_example_int = "tactic.simp.user.exampleInt": Int = 0,
        "(simp user option) example Int-valued option, for testing";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.3099127345._hygCtx._hyg.4", io, boxed)] init_fn_tactic_simp_user_example_string = "tactic.simp.user.exampleString": String = "",
        "(simp user option) example String-valued option, for testing";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.4244491504._hygCtx._hyg.4", io, boxed)] init_fn_tactic_simp_trace = "tactic.simp.trace": Bool = false,
        "When tracing is enabled, calls to `simp` or `dsimp` will print an equivalent `simp only` call.";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Simp.2166378999._hygCtx._hyg.4", io, boxed)] init_fn_linter_unused_simp_args = "linter.unusedSimpArgs": Bool = true,
        "enable the linter that warns when explicit `simp` arguments are unused.\n\nThe linter suggests removing the unused arguments. This hint may not be correct in the case that `simp [← thm]` is given, when `thm` has the `@[simp]` attribute, and it is relevant that `thm` it disabled (which is a side-effect of specifying `← thm`). In that case, replace it with `simp [- thm]`.\n\nWhen one `simp` invocation is run multiple times (e.g. `all_goals simp [thm]`), it warns about simp arguments that are unused in all invocations. For this reason, the linter does not warn about uses of `simp` inside a macro, as there it is usually not possible to see all invocations.";
}
