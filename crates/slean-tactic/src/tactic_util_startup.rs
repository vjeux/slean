//! Startup code of `Lean.Meta.Tactic.Util` (`src/Lean/Meta/Tactic/Util.lean`) and
//! `Lean.Elab.Tactic.Simp` (`src/Lean/Elab/Tactic/Simp.lean`): their `register_builtin_option`s'
//! `initFn`s and `Meta.Tactic`'s trace class. Ported by compiler-ir for tactics and tactic-meta (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_debug_terminal_tactics_as_sorry = "debug.terminalTacticsAsSorry": Bool = false,
        "when enabled, terminal tactics such as `grind` and `omega` are replaced with `sorry`. Useful for debugging and fixing bootstrapping issues";
    init_fn_tactic_skip_assigned_instances = "tactic.skipAssignedInstances": Bool = true,
        "in the `rw` and `simp` tactics, if an instance implicit argument is assigned, do not try to synthesize instance.";
}

/// `builtin_initialize registerTraceClass `Meta.Tactic` (`namespace Lean.Meta`): its `initFn`.
pub fn init_fn_meta_tactic_trace_class()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Tactic", "Util"],
        &["Lean", "Meta", "initFn"],
        1901113268,
        2,
    );
    lean_calls::lean::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_core::rt::names::name(&["Meta", "Tactic"])).into_inner(),
        false,
        r,
    )
}

slean_data::builtin_options! {
    namespace "Lean.Elab.Tactic";
    init_fn_tactic_simp_user_example_bool = "tactic.simp.user.exampleBool": Bool = false,
        "(simp user option) example Bool-valued option, for testing";
    init_fn_tactic_simp_user_example_nat = "tactic.simp.user.exampleNat": Nat = 0,
        "(simp user option) example Nat-valued option, for testing";
    init_fn_tactic_simp_user_example_int = "tactic.simp.user.exampleInt": Int = 0,
        "(simp user option) example Int-valued option, for testing";
    init_fn_tactic_simp_user_example_string = "tactic.simp.user.exampleString": String = "",
        "(simp user option) example String-valued option, for testing";
    init_fn_tactic_simp_trace = "tactic.simp.trace": Bool = false,
        "When tracing is enabled, calls to `simp` or `dsimp` will print an equivalent `simp only` call.";
    init_fn_linter_unused_simp_args = "linter.unusedSimpArgs": Bool = true,
        "enable the linter that warns when explicit `simp` arguments are unused.\n\nThe linter suggests removing the unused arguments. This hint may not be correct in the case that `simp [← thm]` is given, when `thm` has the `@[simp]` attribute, and it is relevant that `thm` it disabled (which is a side-effect of specifying `← thm`). In that case, replace it with `simp [- thm]`.\n\nWhen one `simp` invocation is run multiple times (e.g. `all_goals simp [thm]`), it warns about simp arguments that are unused in all invocations. For this reason, the linter does not warn about uses of `simp` inside a macro, as there it is usually not possible to see all invocations.";
}
