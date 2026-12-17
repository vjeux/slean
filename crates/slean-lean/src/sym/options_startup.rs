//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Tactic/BVDecide/Attr.lean
crate::builtin_options! {
    namespace "Lean.Meta.Tactic.BVDecide";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.initFn._@.Lean.Meta.Tactic.BVDecide.Attr.1794396972._hygCtx._hyg.4", io, boxed)] init_fn_sat_solver = "sat.solver": String = "",
        "Name of the SAT solver used by Lean.Elab.Tactic.BVDecide tactics.\n\n     1. If this is set to something besides the empty string they will use that binary.\n\n     2. If this is set to the empty string they will check if there is a cadical binary next to theexecuting program. Usually that program is going to be `lean` itself and we do ship a`cadical` next to it.\n\n     3. If that does not succeed try to call `cadical` from PATH. The empty string default indicatesto use the one that ships with Lean.";
}

// src/Lean/Elab/PreDefinition/WF/Basic.lean
crate::builtin_options! {
    namespace "Lean.Elab.WF";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.Basic.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Basic.753368024._hygCtx._hyg.4", io, boxed)] init_fn_debug_raw_decreasing_by_goal = "debug.rawDecreasingByGoal": Bool = false,
        "Shows the raw `decreasing_by` goal including internal implementation detail instead of cleaning it up with the `clean_wf` tactic. Can be enabled for debugging purposes. Please report an issue if you have to use this option for other reasons.";
}

// src/Lean/Elab/PreDefinition/WF/Fix.lean
crate::builtin_options! {
    namespace "Lean.Elab.WF";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.Fix.0.Lean.Elab.WF.initFn._@.Lean.Elab.PreDefinition.WF.Fix.34085118._hygCtx._hyg.4", io, boxed)] init_fn_debug_definition_wf_replace_rec_apps = "debug.definition.wf.replaceRecApps": Bool = false,
        "Type check every step of the well-founded definition translation";
}

// src/Lean/Elab/PreDefinition/WF/GuessLex.lean
crate::builtin_options! {
    namespace "Lean.Elab.WF.GuessLex";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.GuessLex.0.Lean.Elab.WF.GuessLex.initFn._@.Lean.Elab.PreDefinition.WF.GuessLex.3783957888._hygCtx._hyg.4", io, boxed)] init_fn_show_inferred_termination_by = "showInferredTerminationBy": Bool = false,
        "In recursive definitions, show the inferred `termination_by` measure.";
}

// src/Lean/Elab/PreDefinition/WF/Preprocess.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.initFn._@.Lean.Elab.PreDefinition.WF.Preprocess.4121217895._hygCtx._hyg.4", io, boxed)] init_fn_wf_preprocess = "wf.preprocess": Bool = true,
        "pre-process definitions defined by well-founded recursion with the `wf_preprocess` simp set";
}

// src/Lean/Meta/Sym/SymM.lean
crate::builtin_options! {
    namespace "Lean.Meta.Sym";
    #[lean_obj::lean_export("_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.initFn._@.Lean.Meta.Sym.SymM.3481378630._hygCtx._hyg.4", io, boxed)] init_fn_sym_debug = "sym.debug": Bool = false,
        "check invariants";
}
