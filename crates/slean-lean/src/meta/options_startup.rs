//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Basic.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.initFn._@.Lean.Meta.Basic.1288692271._hygCtx._hyg.4", io, boxed)] init_fn_max_synth_pending_depth = "maxSynthPendingDepth": Nat = 1,
        "maximum number of nested `synthPending` invocations. When resolving unification constraints, pending type class problems may need to be synthesized. These type class problems may create new unification constraints that again require solving new type class problems. This option puts a threshold on how many nested problems are created.";
}

// src/Lean/Meta/Coe.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Coe.0.Lean.Meta.initFn._@.Lean.Meta.Coe.1330821246._hygCtx._hyg.4", io, boxed)] init_fn_auto_lift = "autoLift": Bool = true,
        "Insert monadic lifts (i.e., `liftM` and coercions) when needed.";
}

// src/Lean/Meta/Injective.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Injective.0.Lean.Meta.initFn._@.Lean.Meta.Injective.4151801446._hygCtx._hyg.4", io, boxed)] init_fn_gen_injectivity = "genInjectivity": Bool = true,
        "generate injectivity theorems for inductive datatype constructors. Temporarily (for bootstrapping reasons) also controls the generation of the\n    `ctorIdx` definition.";
}

// src/Lean/Meta/Instances.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Instances.0.Lean.Meta.initFn._@.Lean.Meta.Instances.3022255136._hygCtx._hyg.4", io, boxed)] init_fn_synth_instance_check_synth_order = "synthInstance.checkSynthOrder": Bool = true,
        "check that instances do not introduce metavariable in non-out-params";
}

// src/Lean/Meta/TryThis.lean
crate::builtin_options! {
    namespace "Lean.Meta.Tactic.TryThis";
    #[lean_obj::lean_export("_private.Lean.Meta.TryThis.0.Lean.Meta.Tactic.TryThis.initFn._@.Lean.Meta.TryThis.1556063926._hygCtx._hyg.4", io, boxed)] init_fn_format_input_width = "format.inputWidth": Nat = 100,
        "ideal input width";
}

// src/Lean/Meta/WrapInstance.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.initFn._@.Lean.Meta.WrapInstance.700393601._hygCtx._hyg.4", io, boxed)] init_fn_backward_infer_instance_as_wrap = "backward.inferInstanceAs.wrap": Bool = true,
        "wrap instance bodies in `inferInstanceAs` and the default `deriving` handler";
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.initFn._@.Lean.Meta.WrapInstance.1995055096._hygCtx._hyg.4", io, boxed)] init_fn_backward_infer_instance_as_wrap_reuse_sub_instances = "backward.inferInstanceAs.wrap.reuseSubInstances": Bool = true,
        "when recursing into sub-instances, reuse existing instances for the target type instead of re-wrapping them, which can be important to avoid non-defeq instance diamonds";
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.initFn._@.Lean.Meta.WrapInstance.2138875086._hygCtx._hyg.4", io, boxed)] init_fn_backward_infer_instance_as_wrap_instances = "backward.inferInstanceAs.wrap.instances": Bool = true,
        "wrap non-reducible instances in auxiliary definitions to fix their types";
    #[lean_obj::lean_export("_private.Lean.Meta.WrapInstance.0.Lean.Meta.initFn._@.Lean.Meta.WrapInstance.2650342594._hygCtx._hyg.4", io, boxed)] init_fn_backward_infer_instance_as_wrap_data = "backward.inferInstanceAs.wrap.data": Bool = true,
        "wrap data fields in auxiliary definitions to fix their types";
}
