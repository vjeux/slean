//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Constructions/CtorIdx.lean
crate::builtin_options! {
    namespace "Lean";
    private "Lean.Meta.Constructions.CtorIdx";
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorIdx.0.Lean.initFn._@.Lean.Meta.Constructions.CtorIdx.2118508740._hygCtx._hyg.4", io, boxed)] init_fn_gen_ctor_idx = "genCtorIdx": Bool = true,
        "generate the `CtorIdx` functions for inductive datatypes";
}

// src/Lean/Meta/Constructions/NoConfusion.lean
crate::builtin_options! {
    namespace "Lean";
    private "Lean.Meta.Constructions.NoConfusion";
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.initFn._@.Lean.Meta.Constructions.NoConfusion.2636467839._hygCtx._hyg.4", io, boxed)] init_fn_backward_linear_no_confusion_type = "backward.linearNoConfusionType": Bool = true,
        "use the linear-size construction for the `noConfusionType` declaration of an inductive type. Set to false to use the previous, simpler but quadratic-size construction. ";
}

// src/Lean/Meta/SizeOf.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.initFn._@.Lean.Meta.SizeOf.3942519336._hygCtx._hyg.4", io, boxed)] init_fn_gen_size_of = "genSizeOf": Bool = true,
        "generate `SizeOf` instance for inductive types and structures";
    #[lean_obj::lean_export("_private.Lean.Meta.SizeOf.0.Lean.Meta.initFn._@.Lean.Meta.SizeOf.3847602515._hygCtx._hyg.4", io, boxed)] init_fn_gen_size_of_spec = "genSizeOfSpec": Bool = true,
        "generate `SizeOf` specification theorems for automatically generated instances";
}
