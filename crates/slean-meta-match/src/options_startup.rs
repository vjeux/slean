//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Meta/Constructions/CtorIdx.lean
slean_data::builtin_options! {
    namespace "Lean";
    private "Lean.Meta.Constructions.CtorIdx";
    init_fn_gen_ctor_idx = "genCtorIdx": Bool = true,
        "generate the `CtorIdx` functions for inductive datatypes";
}

// src/Lean/Meta/Constructions/NoConfusion.lean
slean_data::builtin_options! {
    namespace "Lean";
    private "Lean.Meta.Constructions.NoConfusion";
    init_fn_backward_linear_no_confusion_type = "backward.linearNoConfusionType": Bool = true,
        "use the linear-size construction for the `noConfusionType` declaration of an inductive type. Set to false to use the previous, simpler but quadratic-size construction. ";
}

// src/Lean/Meta/SizeOf.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_gen_size_of = "genSizeOf": Bool = true,
        "generate `SizeOf` instance for inductive types and structures";
    init_fn_gen_size_of_spec = "genSizeOfSpec": Bool = true,
        "generate `SizeOf` specification theorems for automatically generated instances";
}
