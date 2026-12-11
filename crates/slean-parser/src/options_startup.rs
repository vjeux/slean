//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Parser/Extension.lean
slean_data::builtin_options! {
    namespace "Lean.Parser";
    init_fn_internal_parse_quot_with_current_stage = "internal.parseQuotWithCurrentStage": Bool = false,
        "(Lean bootstrapping) use parsers from the current stage inside quotations";
}
