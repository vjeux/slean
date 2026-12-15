//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Message.lean
crate::builtin_options! {
    namespace "Lean.MessageData";
    init_fn_max_trace_children = "maxTraceChildren": Nat = 50,
        "Maximum number of trace node children to display";
}
