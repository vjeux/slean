//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Message.lean
crate::builtin_options! {
    namespace "Lean.MessageData";
    #[lean_obj::lean_export("_private.Lean.Message.0.Lean.MessageData.initFn._@.Lean.Message.1828196597._hygCtx._hyg.4", io, boxed)] init_fn_max_trace_children = "maxTraceChildren": Nat = 50,
        "Maximum number of trace node children to display";
}
