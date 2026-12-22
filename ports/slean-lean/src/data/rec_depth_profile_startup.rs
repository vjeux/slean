//! Startup code of Lean v4.36.0's `src/Lean/Util/RecDepth.lean` (Copyright (c) 2020 Microsoft
//! Corporation) and `src/Lean/Util/Profile.lean` (Copyright (c) 2019 Sebastian Ullrich), Apache
//! 2.0: their `register_builtin_option`s' `initFn`s, ported from source for the all-Rust link
//! (tactics, for runtime and elaborator core).

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Util.RecDepth.0.Lean.initFn._@.Lean.Util.RecDepth.797063591._hygCtx._hyg.4", io, boxed)] init_fn_max_rec_depth = "maxRecDepth": Nat = 512,
        "maximum recursion depth for many Lean procedures, 0 means no limit";
    #[lean_obj::lean_export("_private.Lean.Util.Profile.0.Lean.initFn._@.Lean.Util.Profile.2256275618._hygCtx._hyg.4", io, boxed)] init_fn_profiler = "profiler": Bool = false,
        "show exclusive execution times of various Lean components\n\nSee also `trace.profiler` for an alternative profiling system with structured output.";
    #[lean_obj::lean_export("_private.Lean.Util.Profile.0.Lean.initFn._@.Lean.Util.Profile.3464325698._hygCtx._hyg.4", io, boxed)] init_fn_profiler_threshold = "profiler.threshold": Nat = 100,
        "threshold in milliseconds, profiling times under threshold will not be reported individually";
}
