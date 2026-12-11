//! Startup code of `Lean.Util.PPExt` (`src/Lean/Util/PPExt.lean`): its `register_builtin_option`s'
//! `initFn`s (each registers the option and returns it). Ported by compiler-ir for runtime (the
//! coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean";
    init_fn_pp_raw = "pp.raw": Bool = false,
        "(pretty printer) print raw expression/syntax tree";
    init_fn_pp_raw_show_info = "pp.raw.showInfo": Bool = false,
        "(pretty printer) print `SourceInfo` metadata with raw printer";
    init_fn_pp_raw_max_depth = "pp.raw.maxDepth": Nat = 32,
        "(pretty printer) maximum `Syntax` depth for raw printer";
    init_fn_pp_raw_on_error = "pp.rawOnError": Bool = false,
        "(pretty printer) fallback to 'raw' printer when pretty printer fails";
}
