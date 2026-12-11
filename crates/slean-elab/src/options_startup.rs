//! Startup code of modules whose `builtin_initialize`s are only `register_builtin_option`s: the
//! options' `initFn`s (each registers the option and returns it). Ported by compiler-ir for their
//! owners (the coordinator's startup work): `Lean.Elab.AutoBound` and `Lean.Language.Basic`
//! (frontend), `Lean.Elab.PreDefinition.Basic` (elab-decl).

// src/Lean/Elab/AutoBound.lean
slean_data::builtin_options! {
    namespace "Lean.Elab";
    init_fn_auto_implicit = "autoImplicit": Bool = true,
        "Unbound local variables in declaration headers become implicit arguments. In \"relaxed\" mode (default), any atomic identifier is eligible, otherwise only single character followed by numeric digits are eligible. For example, `def f (x : Vector α n) : Vector α n :=` automatically introduces the implicit variables {α n}.";
    init_fn_relaxed_auto_implicit = "relaxedAutoImplicit": Bool = true,
        "When \"relaxed\" mode is enabled, any atomic nonempty identifier is eligible for auto bound implicit locals (see option `autoImplicit`).";
}

// src/Lean/Language/Basic.lean
slean_data::builtin_options! {
    namespace "Lean.Language";
    init_fn_print_message_end_pos = "printMessageEndPos": Bool = false,
        "print end position of each message in addition to start position";
    init_fn_max_errors = "maxErrors": Nat = 100,
        "maximum number of errors to report (0 for no limit)";
}

// src/Lean/Elab/PreDefinition/Basic.lean
slean_data::builtin_options! {
    namespace "Lean.Elab";
    init_fn_cleanup_let_to_have = "cleanup.letToHave": Bool = true,
        "Enables transforming `let`s to `have`s after elaborating declarations.";
    init_fn_diagnostics_threshold_proof_size = "diagnostics.threshold.proofSize": Nat = 16384,
        "only display proof statistics when proof has at least this number of terms";
}
