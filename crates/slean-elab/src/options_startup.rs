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

// src/Lean/Elab/Command.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Command";
    init_fn_show_partial_syntax_errors = "showPartialSyntaxErrors": Bool = false,
        "show elaboration errors from partial syntax trees (i.e. after parser recovery)";
}

// src/Lean/Elab/DeclModifiers.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_linter_redundant_visibility = "linter.redundantVisibility": Bool = false,
        "warn on redundant `private`/`public` visibility modifiers";
}

// src/Lean/Elab/Level.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Level";
    init_fn_max_universe_offset = "maxUniverseOffset": Nat = 32,
        "maximum universe level offset";
}

// src/Lean/Elab/Term/TermElabM.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_debug_by_as_sorry = "debug.byAsSorry": Bool = false,
        "replace `by ..` blocks with `sorry` IF the expected type is a proposition";
}

// src/Lean/Elab/Util.lean
slean_data::builtin_options! {
    namespace "Lean.Elab";
    init_fn_pp_macro_stack = "pp.macroStack": Bool = false,
        "display macro expansion stack";
}

// src/Lean/Elab/BuiltinEvalCommand.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Command";
    init_fn_eval_type = "eval.type": Bool = false,
        "('#eval' command) enables pretty printing the type of the result";
    init_fn_eval_pp = "eval.pp": Bool = true,
        "('#eval' command) enables using 'ToExpr' instances to pretty print the result, otherwise uses 'Repr' or 'ToString' instances";
    init_fn_eval_derive_repr = "eval.derive.repr": Bool = true,
        "('#eval' command) enables auto-deriving 'Repr' instances as a fallback";
}

// src/Lean/Elab/BuiltinNotation.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_debug_assertions = "debugAssertions": Bool = false,
        "enable `debug_assert!` statements\n\nDefaults to `false` unless the Lake `buildType` is `debug`.";
}

// src/Lean/Elab/SyntheticMVars.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_backward_proofs_in_public = "backward.proofsInPublic": Bool = false,
        "(module system) Do not abstract proofs used in the public scope into auxiliary theorems. Enabling this option may lead to failures or, when `backward.privateInPublic` and its `warn` sub-option are enabled, additional warnings from private accesses.";
}

// src/Lean/Elab/GuardMsgs.lean
slean_data::builtin_options! {
    namespace "Lean";
    init_fn_guard_msgs_diff = "guard_msgs.diff": Bool = true,
        "When true, show a diff between expected and actual messages if they don't match. ";
}

// src/Lean/Elab/Match.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_match_ignore_unused_alts = "match.ignoreUnusedAlts": Bool = false,
        "if true, do not generate error if an alternative is not used";
}

// src/Lean/Elab/Quotation/Util.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term.Quotation";
    init_fn_hygiene = "hygiene": Bool = true,
        "Annotate identifiers in quotations such that they are resolved relative to the scope at their declaration, not that at their eventual use/expansion, to avoid accidental capturing. Note that quotations/notations already defined are unaffected.";
}

// src/Lean/Elab/Binders.lean
slean_data::builtin_options! {
    namespace "Lean.Elab.Term";
    init_fn_check_binder_annotations = "checkBinderAnnotations": Bool = true,
        "check whether type is a class instance whenever the binder annotation `[...]` is used";
}

// src/Lean/Language/Lean.lean
slean_data::builtin_options! {
    namespace "Lean.Language.Lean";
    init_fn_experimental_module = "experimental.module": Bool = false, "no-op, deprecated";
}
