//! Startup code of modules whose `builtin_initialize`s are only `register_builtin_option`s: the
//! options' `initFn`s (each registers the option and returns it). Ported by compiler-ir for their
//! owners (the coordinator's startup work): `Lean.Elab.AutoBound` and `Lean.Language.Basic`
//! (frontend), `Lean.Elab.PreDefinition.Basic` (elab-decl).

// src/Lean/Elab/AutoBound.lean
crate::builtin_options! {
    namespace "Lean.Elab";
    #[lean_obj::lean_export("_private.Lean.Elab.AutoBound.0.Lean.Elab.initFn._@.Lean.Elab.AutoBound.366037992._hygCtx._hyg.4", io, boxed)] init_fn_auto_implicit = "autoImplicit": Bool = true,
        "Unbound local variables in declaration headers become implicit arguments. In \"relaxed\" mode (default), any atomic identifier is eligible, otherwise only single character followed by numeric digits are eligible. For example, `def f (x : Vector α n) : Vector α n :=` automatically introduces the implicit variables {α n}.";
    #[lean_obj::lean_export("_private.Lean.Elab.AutoBound.0.Lean.Elab.initFn._@.Lean.Elab.AutoBound.323533819._hygCtx._hyg.4", io, boxed)] init_fn_relaxed_auto_implicit = "relaxedAutoImplicit": Bool = true,
        "When \"relaxed\" mode is enabled, any atomic nonempty identifier is eligible for auto bound implicit locals (see option `autoImplicit`).";
}

// src/Lean/Language/Basic.lean
crate::builtin_options! {
    namespace "Lean.Language";
    #[lean_obj::lean_export("_private.Lean.Language.Basic.0.Lean.Language.initFn._@.Lean.Language.Basic.1801653074._hygCtx._hyg.4", io, boxed)] init_fn_print_message_end_pos = "printMessageEndPos": Bool = false,
        "print end position of each message in addition to start position";
    #[lean_obj::lean_export("_private.Lean.Language.Basic.0.Lean.Language.initFn._@.Lean.Language.Basic.709047587._hygCtx._hyg.4", io, boxed)] init_fn_max_errors = "maxErrors": Nat = 100,
        "maximum number of errors to report (0 for no limit)";
}

// src/Lean/Elab/PreDefinition/Basic.lean
crate::builtin_options! {
    namespace "Lean.Elab";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.initFn._@.Lean.Elab.PreDefinition.Basic.1265828898._hygCtx._hyg.4", io, boxed)] init_fn_cleanup_let_to_have = "cleanup.letToHave": Bool = true,
        "Enables transforming `let`s to `have`s after elaborating declarations.";
    #[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.Basic.0.Lean.Elab.initFn._@.Lean.Elab.PreDefinition.Basic.2854690999._hygCtx._hyg.4", io, boxed)] init_fn_diagnostics_threshold_proof_size = "diagnostics.threshold.proofSize": Nat = 16384,
        "only display proof statistics when proof has at least this number of terms";
}

// src/Lean/Elab/Command.lean
crate::builtin_options! {
    namespace "Lean.Elab.Command";
    #[lean_obj::lean_export("_private.Lean.Elab.Command.0.Lean.Elab.Command.initFn._@.Lean.Elab.Command.3175567406._hygCtx._hyg.4", io, boxed)] init_fn_show_partial_syntax_errors = "showPartialSyntaxErrors": Bool = false,
        "show elaboration errors from partial syntax trees (i.e. after parser recovery)";
}

// src/Lean/Elab/DeclModifiers.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Elab.DeclModifiers.0.Lean.initFn._@.Lean.Elab.DeclModifiers.1403674367._hygCtx._hyg.4", io, boxed)] init_fn_linter_redundant_visibility = "linter.redundantVisibility": Bool = false,
        "warn on redundant `private`/`public` visibility modifiers";
}

// src/Lean/Elab/Level.lean
crate::builtin_options! {
    namespace "Lean.Elab.Level";
    #[lean_obj::lean_export("_private.Lean.Elab.Level.0.Lean.Elab.Level.initFn._@.Lean.Elab.Level.2963254870._hygCtx._hyg.4", io, boxed)] init_fn_max_universe_offset = "maxUniverseOffset": Nat = 32,
        "maximum universe level offset";
}

// src/Lean/Elab/Term/TermElabM.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.Term.TermElabM.0.Lean.Elab.Term.initFn._@.Lean.Elab.Term.TermElabM.3465893884._hygCtx._hyg.4", io, boxed)] init_fn_debug_by_as_sorry = "debug.byAsSorry": Bool = false,
        "replace `by ..` blocks with `sorry` IF the expected type is a proposition";
}

// src/Lean/Elab/Util.lean
crate::builtin_options! {
    namespace "Lean.Elab";
    #[lean_obj::lean_export("_private.Lean.Elab.Util.0.Lean.Elab.initFn._@.Lean.Elab.Util.1710170986._hygCtx._hyg.4", io, boxed)] init_fn_pp_macro_stack = "pp.macroStack": Bool = false,
        "display macro expansion stack";
}

// src/Lean/Elab/BuiltinEvalCommand.lean
crate::builtin_options! {
    namespace "Lean.Elab.Command";
    #[lean_obj::lean_export("_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.initFn._@.Lean.Elab.BuiltinEvalCommand.3274902150._hygCtx._hyg.4", io, boxed)] init_fn_eval_type = "eval.type": Bool = false,
        "('#eval' command) enables pretty printing the type of the result";
    #[lean_obj::lean_export("_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.initFn._@.Lean.Elab.BuiltinEvalCommand.2572431917._hygCtx._hyg.4", io, boxed)] init_fn_eval_pp = "eval.pp": Bool = true,
        "('#eval' command) enables using 'ToExpr' instances to pretty print the result, otherwise uses 'Repr' or 'ToString' instances";
    #[lean_obj::lean_export("_private.Lean.Elab.BuiltinEvalCommand.0.Lean.Elab.Command.initFn._@.Lean.Elab.BuiltinEvalCommand.1345363047._hygCtx._hyg.4", io, boxed)] init_fn_eval_derive_repr = "eval.derive.repr": Bool = true,
        "('#eval' command) enables auto-deriving 'Repr' instances as a fallback";
}

// src/Lean/Elab/BuiltinNotation.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.BuiltinNotation.0.Lean.Elab.Term.initFn._@.Lean.Elab.BuiltinNotation.3712712094._hygCtx._hyg.4", io, boxed)] init_fn_debug_assertions = "debugAssertions": Bool = false,
        "enable `debug_assert!` statements\n\nDefaults to `false` unless the Lake `buildType` is `debug`.";
}

// src/Lean/Elab/SyntheticMVars.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.SyntheticMVars.0.Lean.Elab.Term.initFn._@.Lean.Elab.SyntheticMVars.3625312754._hygCtx._hyg.4", io, boxed)] init_fn_backward_proofs_in_public = "backward.proofsInPublic": Bool = false,
        "(module system) Do not abstract proofs used in the public scope into auxiliary theorems. Enabling this option may lead to failures or, when `backward.privateInPublic` and its `warn` sub-option are enabled, additional warnings from private accesses.";
}

// src/Lean/Elab/GuardMsgs.lean
crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Elab.GuardMsgs.0.Lean.initFn._@.Lean.Elab.GuardMsgs.2868335979._hygCtx._hyg.4", io, boxed)] init_fn_guard_msgs_diff = "guard_msgs.diff": Bool = true,
        "When true, show a diff between expected and actual messages if they don't match. ";
}

// src/Lean/Elab/Match.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.Match.0.Lean.Elab.Term.initFn._@.Lean.Elab.Match.209675103._hygCtx._hyg.4", io, boxed)] init_fn_match_ignore_unused_alts = "match.ignoreUnusedAlts": Bool = false,
        "if true, do not generate error if an alternative is not used";
}

// src/Lean/Elab/Quotation/Util.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term.Quotation";
    #[lean_obj::lean_export("_private.Lean.Elab.Quotation.Util.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.Util.137815056._hygCtx._hyg.4", io, boxed)] init_fn_hygiene = "hygiene": Bool = true,
        "Annotate identifiers in quotations such that they are resolved relative to the scope at their declaration, not that at their eventual use/expansion, to avoid accidental capturing. Note that quotations/notations already defined are unaffected.";
}

// src/Lean/Elab/Binders.lean
crate::builtin_options! {
    namespace "Lean.Elab.Term";
    #[lean_obj::lean_export("_private.Lean.Elab.Binders.0.Lean.Elab.Term.initFn._@.Lean.Elab.Binders.2819082416._hygCtx._hyg.4", io, boxed)] init_fn_check_binder_annotations = "checkBinderAnnotations": Bool = true,
        "check whether type is a class instance whenever the binder annotation `[...]` is used";
}

// src/Lean/Language/Lean.lean
crate::builtin_options! {
    namespace "Lean.Language.Lean";
    #[lean_obj::lean_export("_private.Lean.Language.Lean.0.Lean.Language.Lean.initFn._@.Lean.Language.Lean.3734918084._hygCtx._hyg.4", io, boxed)] init_fn_experimental_module = "experimental.module": Bool = false, "no-op, deprecated";
}
