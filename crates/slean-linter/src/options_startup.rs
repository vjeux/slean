//! Startup code of this crate's modules: their `register_builtin_option`s' `initFn`s (each
//! registers the option and returns it; `ref := decl_name%`, the option's constant in its
//! namespace). Ported by compiler-ir for the modules' owners (the coordinator's startup work).

// src/Lean/Linter/Extra/UnnecessarySeqFocus.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.Extra";
    init_fn_linter_extra_unnecessary_seq_focus = "linter.extra.unnecessarySeqFocus": Bool = false,
        "enable the 'unnecessary <;>' linter";
}

// src/Lean/Linter/Extra/UnusedDecidableInType.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.Extra";
    init_fn_linter_extra_unused_decidable_in_type = "linter.extra.unusedDecidableInType": Bool = false,
        "enable the unused `Decidable*` instance linter, which lints against `Decidable*` instances in the hypotheses of theorems which are not used in the type, and can therefore be replaced by a use of `classical` in the proof.";
}

// src/Lean/Linter/Extra/DupNamespace.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.Extra";
    init_fn_linter_extra_dup_namespace_consecutive_only = "linter.extra.dupNamespace.consecutiveOnly": Bool = true,
        "only warn on consecutive duplicated namespaces";
    init_fn_linter_extra_dup_namespace = "linter.extra.dupNamespace": Bool = false,
        "enable the duplicated namespace linter";
}

// src/Lean/Linter/UnusedVariables.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_unused_variables = "linter.unusedVariables": Bool = true,
        "enable the 'unused variables' linter";
    init_fn_linter_unused_variables_fun_args = "linter.unusedVariables.funArgs": Bool = true,
        "enable the 'unused variables' linter to mark unused function arguments";
    init_fn_linter_unused_variables_analyze_tactics = "linter.unusedVariables.analyzeTactics": Bool = false,
        "enable analysis of local variables in presence of tactic proofs\n\nBy default, the linter will limit itself to linting a declaration's parameters whenever tactic proofs are present as these can be expensive to analyze. Enabling this option extends linting to local variables both inside and outside tactic proofs, though it can also lead to some false negatives as intermediate tactic states may reference some variables without the declaration ultimately depending on them.";
    init_fn_linter_unused_variables_pattern_vars = "linter.unusedVariables.patternVars": Bool = true,
        "enable the 'unused variables' linter to mark unused pattern variables";
}

// src/Lean/Linter/Deprecated.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_deprecated_deprecated_target = "linter.deprecated.deprecatedTarget": Bool = true,
        "if true, warn when a `@[deprecated]` attribute points at a declaration that is itself deprecated";
    init_fn_linter_deprecated = "linter.deprecated": Bool = true,
        "if true, generate deprecation warnings";
}

// src/Lean/Linter/List.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.List";
    init_fn_linter_index_variables = "linter.indexVariables": Bool = false,
        "Validate that variables appearing as an index (e.g. in `xs[i]` or `xs.take i`) are only `i`, `j`, or `k`.";
    init_fn_linter_list_variables = "linter.listVariables": Bool = false,
        "Validate that all `List`/`Array`/`Vector` variables use allowed names.";
}

// src/Lean/Linter/Builtin.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_suspicious_unexpander_patterns = "linter.suspiciousUnexpanderPatterns": Bool = true,
        "enable the 'suspicious unexpander patterns' linter";
}

// src/Lean/Linter/Omit.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_omit = "linter.omit": Bool = false,
        "enable the 'avoid omit' linter";
}

// src/Lean/Linter/CheckUnivs.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_check_univs = "linter.checkUnivs": Bool = true,
        "enable the `checkUnivs` linter, which warns when a declaration has a universe parameter that only ever occurs in a `max u v` together with another parameter, never on its own.";
}

// src/Lean/Linter/Coe.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.Coe";
    init_fn_linter_deprecated_coercions = "linter.deprecatedCoercions": Bool = true,
        "Validate that no deprecated coercions are used.";
}

// src/Lean/Linter/ConstructorAsVariable.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_constructor_name_as_variable = "linter.constructorNameAsVariable": Bool = true,
        "enable the linter that warns when bound variable names are nullary constructor names";
}

// src/Lean/Linter/DefProp.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_def_prop = "linter.defProp": Bool = true,
        "enable the `defProp` linter, which warns when a `def` is used to introduce a declaration whose type is a `Prop`; such a declaration should be written using `theorem` instead.";
}

// src/Lean/Linter/DocsOnAlt.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_tactic_docs_on_alt = "linter.tactic.docsOnAlt": Bool = true,
        "enable the 'documentation on tactic alternatives' linter";
}

// src/Lean/Linter/Extra/UnreachableTactic.lean
slean_data::builtin_options! {
    namespace "Lean.Linter.Extra";
    init_fn_linter_extra_unreachable_tactic = "linter.extra.unreachableTactic": Bool = false,
        "enable the 'unreachable tactic' linter";
}

// src/Lean/Linter/InternalModule.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_core_internal_internal_module = "linter.coreInternal.internalModule": Bool = false,
        "enable the `internalModule` linter, which warns when a module considered \"internal\" declares a declaration that is not itself \"internal\".";
}

// src/Lean/Linter/MissingDocs.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_missing_docs = "linter.missingDocs": Bool = false,
        "enable the 'missing documentation' linter";
}

// src/Lean/Linter/AmbiguousOpen.lean
slean_data::builtin_options! {
    namespace "Lean.Linter";
    init_fn_linter_ambiguous_open = "linter.ambiguousOpen": Bool = true,
        "if true, warn when the namespace of an `open` declaration could also refer to a namespace that is silently not opened, e.g. `open B` inside `namespace A` only opens `A.B` even if the namespace `B` exists as well";
}
