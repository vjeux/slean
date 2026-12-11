//! Startup code of `Lean.Meta.Match.Match` (`src/Lean/Meta/Match/Match.lean`): its
//! `register_builtin_option`s' `initFn`s and its trace classes'. Ported by compiler-ir for
//! meta-match (the coordinator's startup work).

slean_data::builtin_options! {
    namespace "Lean.Meta.Match";
    init_fn_backward_match_sparse_cases = "backward.match.sparseCases": Bool = true,
        "if true (the default), generate and use sparse case constructs when splitting inductive\n    types. In some cases this will prevent Lean from noticing that a match statement is complete\n    because it performs less case-splitting for the unreachable case. In this case, give explicit\n    patterns to perform the deeper split with `by contradiction` as the right-hand side.\n     ,";
    init_fn_backward_match_row_major = "backward.match.rowMajor": Bool = true,
        "If true (the default), match compilation will split the discrimnants based on position of the first constructor pattern in the first alternative. If false, it splits them from left to right, which can lead to unnecessary code bloat.";
    init_fn_match_max_counter_examples = "match.maxCounterExamples": Nat = 5,
        "Maximum number of missing-case counter-examples to generate. When this limit is reached, the match compiler stops exploring further case splits for counter-example generation. Increase if you need to see all missing cases.";
    init_fn_bootstrap_gen_matcher_code = "bootstrap.genMatcherCode": Bool = true,
        "disable code generation for auxiliary matcher function";
}

/// `builtin_initialize registerTraceClass `Meta.Match.match; …debug; …unify` (`namespace
/// Lean.Meta`): its `initFn`.
pub fn init_fn_trace_classes() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Meta", "Match", "Match"],
        &["Lean", "Meta", "initFn"],
        1562246840,
        2,
    );
    for last in ["match", "debug", "unify"] {
        lean_calls::lean::util::trace::register_trace_class(
            lean_obj::Shared::new(slean_core::rt::names::name(&["Meta", "Match", last]))
                .into_inner(),
            false,
            r.clone(),
        )?;
    }
    Ok(lean_obj::Obj::boxed(0))
}
