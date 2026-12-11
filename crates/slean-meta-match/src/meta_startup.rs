//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.Constructions.BRecOn Lean.Meta.Constructions.CasesOn
//! Lean.Meta.Constructions.NoConfusion Lean.Meta.IndPredBelow Lean.Meta.Match.MatchEqs
//! Lean.Meta.SizeOf

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "BRecOn"];
    namespace ["Lean"];
    init_fn_meta_mk_b_rec_on = 2304625798: "Meta.mkBRecOn", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "CasesOn"];
    namespace ["Lean"];
    init_fn_meta_mk_cases_on = 989523109: "Meta.mkCasesOn", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Constructions", "NoConfusion"];
    namespace ["Lean"];
    init_fn_meta_mk_no_confusion = 1240126624: "Meta.mkNoConfusion", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "IndPredBelow"];
    namespace ["Lean", "Meta", "IndPredBelow"];
    init_fn_meta_ind_pred_below_match = 3441964792: "Meta.IndPredBelow.match", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Match", "MatchEqs"];
    namespace ["Lean", "Meta", "Match"];
    init_fn_meta_match_match_eqs = 3248161880: "Meta.Match.matchEqs", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "SizeOf"];
    namespace ["Lean", "Meta"];
    init_fn_meta_size_of_loop = 726572898: "Meta.sizeOf.loop", false;
}
