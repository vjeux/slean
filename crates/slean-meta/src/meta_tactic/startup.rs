//! The startup code of the `Meta.Tactic` modules in this crate: Intro's `tactic.hygienic` option
//! and the trace classes of Induction, Injection and Subst (moved with their modules from
//! slean-tactic: a module's globals belong to one crate).

#[allow(unused_imports)]
use crate::startup::*;

// src/Lean/Meta/Tactic/Intro.lean
slean_data::builtin_options! {
    namespace "Lean.Meta";
    init_fn_tactic_hygienic = "tactic.hygienic": Bool = true,
        "make sure tactics are hygienic";
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Induction"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_induction = 2221195325: "Meta.Tactic.induction", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Injection"];
    namespace [];
    init_fn_meta_tactic_injection = 1583609249: "Meta.Tactic.injection", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Subst"];
    namespace ["Lean", "Meta"];
    init_fn_meta_tactic_subst = 1630641459: "Meta.Tactic.subst", false;
}
