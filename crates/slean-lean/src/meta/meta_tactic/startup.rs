//! The startup code of the `Meta.Tactic` modules in this crate: Intro's `tactic.hygienic` option
//! and the trace classes of Induction, Injection and Subst (moved with their modules from
//! slean-tactic: a module's globals belong to one crate).

#[allow(unused_imports)]
use crate::meta::startup::*;

// src/Lean/Meta/Tactic/Intro.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Intro.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Intro.3089346791._hygCtx._hyg.4", io, boxed)] init_fn_tactic_hygienic = "tactic.hygienic": Bool = true,
        "make sure tactics are hygienic";
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Induction"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Induction.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Induction.2221195325._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_induction = 2221195325: "Meta.Tactic.induction", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Injection"];
    namespace [];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Injection.0.initFn._@.Lean.Meta.Tactic.Injection.1583609249._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_injection = 1583609249: "Meta.Tactic.injection", false;
}

crate::builtin_trace_classes! {
    module ["Lean", "Meta", "Tactic", "Subst"];
    namespace ["Lean", "Meta"];
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Subst.0.Lean.Meta.initFn._@.Lean.Meta.Tactic.Subst.1630641459._hygCtx._hyg.2", io, boxed, types(ret = "()"))] init_fn_meta_tactic_subst = 1630641459: "Meta.Tactic.subst", false;
}
