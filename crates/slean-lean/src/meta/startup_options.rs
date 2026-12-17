//! Startup code of `Lean.Meta.ExprDefEq`, `Lean.Meta.PPGoal` and `Lean.Meta.WHNF`: their
//! `register_builtin_option`s' `initFn`s, their trace classes' and `ExprDefEq`'s exception ids'.
//! Ported by compiler-ir for elaborator core (the coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// A `builtin_initialize registerTraceClass …` block's `initFn`: each class, with `ref :=
/// decl_name%`, the `initFn`'s own hygienic name.
fn trace_classes(module: &[&str], ctx: u64, classes: &[(&str, bool)]) -> Result<Obj, IoError> {
    let r =
        crate::core::rt::names::hygienic_private_name(module, &["Lean", "Meta", "initFn"], ctx, 2);
    for (class, inherited) in classes {
        let parts: Vec<&str> = class.split('.').collect();
        crate::data::util::trace::register_trace_class(
            lean_obj::Shared::new(crate::core::rt::names::name(&parts)).into_inner(),
            *inherited,
            r.clone(),
        )?;
    }
    Ok(Obj::boxed(0))
}

// src/Lean/Meta/ExprDefEq.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.3184283097._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_lazy_proj_delta = "backward.isDefEq.lazyProjDelta": Bool = true,
        "use lazy delta reduction when solving unification constrains of the form `(f a).i =?= (g b).i`";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.3626275840._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_lazy_whnf_core = "backward.isDefEq.lazyWhnfCore": Bool = true,
        "specifies transparency mode when normalizing constraints of the form `(f a).i =?= s`, if `true` only reducible definitions and instances are unfolded when reducing `f a`. Otherwise, the default setting is used";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.3774369566._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_respect_transparency = "backward.isDefEq.respectTransparency": Bool = true,
        "if true (the default), do not bump transparency to `.default` when checking whether implicit arguments are definitionally equal";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.2004534191._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_respect_transparency_types = "backward.isDefEq.respectTransparency.types": Bool = true,
        "if true, do not bump transparency to `.default` when checking whether the type of a metavariable matches the type of the term being assigned to it.";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.2115981163._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_implicit_bump = "backward.isDefEq.implicitBump": Bool = true,
        "if true, bump transparency to `.implicit` for non-instance implicit arguments, not just instance-implicit ones";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.1785608378._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_throw_on_stuck_after_app = "backward.isDefEq.throwOnStuckAfterApp": Bool = false,
        "if true, immediately throw a stuck exception";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.2877766863._hygCtx._hyg.4", io, boxed)] init_fn_backward_is_def_eq_respect_transparency_instance_search_types = "backward.isDefEq.respectTransparency.instanceSearchTypes": Bool = true,
        "if true, require assignments to instance metavariables to preserve the metavariable's\n  type up to `.instances` transparency during instance search";
    #[lean_obj::lean_export("_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.4012138160._hygCtx._hyg.4", io, boxed)] init_fn_trace_meta_is_def_eq_print_transparency = "trace.Meta.isDefEq.printTransparency": Bool = false,
        "if true, prefix `Meta.isDefEq` `=?=` trace messages with the current transparency level";
}

/// `builtin_initialize checkAssignmentExceptionId : InternalExceptionId ←
/// registerInternalExceptionId `checkAssignment`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignment.initFn._@.Lean.Meta.ExprDefEq.1872676577._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_check_assignment_exception_id()
-> Result<lean_types::lean::internal_exception_id::InternalExceptionId, IoError> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["checkAssignment"])).into_inner(),
    )
}

/// `builtin_initialize outOfScopeExceptionId : InternalExceptionId ← registerInternalExceptionId
/// `outOfScope`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.CheckAssignment.initFn._@.Lean.Meta.ExprDefEq.1623836216._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_out_of_scope_exception_id()
-> Result<lean_types::lean::internal_exception_id::InternalExceptionId, IoError> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["outOfScope"])).into_inner(),
    )
}

/// `ExprDefEq`'s `builtin_initialize registerTraceClass …` block: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.ExprDefEq.0.Lean.Meta.initFn._@.Lean.Meta.ExprDefEq.2987699203._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_expr_def_eq_trace_classes() -> Result<Obj, IoError> {
    trace_classes(
        &["Lean", "Meta", "ExprDefEq"],
        2987699203,
        &[
            ("Meta.isDefEq", false),
            ("Meta.isDefEq.stuck", false),
            ("Meta.isDefEq.stuckMVar", true),
            ("Meta.isDefEq.cache", false),
            ("Meta.isDefEq.foApprox", true),
            ("Meta.isDefEq.onFailure", true),
            ("Meta.isDefEq.constApprox", true),
            ("Meta.isDefEq.delta", false),
            ("Meta.isDefEq.delta.unfoldLeft", true),
            ("Meta.isDefEq.delta.unfoldRight", true),
            ("Meta.isDefEq.delta.unfoldLeftRight", true),
            ("Meta.isDefEq.assign", false),
            ("Meta.isDefEq.assign.checkTypes", true),
            ("Meta.isDefEq.assign.outOfScopeFVar", true),
            ("Meta.isDefEq.assign.beforeMkLambda", true),
            ("Meta.isDefEq.assign.typeError", true),
            ("Meta.isDefEq.assign.occursCheck", true),
            ("Meta.isDefEq.assign.readOnlyMVarWithBiggerLCtx", true),
            ("Meta.isDefEq.eta.struct", false),
            ("Meta.isDefEq.transparency", true),
        ],
    )
}

// src/Lean/Meta/PPGoal.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.4182071446._hygCtx._hyg.4", io, boxed)] init_fn_pp_aux_decls = "pp.auxDecls": Bool = false,
        "display auxiliary declarations used to compile recursive functions";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.3119699492._hygCtx._hyg.4", io, boxed)] init_fn_pp_implementation_detail_hyps = "pp.implementationDetailHyps": Bool = false,
        "display implementation detail hypotheses in the local context";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.3613105029._hygCtx._hyg.4", io, boxed)] init_fn_pp_inaccessible_names = "pp.inaccessibleNames": Bool = true,
        "display inaccessible declarations in the local context";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.3896890698._hygCtx._hyg.4", io, boxed)] init_fn_pp_show_let_values = "pp.showLetValues": Bool = false,
        "always display let-declaration values in the info view";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.1112997472._hygCtx._hyg.4", io, boxed)] init_fn_pp_show_let_values_threshold = "pp.showLetValues.threshold": Nat = 0,
        "when `pp.showLetValues` is false, the maximum size of a term allowed before it is replaced by `⋯`";
    #[lean_obj::lean_export("_private.Lean.Meta.PPGoal.0.Lean.Meta.initFn._@.Lean.Meta.PPGoal.3655794009._hygCtx._hyg.4", io, boxed)] init_fn_pp_show_let_values_tactic_threshold = "pp.showLetValues.tactic.threshold": Nat = 255,
        "when `pp.showLetValues` is false, the maximum size of a term allowed before it is replaced by `⋯`, for tactic goals";
}

// src/Lean/Meta/WHNF.lean
crate::builtin_options! {
    namespace "Lean.Meta";
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.initFn._@.Lean.Meta.WHNF.490471668._hygCtx._hyg.4", io, boxed)] init_fn_smart_unfolding = "smartUnfolding": Bool = true,
        "when computing weak head normal form, use auxiliary definition created for functions defined by structural recursion";
    #[lean_obj::lean_export("_private.Lean.Meta.WHNF.0.Lean.Meta.initFn._@.Lean.Meta.WHNF.3398099200._hygCtx._hyg.4", io, boxed)] init_fn_backward_whnf_reducible_class_field = "backward.whnf.reducibleClassField": Bool = true,
        "enables better support for unfolding type class fields marked as `[reducible]`";
}

/// `WHNF`'s `builtin_initialize registerTraceClass `Meta.whnf; …` block: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.WHNF.0.Lean.Meta.initFn._@.Lean.Meta.WHNF.4215588442._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_whnf_trace_classes() -> Result<Obj, IoError> {
    trace_classes(
        &["Lean", "Meta", "WHNF"],
        4215588442,
        &[
            ("Meta.whnf", false),
            ("Meta.isDefEq.whnf.reduceBinOp", false),
        ],
    )
}
