//! Startup code of this crate's Lean.Meta.* modules (Lean v4.36.0's sources under src/Lean/Meta,
//! Copyright their authors, Apache 2.0): their registerTraceClass, registerInternalExceptionId,
//! `IO.mkRef none` and registerSimpAttr `initFn`s, ported from source for the all-Rust link
//! (tactics, compiler-ir's Meta startup slice, each module's owner agreed). Modules:
//! Lean.Meta.AppBuilder Lean.Meta.Basic Lean.Meta.Check Lean.Meta.Closure
//! Lean.Meta.CongrTheorems Lean.Meta.DecLevel Lean.Meta.Eqns Lean.Meta.Injective
//! Lean.Meta.Instances Lean.Meta.LetToHave Lean.Meta.LevelDefEq Lean.Meta.MethodSpecs
//! Lean.Meta.MkIffOfInductiveProp Lean.Meta.UnificationHint Lean.Meta.WrapInstance

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "AppBuilder"];
    namespace ["Lean", "Meta"];
    init_fn_meta_app_builder_error = 902289040: "Meta.appBuilder.error", true;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Basic"];
    namespace ["Lean"];
    init_fn_meta_realize_const = 2682336532: "Meta.realizeConst", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Basic"];
    namespace ["Lean", "Meta"];
    init_fn_meta_debug = 4196696338: "Meta.debug", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Check"];
    namespace ["Lean", "Meta"];
    init_fn_meta_check = 395883478: "Meta.check", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Closure"];
    namespace ["Lean", "Meta"];
    init_fn_meta_closure = 210311863: "Meta.Closure", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "CongrTheorems"];
    namespace ["Lean", "Meta"];
    init_fn_congr_thm = 3482611248: "congr.thm", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "DecLevel"];
    namespace ["Lean", "Meta"];
    init_fn_meta_is_level_def_eq_step = 3263537904: "Meta.isLevelDefEq.step", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Eqns"];
    namespace ["Lean", "Meta"];
    init_fn_elab_definition_eqns = 3137104340: "Elab.definition.eqns", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Injective"];
    namespace ["Lean", "Meta"];
    init_fn_meta_injective = 4172903888: "Meta.injective", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "Instances"];
    namespace ["Lean", "Meta"];
    init_fn_meta_synth_order = 397728026: "Meta.synthOrder", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "LetToHave"];
    namespace ["Lean", "Meta"];
    init_fn_meta_let_to_have_debug = 1606831773: "Meta.letToHave.debug", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "LevelDefEq"];
    namespace ["Lean", "Meta"];
    init_fn_meta_is_level_def_eq_stuck = 1935786688: "Meta.isLevelDefEq.stuck", true;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "MethodSpecs"];
    namespace ["Lean"];
    init_fn_meta_method_specs = 2329740376: "Meta.MethodSpecs", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "MkIffOfInductiveProp"];
    namespace ["Lean", "Meta"];
    init_fn_meta_mk_iff_of_inductive_prop = 3649998058: "Meta.MkIffOfInductiveProp", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "UnificationHint"];
    namespace ["Lean", "Meta"];
    init_fn_meta_is_def_eq_hint = 2674080740: "Meta.isDefEq.hint", false;
}

slean_data::builtin_trace_classes! {
    module ["Lean", "Meta", "WrapInstance"];
    namespace ["Lean", "Meta"];
    init_fn_meta_wrap_instance = 3246864463: "Meta.wrapInstance", false;
}

/// `builtin_initialize … ← registerInternalExceptionId `isDefEqStuck` (Lean.Meta.Basic): its `initFn`.
pub fn init_fn_is_def_eq_stuck_exception_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    lean_calls::lean::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(slean_core::rt::names::name(&["isDefEqStuck"])).into_inner(),
    )
}

/// `builtin_initialize … ← registerSimpAttr `method_specs_simp` (Lean.Meta.MethodSpecs): its `initFn`.
pub fn init_fn_method_specs_simp_simp_attr()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    lean_calls::lean::meta::tactic::simp::attr::register_simp_attr(
        lean_obj::Shared::new(slean_core::rt::names::name(&["method_specs_simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simp lemma used to post-process the theorem created by `@[method_specs]`.\", Lean.Name.str._override(Lean.Name.str._override(Lean.Name.num._override(Lean.Name.str._override(Lean.Name.str._override(Lean.Name.str._override(Lean.Name.str._override(ctor_0[Lean.Name.anonymous._impl](), \"_private\"), \"Lean\"), \"Meta\"), \"MethodSpecs\"), 0), \"Lean\"), \"methodSpecsSimpExtension\"))")).into_inner(),
        lean_obj::Shared::new(slean_core::rt::names::name(&[""])).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}
