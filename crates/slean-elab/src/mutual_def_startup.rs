//! Startup code of `Lean.Elab.MutualDef` (`src/Lean/Elab/MutualDef.lean`): its
//! `register_builtin_option` blocks' `initFn`s (each registers the option and returns it; `ref :=
//! decl_name%`, the option's `Lean.Elab.Term.…` constant) and its trace classes'. Ported by
//! compiler-ir for elab-decl (the coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;

macro_rules! term_bool_options {
    ($($init:ident = $name:literal, $def:literal, $descr:literal;)*) => {$(
        #[doc = concat!("`register_builtin_option ", $name, " : Bool` (`namespace Lean.Elab.Term`).")]
        pub fn $init() -> Result<LeanOption<Obj>, IoError> {
            let parts: Vec<&str> = $name.split('.').collect();
            let mut r = vec!["Lean", "Elab", "Term"];
            r.extend_from_slice(&parts);
            slean_data::data::options::register_builtin_bool_option(
                slean_core::rt::names::name(&parts),
                $def,
                $descr,
                slean_core::rt::names::name(&r),
            )
        }
    )*};
}

term_bool_options! {
    init_fn_deprecated_old_section_vars = "deprecated.oldSectionVars", false,
        "re-enable deprecated behavior of including exactly the section variables used in a declaration";
    init_fn_linter_unused_section_vars = "linter.unusedSectionVars", true,
        "enable the 'unused section variables in theorem body' linter";
    init_fn_debug_proof_as_sorry = "debug.proofAsSorry", false,
        "replace the bodies (proofs) of theorems with `sorry`";
    init_fn_warn_class_def_reducibility = "warn.classDefReducibility", true,
        "warn when a `def` of class type is not marked `@[reducible]`, `@[instance_reducible]`, or `@[implicit_reducible]`";
    init_fn_warn_expose_on_private = "warn.exposeOnPrivate", true,
        "warn about uses of `@[expose]` on private declarations";
    init_fn_warn_redundant_expose = "warn.redundantExpose", true,
        "warn about redundant `@[expose]`/`@[no_expose]` attributes";
}

/// `builtin_initialize registerTraceClass `Meta.instantiateMVars` (`namespace Lean.Elab`): its
/// `initFn`.
pub fn init_fn_meta_instantiate_mvars_trace() -> Result<Obj, IoError> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "MutualDef"],
        &["Lean", "Elab", "initFn"],
        109142874,
        2,
    );
    lean_calls::lean::util::trace::register_trace_class(
        lean_obj::Shared::new(slean_core::rt::names::name(&["Meta", "instantiateMVars"]))
            .into_inner(),
        false,
        r,
    )
}

/// `builtin_initialize registerTraceClass `Elab.definition.mkClosure; …header; …value`
/// (`namespace Lean.Elab.Command`): its `initFn`.
pub fn init_fn_elab_definition_traces() -> Result<Obj, IoError> {
    let r = slean_core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "MutualDef"],
        &["Lean", "Elab", "Command", "initFn"],
        3514833330,
        2,
    );
    for last in ["mkClosure", "header", "value"] {
        lean_calls::lean::util::trace::register_trace_class(
            lean_obj::Shared::new(slean_core::rt::names::name(&["Elab", "definition", last]))
                .into_inner(),
            false,
            r.clone(),
        )?;
    }
    Ok(Obj::boxed(0))
}
