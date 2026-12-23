//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Elab/Coinductive.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Coinductive.0.Lean.Elab.Command.initFn._@.Lean.Elab.Coinductive.793488904._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_coinductive_793488904() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.coinductive"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Coinductive"],
            &["Lean", "Elab", "Command", "initFn"],
            793488904,
            2,
        ),
    )
}

/// `src/Lean/Elab/MutualInductive.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualInductive.0.Lean.Elab.Command.initFn._@.Lean.Elab.MutualInductive.3220189436._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_mutual_inductive_3220189436() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.inductive"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "MutualInductive"],
            &["Lean", "Elab", "Command", "initFn"],
            3220189436,
            2,
        ),
    )
}

/// `src/Lean/Elab/Structure.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Structure.0.Lean.Elab.Command.initFn._@.Lean.Elab.Structure.771155504._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_structure_771155504() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.structure"), false),
            (name!("Elab.structure.resolutionOrder"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Structure"],
            &["Lean", "Elab", "Command", "initFn"],
            771155504,
            2,
        ),
    )
}

/// Marks a function as a computed field of an inductive.
///
/// Computed fields are specified in the with-block of an inductive type declaration. They can be used
/// to allow certain values to be computed only once at the time of construction and then later be
/// accessed immediately.
///
/// Example:
/// ```
/// inductive NatList where
///   | nil
///   | cons : Nat → NatList → NatList
/// with
///   @[computed_field] sum : NatList → Nat
///   | .nil => 0
///   | .cons x l => x + l.sum
///   @[computed_field] length : NatList → Nat
///   | .nil => 0
///   | .cons _ l => l.length + 1
/// ```
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.ComputedFields.computedFieldAttr",
    lean_src = "Lean/Elab/ComputedFields.lean:41",
    doc,
    doc_end = "\n",
    range = "41:0-66:102",
    selection = "63:19-63:36"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.ComputedFields.0.Lean.Elab.ComputedFields.initFn._@.Lean.Elab.ComputedFields.4242877025._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_computed_field_attr() -> Result<Obj, IoError> {
    crate::elab::trace_startup::register_tag_attribute(
        name!("computed_field"),
        "Marks a function as a computed field of an inductive",
        computed_field_validate(),
        name!("Lean.Elab.ComputedFields.computedFieldAttr"),
    )
}

/// `computedFieldAttr`'s `validate` (`initFn._lam_0`): ``unless (← getOptions).getBool
/// `elaboratingComputedFields do throwError "…"``.
#[lean_obj::lean_export(
    "_private.Lean.Elab.ComputedFields.0.Lean.Elab.ComputedFields.initFn._lam_0._@.Lean.Elab.ComputedFields.4242877025._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_computed_field_attr_lam_0(
    m: &mut lean_types::monad::CoreM<'_>,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    // `getOptions` at `CoreM`: `checkedOptions` (the original's panic inside a computation
    // recording its dependencies).
    let opts = crate::env::core_m_ops::checked_options(m.context());
    let on = crate::data::data::options::get_bool_q(
        &opts,
        &crate::core::rt::names::name(&["elaboratingComputedFields"]),
    )
    .unwrap_or(false);
    if !on {
        return crate::core::rt::monad_env::throw_error(
            m,
            crate::core::rt::message::of_str(
                "The `[computed_field]` attribute can only be used in the with-block of an inductive",
            ),
        );
    }
    Ok(Obj::boxed(0))
}

lean_obj::import! {
    pap fn computed_field_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_ComputedFields_0__Lean_Elab_ComputedFields_initFn___lam__0_00___x40_Lean_Elab_ComputedFields_4242877025____hygCtx___hyg_2____boxed" / 4;
}
