//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.1048975768._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_1048975768() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.do.match"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            1048975768,
            2,
        ),
    )
}

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.14640500._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_14640500() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.do"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            14640500,
            2,
        ),
    )
}

/// `src/Lean/Elab/Do/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.2778424898._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_2778424898() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.do.step"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Do", "Basic"],
            &["Lean", "Elab", "Do", "initFn"],
            2778424898,
            2,
        ),
    )
}

/// Registers a `do` element elaborator for the given syntax node kind.
///
/// A `do` element elaborator should have type `DoElab` (which is
/// `Lean.Syntax → DoElemCont → DoElabM Expr`), i.e. should take syntax of the given syntax node kind
/// and a `DoElemCont` as parameters and produce an expression.
///
/// When elaborating a `do` block `do e; rest`, the elaborator for `e` is invoked with the syntax of `e`
/// and the `DoElemCont` representing `rest`.
///
/// The `elab_rules` and `elab` commands should usually be preferred over using this attribute
/// directly.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Do.doElemElabAttribute",
    lean_src = "Lean/Elab/Do/Basic.lean:933",
    doc,
    doc_end = "\n",
    range = "933:0-947:102",
    selection = "947:19-947:38"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.Basic.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.Basic.3836101110._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_do_elem_elab_attribute() -> Result<Obj, IoError> {
    crate::elab_decl::do_::basic::mk_do_elem_elab_attribute_unsafe(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Do",
            "doElemElabAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// Registers a `ControlInfo` inference handler for the given `doElem` syntax node kind.
///
/// A handler should have type `ControlInfoHandler` (i.e. `DoElem → TermElabM ControlInfo`).
/// For pure handlers, use `fun stx => return ControlInfo.pure`.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Do.controlInfoElemAttribute",
    lean_src = "Lean/Elab/Do/InferControlInfo.lean:118",
    doc,
    doc_end = "\n",
    range = "118:0-126:39",
    selection = "125:19-125:43"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Do.InferControlInfo.0.Lean.Elab.Do.initFn._@.Lean.Elab.Do.InferControlInfo.1357362724._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_control_info_elem_attribute() -> Result<Obj, IoError> {
    crate::elab_decl::do_::infer_control_info::mk_control_info_elem_attribute_unsafe(
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Do",
            "controlInfoElemAttribute",
        ]))
        .into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}
