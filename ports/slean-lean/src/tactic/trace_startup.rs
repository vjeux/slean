//! Startup code of this crate's modules (spec 002 FR24): their `registerTraceClass` `initFn`s
//! (`ref := decl_name%`, the initFn's own name). Ported by compiler-ir (the coordinator's startup
//! assignment of Dec 11).

use crate::core::rt::names::hygienic_private_name;
use crate::core::rt::trace::register_trace_classes;
use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use slean_base::names::NameLit;

/// `src/Lean/Elab/Tactic/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Basic.3237160090._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_3237160090() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.tactic"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Basic"],
            &["Lean", "Elab", "Tactic", "initFn"],
            3237160090,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Basic.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Basic.778036212._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_basic_778036212() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.tactic.backtrack"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Basic"],
            &["Lean", "Elab", "Tactic", "initFn"],
            778036212,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Induction.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Induction.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Induction.1722949572._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_induction_1722949572() -> Result<Obj, IoError> {
    register_trace_classes(
        &[
            (name!("Elab.cases"), false),
            (name!("Elab.induction"), false),
        ],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Induction"],
            &["Lean", "Elab", "Tactic", "initFn"],
            1722949572,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Monotonicity.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Monotonicity.0.initFn._@.Lean.Elab.Tactic.Monotonicity.67824763._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_monotonicity_67824763() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Elab.Tactic.monotonicity"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Monotonicity"],
            &["initFn"],
            67824763,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/NormCast.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.initFn._@.Lean.Elab.Tactic.NormCast.1508164376._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_norm_cast_1508164376() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("Tactic.norm_cast"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "NormCast"],
            &["Lean", "Elab", "Tactic", "NormCast", "initFn"],
            1508164376,
            2,
        ),
    )
}

/// `src/Lean/Elab/Tactic/Omega/Core.lean`'s `builtin_initialize registerTraceClass …`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Omega.Core.0.Lean.Elab.Tactic.Omega.initFn._@.Lean.Elab.Tactic.Omega.Core.3193685152._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_trace_core_3193685152() -> Result<Obj, IoError> {
    register_trace_classes(
        &[(name!("omega"), false)],
        hygienic_private_name(
            &["Lean", "Elab", "Tactic", "Omega", "Core"],
            &["Lean", "Elab", "Tactic", "Omega", "initFn"],
            3193685152,
            2,
        ),
    )
}

/// Disables automatic fallback of this tactic macro/elaborator to other macros/elaborators of the same
/// syntax on failure. An elaborator that does not handle the given syntax should still signal this by
/// throwing `unsupportedSyntax`, which is not affected by this attribute.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Tactic.noFallbackAttr",
    lean_src = "Lean/Elab/Tactic/Basic.lean:150",
    doc,
    doc_end = "\n",
    range = "150:0-157:94",
    selection = "156:19-156:33"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Basic.661363189._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_no_fallback_attr() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let s = |v: NameLit| lean_obj::Shared::new(crate::data::names::of(v)).into_inner();
    crate::env::attributes::register_tag_attribute(
        s(name!("no_fallback")),
        lean_obj::Shared::new(lean_obj::LString::new(
            "disables automatic fallback on tactic macro/elab failure",
        ))
        .into_inner(),
        lean_obj::Shared::new(no_fallback_validate().into_obj()).into_inner(),
        s(name!("Lean.Elab.Tactic.noFallbackAttr")),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(0),
        AsyncMode::main_only(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `noFallbackAttr`'s `validate := fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._lam_0._@.Lean.Elab.Tactic.Basic.661363189._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_no_fallback_attr_lam_0(_decl: &Obj, _ctx: &Obj, _s: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(Obj::boxed(0)))
}

/// `src/Lean/Elab/Tactic/Omega/Frontend.lean`'s `builtin_initialize bitvec_to_nat : SimpExtension
/// ← registerSimpAttr `bitvec_to_nat "…"`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.initFn._@.Lean.Elab.Tactic.Omega.Frontend.4145254065._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_bitvec_to_nat() -> Result<Obj, IoError> {
    let s = |v: NameLit| lean_obj::Shared::new(crate::data::names::of(v)).into_inner();
    crate::simp::attr::exports::register_simp_attr(
        s(name!("bitvec_to_nat")),
        lean_obj::Shared::new(lean_obj::LString::new(
            "simp lemmas converting `BitVec` goals to `Nat` goals",
        ))
        .into_inner(),
        s(name!("Lean.Elab.Tactic.Omega.bitvec_to_nat")),
    )
    .map(lean_obj::Value::into_obj)
}

lean_obj::import! {
    pap fn no_fallback_validate() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Basic_0__Lean_Elab_Tactic_initFn___lam__0_00___x40_Lean_Elab_Tactic_Basic_661363189____hygCtx___hyg_2____boxed" / 4;
}

/// Registers a tactic elaborator for the given syntax node kind.
///
/// A tactic elaborator should have type `Lean.Elab.Tactic.Tactic` (which is
/// `Lean.Syntax → Lean.Elab.Tactic.TacticM Unit`), i.e. should take syntax of the given syntax
/// node kind as a parameter and alter the tactic state.
///
/// The `elab_rules` and `elab` commands should usually be preferred over using this attribute
/// directly.
#[lean_obj::builtin_doc(
    decl = "Lean.Elab.Tactic.tacticElabAttribute",
    lean_src = "Lean/Elab/Tactic/Basic.lean:136",
    doc,
    doc_end = "\n",
    range = "136:0-148:102",
    selection = "147:26-147:45"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Basic.0.Lean.Elab.Tactic.initFn._@.Lean.Elab.Tactic.Basic.1336121563._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_tactic_elab_attribute() -> Result<Obj, IoError> {
    let s = |p: &[&str]| lean_obj::Shared::new(crate::core::rt::names::name(p)).into_inner();
    crate::elab::util::mk_elab_attribute(
        s(&["builtin_tactic"]),
        s(&["tactic"]),
        s(&["Lean", "Parser", "Tactic"]),
        s(&["Lean", "Elab", "Tactic", "Tactic"]),
        lean_obj::Shared::new(lean_obj::LString::new("tactic")).into_inner(),
        s(&["Lean", "Elab", "Tactic", "tacticElabAttribute"]),
    )
    .map(lean_obj::Value::into_obj)
}
