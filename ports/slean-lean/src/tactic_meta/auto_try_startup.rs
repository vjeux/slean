//! Startup code of `Lean.Elab.Tactic.AutoTry` (`src/Lean/Elab/Tactic/AutoTry.lean`): its
//! `register_builtin_option`s' `initFn`s (the deprecated `tactic.tryOnEmptyBy` alias aside) and
//! its trace class'. Ported by compiler-ir for tactic-meta (the coordinator's startup work).

crate::builtin_options! {
    namespace "Lean.Elab.Tactic.AutoTry";
    private "Lean.Elab.Tactic.AutoTry";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.3400009768._hygCtx._hyg.4", io, boxed)] init_fn_auto_try_on_empty_proof = "autoTry.onEmptyProof": Bool = false,
        "run `try?` on empty proofs and empty subproofs and report any suggestions";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.419759358._hygCtx._hyg.4", io, boxed)] init_fn_auto_try_on_unsolved_goal = "autoTry.onUnsolvedGoal": Bool = false,
        "run `try?` on each proof or subproof that left a goal unsolved and report any suggestions";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.3925664777._hygCtx._hyg.4", io, boxed)] init_fn_auto_try_on_sorry = "autoTry.onSorry": Bool = false,
        "run `try?` on each `sorry` tactic and report any suggestions";
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.1514339415._hygCtx._hyg.4", io, boxed)] init_fn_debug_auto_try_show_edits = "debug.autoTry.showEdits": Bool = false,
        "if set, autoTry logs an info message per emitted suggestion showing the edit's source range and the literal replacement text (for testing the widget data)";
}

/// `builtin_initialize registerTraceClass `autoTry`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.938150806._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_auto_try_trace_class()
-> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Tactic", "AutoTry"],
        &["Lean", "Elab", "Tactic", "AutoTry", "initFn"],
        938150806,
        2,
    );
    crate::data::util::trace::register_trace_class(
        lean_obj::Shared::new(crate::core::rt::names::name(&["autoTry"])).into_inner(),
        false,
        r,
    )
}

/// `register_builtin_option tactic.tryOnEmptyBy : Bool` (`namespace Lean.Elab.Tactic.AutoTry`;
/// deprecated since 2026-06-29): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.AutoTry.0.Lean.Elab.Tactic.AutoTry.initFn._@.Lean.Elab.Tactic.AutoTry.1181904795._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_tactic_try_on_empty_by() -> Result<
    lean_types::lean::data::options::Option<lean_obj::Obj>,
    lean_types::init::system::io_error::Error,
> {
    crate::data::data::options::register_builtin_bool_option_deprecated(
        crate::data::data::options::name("tactic.tryOnEmptyBy"),
        false,
        "deprecated alias for `autoTry.onEmptyProof`",
        crate::data::data::options::private_name(
            "Lean.Elab.Tactic.AutoTry",
            "Lean.Elab.Tactic.AutoTry.tactic.tryOnEmptyBy",
        ),
        "2026-06-29",
        Some("use `autoTry.onEmptyProof` instead"),
    )
}
