//! Startup code of `Lean.Elab.Tactic.BoolToPropSimps` and `Lean.Elab.Tactic.TreeTacAttr`
//! (`src/Lean/Elab/Tactic/{BoolToPropSimps,TreeTacAttr}.lean`): each module's one
//! `builtin_initialize … ← registerSimpAttr …`, whose `initFn` registers the simp attribute (`ref :=
//! decl_name%`, the extension's constant). Ported by compiler-ir for tactics (the coordinator's
//! startup work).

use lean_types::init::system::io_error::Error as IoError;

fn register_simp_attr(attr: &[&str], descr: &str, r: &[&str]) -> Result<lean_obj::Obj, IoError> {
    crate::simp::attr::exports::register_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(attr)).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new(descr)).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(r)).into_inner(),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize bool_to_prop : Lean.Meta.SimpExtension ← Lean.Meta.registerSimpAttr
/// `bool_to_prop "…"` (`namespace Lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.BoolToPropSimps.0.Lean.initFn._@.Lean.Elab.Tactic.BoolToPropSimps.428426324._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_bool_to_prop() -> Result<lean_obj::Obj, IoError> {
    register_simp_attr(
        &["bool_to_prop"],
        "simp lemmas converting boolean expressions in terms of `decide` into propositional statements",
        &["Lean", "bool_to_prop"],
    )
}

/// `builtin_initialize treeTacExt : SimpExtension ← registerSimpAttr `Std.Internal.tree_tac "…"`
/// (`namespace Std.Internal`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.TreeTacAttr.0.Std.Internal.initFn._@.Lean.Elab.Tactic.TreeTacAttr.1721268732._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_tree_tac_ext() -> Result<lean_obj::Obj, IoError> {
    register_simp_attr(
        &["Std", "Internal", "tree_tac"],
        "simp theorems used by internal DTreeMap lemmas",
        &["Std", "Internal", "treeTacExt"],
    )
}
