//! Startup code of `Lean.Meta.Tactic.Grind.Attr` (`src/Lean/Meta/Tactic/Grind/Attr.lean`): its four
//! `builtin_initialize` blocks (`normExt`, `extensionMapRef`, `grindExt`, `liaExt`), as `initFn`s
//! (spec 002 FR24). Ported by kernel perf (the init steps of the modules the finish line swapped
//! whole).

use crate::core::rt::names::name;
use lean_obj::Obj;
use lean_types::init::prelude::Name;

type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;

/// `builtin_initialize normExt : SimpExtension ← mkSimpExt`: its `initFn` (the extension named by
/// `decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.2724751884._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_norm_ext() -> IoResult {
    crate::simp::simp_theorems::exports::mk_simp_ext(name(&["Lean", "Meta", "Grind", "normExt"]))
}

/// `builtin_initialize extensionMapRef : IO.Ref ExtensionMap ← IO.mkRef {}`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.420965636._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_extension_map_ref() -> IoResult {
    use slean_rt::containers::hash_map::HashMapExt as _;
    let empty = lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty.into_obj())
        .as_obj()
        .clone())
}

/// `builtin_initialize grindExt : Extension ← registerAttr `grind`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.793357512._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_grind_ext() -> IoResult {
    crate::grind::attr::register_attr(
        name(&["grind"]),
        name(&["Lean", "Meta", "Grind", "grindExt"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize liaExt : Extension ← registerAttr `lia`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.4077740362._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lia_ext() -> IoResult {
    crate::grind::attr::register_attr(name(&["lia"]), name(&["Lean", "Meta", "Grind", "liaExt"]))
        .map(lean_obj::Value::into_obj)
}
