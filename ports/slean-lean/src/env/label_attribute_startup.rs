//! Startup code of `Lean.LabelAttribute` (`src/Lean/LabelAttribute.lean`): `builtin_initialize
//! labelExtensionMapRef : IO.Ref LabelExtensionMap ← IO.mkRef {}`, its `initFn` (spec 002 FR24).
//! Ported by kernel perf for olean/db (the all-Rust finish line's init steps); the module's
//! `by exact decl_name%` defaults are its generated constants.

use lean_obj::Obj;

/// `builtin_initialize labelExtensionMapRef : IO.Ref LabelExtensionMap ← IO.mkRef {}`: its
/// `initFn` (`{}` the empty `Std.HashMap Name LabelExtension`).
#[lean_obj::lean_export(
    "_private.Lean.LabelAttribute.0.Lean.initFn._@.Lean.LabelAttribute.897315755._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_label_extension_map_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::hash_map::HashMapExt as _;
    let empty = lean_types::lean_std::data::hash_map::basic::HashMap::<
        lean_types::init::prelude::Name,
        Obj,
    >::empty();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty.into_obj())
        .as_obj()
        .clone())
}
