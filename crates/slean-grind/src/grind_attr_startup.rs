//! Startup code of `Lean.Meta.Tactic.Grind.Attr` (`src/Lean/Meta/Tactic/Grind/Attr.lean`): its four
//! `builtin_initialize` blocks (`normExt`, `extensionMapRef`, `grindExt`, `liaExt`), as `initFn`s
//! (spec 002 FR24). Ported by kernel perf (the init steps of the modules the finish line swapped
//! whole).

use lean_obj::{LString, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};

type IoResult = Result<Obj, lean_types::init::system::io_error::Error>;

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `builtin_initialize normExt : SimpExtension ← mkSimpExt`: its `initFn` (the extension named by
/// `decl_name%`).
pub fn init_fn_norm_ext() -> IoResult {
    lean_calls::lean::meta::tactic::simp::simp_theorems::mk_simp_ext(name(&[
        "Lean", "Meta", "Grind", "normExt",
    ]))
}

/// `builtin_initialize extensionMapRef : IO.Ref ExtensionMap ← IO.mkRef {}`: its `initFn`.
pub fn init_fn_extension_map_ref() -> IoResult {
    use lean_containers::hash_map::HashMapExt as _;
    let empty = lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::empty();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty.into_obj())
        .as_obj()
        .clone())
}

/// `builtin_initialize grindExt : Extension ← registerAttr `grind`: its `initFn`.
pub fn init_fn_grind_ext() -> IoResult {
    lean_calls::lean::meta::tactic::grind::attr::register_attr(
        name(&["grind"]),
        name(&["Lean", "Meta", "Grind", "grindExt"]),
    )
    .map(lean_obj::Value::into_obj)
}

/// `builtin_initialize liaExt : Extension ← registerAttr `lia`: its `initFn`.
pub fn init_fn_lia_ext() -> IoResult {
    lean_calls::lean::meta::tactic::grind::attr::register_attr(
        name(&["lia"]),
        name(&["Lean", "Meta", "Grind", "liaExt"]),
    )
    .map(lean_obj::Value::into_obj)
}
