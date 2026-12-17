//! Lean module `Lake.Load.Lean.Elab`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lake.Load.Lean.Elab.0.Lake.ConfigTrace")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "idx", get = idx, ty = lean_obj::Nat)]
#[lean(field = "name", get = name, ty = crate::init::prelude::Name)]
#[lean(field = "platform", get = platform, ty = lean_obj::LString)]
#[lean(field = "leanHash", get = lean_hash, ty = lean_obj::LString)]
#[lean(field = "configHash", get = config_hash, ty = u64, via = crate::lake::build::trace::HashJson)]
#[lean(field = "options", get = options, ty = lean_obj::Obj, cast = crate::lean_std::data::tree_map::basic::TreeMap<crate::init::prelude::Name, lean_obj::LString>)]
#[lean(mk = <ConfigTrace as ConfigTraceApi>::mk(idx, name, platform, lean_hash, config_hash, options))]
pub struct ConfigTrace {
    idx: lean_obj::Nat,
    name: crate::init::prelude::Name,
    platform: lean_obj::LString,
    lean_hash: lean_obj::LString,
    config_hash: u64,
    options: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConfigTrace;
}
