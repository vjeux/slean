//! Lean module `Lean.Util.PPExt`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.FormatWithInfos")]
pub struct FormatWithInfos {
    fmt_: crate::init::data::format::basic::Format,
    infos: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::lean::elab::info_tree::types::Info,
    >,
}

#[lean_obj::lean_struct("Lean.PPFns")]
pub struct PPFns {
    pp_expr_with_infos: lean_obj::Obj,
    pp_const_name_with_infos: lean_obj::Obj,
    pp_term: lean_obj::Obj,
    pp_level: lean_obj::Obj,
    pp_goal: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FormatWithInfos;
    pub struct PPFns;
}
