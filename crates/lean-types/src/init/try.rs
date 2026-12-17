//! Lean module `Init.Try`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Try.Config")]
#[derive(LeanInhabited, LeanConfig)]
#[lean(default = <Config as ConfigApi>::mk(true, true, false, lean_obj::Nat::from_u64(8), false, true, false, true, false))]
#[lean(proj = "Lean.Try.Config.main", of = "main")]
#[lean(proj = "Lean.Try.Config.name", of = "name")]
#[lean(proj = "Lean.Try.Config.targetOnly", of = "targetOnly")]
#[lean(proj = "Lean.Try.Config.max", of = "max")]
#[lean(proj = "Lean.Try.Config.missing", of = "missing")]
#[lean(proj = "Lean.Try.Config.only", of = "only")]
#[lean(proj = "Lean.Try.Config.harder", of = "harder")]
#[lean(proj = "Lean.Try.Config.merge", of = "merge")]
#[lean(proj = "Lean.Try.Config.wrapWithBy", of = "wrapWithBy")]
#[lean(arg = main, ty = bool)]
#[lean(arg = name, ty = bool)]
#[lean(arg = target_only, ty = bool)]
#[lean(arg = max, ty = lean_obj::Nat)]
#[lean(arg = missing, ty = bool)]
#[lean(arg = only, ty = bool)]
#[lean(arg = harder, ty = bool)]
#[lean(arg = merge, ty = bool)]
#[lean(arg = wrap_with_by, ty = bool)]
#[lean(struct_ctor = "Lean.Try.Config.mk")]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = lean_obj::Nat::from_u64(8))]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
pub struct Config {
    main: bool,
    name: bool,
    target_only: bool,
    max: lean_obj::Nat,
    missing: bool,
    only: bool,
    harder: bool,
    merge: bool,
    wrap_with_by: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
}
