//! Lean module `Std.Http.Data.Body.Empty`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Http.Body.Empty", structure)]
#[derive(LeanBEq, LeanInhabited)]
#[lean(skip(BEq), skip(Inhabited))]
#[lean(default = <Empty as EmptyApi>::mk_())]
pub enum Empty {
    #[lean(fn = mk_)]
    Mk,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Empty;
}
