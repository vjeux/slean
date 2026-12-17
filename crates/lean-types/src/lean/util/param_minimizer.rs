//! Lean module `Lean.Util.ParamMinimizer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Util.ParamMinimizer.Result")]
pub struct Result {
    #[lean(scalar = u8)]
    status: Status,
    param_mask: lean_obj::LArray<crate::Boxed<bool>>,
    num_calls: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Util.ParamMinimizer.Status")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::util::param_minimizer::Status::Missing)]
pub enum Status {
    Missing,
    Approx,
    Precise,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Result;
}
