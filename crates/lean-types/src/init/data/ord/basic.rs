//! Lean module `Init.Data.Ord.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Ord", trivial)]
pub struct Ord<T0> {
    compare: lean_obj::Obj,
}

#[lean_obj::lean_enum("Ordering")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = crate::init::data::ord::basic::Ordering::Lt)]
pub enum Ordering {
    Lt,
    Eq,
    Gt,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Ord<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
