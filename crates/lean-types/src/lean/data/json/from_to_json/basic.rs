//! Lean module `Lean.Data.Json.FromToJson.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.FromJson", trivial)]
pub struct FromJson<T0> {
    #[lean("fromJson?")]
    from_json_q: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.ToJson", trivial)]
pub struct ToJson<T0> {
    to_json: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct FromJson<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ToJson<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
