//! Lean module `Lean.Elab.ErrorUtils`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Elab.ErrorUtils.0.Lean.HasOxfordStrings")]
pub struct HasOxfordStrings<T0> {
    emp: T0,
    and: T0,
    comma: T0,
    comma_and: T0,
}

#[lean_obj::lean_struct("_private.Lean.Elab.ErrorUtils.0.Lean.HasPluralDefaults")]
pub struct HasPluralDefaults<T0> {
    singular: T0,
    plural: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct HasOxfordStrings<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct HasPluralDefaults<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
