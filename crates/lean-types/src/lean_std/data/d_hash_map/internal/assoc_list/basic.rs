//! Lean module `Std.Data.DHashMap.Internal.AssocList.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.DHashMap.Internal.AssocList")]
#[lean(skip(Elim))]
pub enum AssocList<T0, T1> {
    Nil,
    Cons {
        key: T0,
        value: T1,
        tail: AssocList<T0, T1>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AssocList<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
