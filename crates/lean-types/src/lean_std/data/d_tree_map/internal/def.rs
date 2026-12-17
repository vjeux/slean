//! Lean module `Std.Data.DTreeMap.Internal.Def`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.DTreeMap.Internal.Impl")]
#[lean(skip(Elim))]
pub enum Impl<T0, T1> {
    Inner {
        size: lean_obj::Nat,
        k: T0,
        v: T1,
        l: Impl<T0, T1>,
        r: Impl<T0, T1>,
    },
    Leaf,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Impl<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
