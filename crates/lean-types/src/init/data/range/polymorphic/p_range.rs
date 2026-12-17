//! Lean module `Init.Data.Range.Polymorphic.PRange`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Rcc")]
#[derive(LeanDecidableEq)]
#[lean(skip(DecidableEq))]
pub struct Rcc<T0> {
    lower: T0,
    upper: T0,
}

#[lean_obj::lean_struct("Std.Rci", trivial)]
#[derive(LeanDecidableEq)]
pub struct Rci<T0> {
    lower: T0,
}

#[lean_obj::lean_struct("Std.Rco")]
#[derive(LeanDecidableEq)]
#[lean(skip(DecidableEq))]
pub struct Rco<T0> {
    lower: T0,
    upper: T0,
}

#[lean_obj::lean_struct("Std.Ric", trivial)]
#[derive(LeanDecidableEq)]
pub struct Ric<T0> {
    upper: T0,
}

#[lean_obj::lean_enum("Std.Rii", structure)]
#[derive(LeanDecidableEq)]
#[lean(skip(DecidableEq))]
pub enum Rii<T0> {
    #[lean(fn = mk_)]
    Mk,
}

#[lean_obj::lean_struct("Std.Rio", trivial)]
#[derive(LeanDecidableEq)]
pub struct Rio<T0> {
    upper: T0,
}

#[lean_obj::lean_struct("Std.Roc")]
#[derive(LeanDecidableEq)]
#[lean(skip(DecidableEq))]
pub struct Roc<T0> {
    lower: T0,
    upper: T0,
}

#[lean_obj::lean_struct("Std.Roi", trivial)]
#[derive(LeanDecidableEq)]
pub struct Roi<T0> {
    lower: T0,
}

#[lean_obj::lean_struct("Std.Roo")]
#[derive(LeanDecidableEq)]
#[lean(skip(DecidableEq))]
pub struct Roo<T0> {
    lower: T0,
    upper: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Rcc<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Rci<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Rco<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Ric<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Rii<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Rio<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Roc<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Roi<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Roo<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
