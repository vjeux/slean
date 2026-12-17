//! Lean module `Init.Core`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("EmptyCollection", trivial)]
pub struct EmptyCollection<T0> {
    empty_collection: T0,
}

#[lean_obj::lean_struct("ForIn", trivial)]
pub struct ForIn<T0, T1> {
    for_in: lean_obj::Obj,
}

#[lean_obj::lean_struct("ForIn'", trivial)]
pub struct ForIn_<T0, T1> {
    #[lean("forIn'")]
    for_in_prime: lean_obj::Obj,
}

#[lean_obj::lean_enum("ForInStep")]
#[lean(skip(Elim))]
pub enum ForInStep<T0> {
    Done(T0),
    Yield(T0),
}

#[lean_obj::lean_struct("Insert", trivial)]
pub struct Insert<T1> {
    insert: lean_obj::Obj,
}

#[lean_obj::lean_struct("NonScalar", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <NonScalar as NonScalarApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct NonScalar {
    val: lean_obj::Nat,
}

#[lean_obj::lean_struct("PNonScalar", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <PNonScalar as PNonScalarApi>::mk(lean_obj::Nat::from_u64(0)))]
pub struct PNonScalar {
    v: lean_obj::Nat,
}

#[lean_obj::lean_struct("Sigma")]
pub struct Sigma<T0, T1> {
    fst: T0,
    snd: T1,
}

#[lean_obj::lean_enum("Sum")]
#[derive(LeanBEq, LeanDecidableEq)]
#[lean(skip(BEq), skip(DecidableEq), skip(Elim))]
pub enum Sum<T0, T1> {
    Inl { val: T0 },
    Inr { val: T1 },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EmptyCollection<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ForIn<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct ForIn_<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct ForInStep<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Insert<T1>(core::marker::PhantomData<fn() -> (T1,)>);
    pub struct NonScalar;
    pub struct PNonScalar;
    pub struct Sigma<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Sum<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
