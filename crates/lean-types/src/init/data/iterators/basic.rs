//! Lean module `Init.Data.Iterators.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Std.Iter", trivial)]
pub struct Iter<T0, T1> {
    internal_state: T0,
}

#[lean_obj::lean_struct("Std.IterM", trivial)]
pub struct IterM<T0, T1, T2> {
    internal_state: T0,
}

#[lean_obj::lean_enum("Std.IterStep")]
#[lean(skip(Elim))]
pub enum IterStep<T0, T1> {
    Yield { it: T0, out: T1 },
    Skip { it: T0 },
    Done,
}

#[lean_obj::lean_struct("Std.Iterator", trivial)]
pub struct Iterator<T0, T1> {
    step: lean_obj::Obj,
}

/// The fields of [`FinitenessRelation`] (`Std.Iterators.FinitenessRelation`), borrowed.
pub struct FinitenessRelationView<'a, T0, T1, T2> {
    #[doc(hidden)]
    pub _p: core::marker::PhantomData<&'a (T0, T1, T2)>,
}

impl<T0: lean_obj::Value, T1: lean_obj::Value, T2: lean_obj::Value> lean_obj::Kind
    for kinds::FinitenessRelation<T0, T1, T2>
{
    type View<'a> = FinitenessRelationView<'a, T0, T1, T2>;
    fn view(o: &lean_obj::Obj) -> FinitenessRelationView<'_, T0, T1, T2> {
        let c = ();
        assert!(
            o.unbox() == Some(0),
            "FinitenessRelation: not a FinitenessRelation: {o:?}"
        );
        FinitenessRelationView {
            _p: {
                let _ = c;
                core::marker::PhantomData
            },
        }
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(0)
    }
}

/// `Std.Iterators.FinitenessRelation`
pub type FinitenessRelation<T0, T1, T2> = lean_obj::Lean<kinds::FinitenessRelation<T0, T1, T2>>;

/// Constructor, fields and updates of [`FinitenessRelation`].
pub trait FinitenessRelationApi<T0, T1, T2>: Sized {
    /// `Std.Iterators.FinitenessRelation.mk`
    fn mk() -> Self;
}

impl<T0: lean_obj::Value, T1: lean_obj::Value, T2: lean_obj::Value>
    FinitenessRelationApi<T0, T1, T2> for FinitenessRelation<T0, T1, T2>
{
    fn mk() -> Self {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed(0))
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Iter<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct IterM<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct IterStep<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct Iterator<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
    pub struct FinitenessRelation<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
}
