//! Lean module `Lean.Fmt.Core.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.Assertion")]
pub struct Assertion {
    assertion: lean_obj::Obj,
    id: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Fmt.BEqCacheKey")]
pub struct BEqCacheKey<T0> {
    a_ptr: PtrKey<Doc<T0>>,
    b_ptr: PtrKey<Doc<T0>>,
}

#[lean_obj::lean_struct("Lean.Fmt.Fillable")]
pub struct Fillable<T0> {
    v: T0,
    allow_fill: bool,
}

#[lean_obj::lean_struct("Lean.Fmt.PtrKey")]
pub struct PtrKey<T0> {
    ptr: usize,
    v: T0,
}

/// `Lean.Fmt.Doc` (computed-field inductive, tag 0..=15; `failure` is boxed scalar 0).
pub type Doc<T0> = lean_obj::Lean<kinds::Doc<T0>>;

impl<T0: lean_obj::Value> lean_obj::Kind for kinds::Doc<T0> {
    type View<'a> = &'a lean_obj::Obj;
    fn view(o: &lean_obj::Obj) -> &lean_obj::Obj {
        o
    }
    fn matches(o: &lean_obj::Obj) -> bool {
        o.unbox() == Some(0) || o.tag().is_some_and(|t| t <= 15)
    }
}

/// Constructors of [`Doc`] (`Lean.Fmt.Doc`).
pub trait DocApi<T0: lean_obj::Value>: Sized {
    /// `Lean.Fmt.Doc.failure`
    fn failure() -> Self;
}

impl<T0: lean_obj::Value> DocApi<T0> for Doc<T0> {
    fn failure() -> Self {
        lean_obj::Lean::from_obj(lean_obj::Obj::boxed(0))
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Assertion;
    pub struct BEqCacheKey<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Doc<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Fillable<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct PtrKey<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
