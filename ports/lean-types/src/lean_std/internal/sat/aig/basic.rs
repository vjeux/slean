//! Lean module `Std.Internal.Sat.AIG.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Std.Internal.Sat.AIG")]
pub struct AIG<T0> {
    decls: lean_obj::LArray<Decl<T0>>,
    cache: lean_obj::Obj,
}

#[lean_obj::lean_enum("Std.Internal.Sat.AIG.Decl")]
#[derive(LeanHashable, LeanRepr, LeanDecidableEq)]
pub enum Decl<T0> {
    False,
    Atom { idx: T0 },
    Gate { l: Fanin, r: Fanin },
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.Fanin", trivial)]
#[derive(LeanHashable, LeanRepr, LeanInhabited, LeanDecidableEq)]
#[lean(borrowed(Repr))]
#[lean(default =<Fanin as FaninApi>:: mk (lean_obj::Nat::from_u64 (0)))]
pub struct Fanin {
    val: lean_obj::Nat,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.BinaryInput")]
pub struct BinaryInput<T0> {
    lhs: Ref<T0>,
    rhs: Ref<T0>,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.Entrypoint")]
pub struct Entrypoint<T0> {
    aig: AIG<T0>,
    r#ref: Ref<T0>,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.Ref")]
pub struct Ref<T0> {
    gate: lean_obj::Nat,
    invert: bool,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.RefVec", trivial)]
pub struct RefVec<T0> {
    refs: crate::init::data::vector::basic::Vector<Fanin>,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.RefVecEntry")]
pub struct RefVecEntry<T0> {
    aig: AIG<T0>,
    vec: RefVec<T0>,
}

#[lean_obj::lean_struct("Std.Internal.Sat.AIG.TernaryInput")]
pub struct TernaryInput<T0> {
    discr: Ref<T0>,
    lhs: Ref<T0>,
    rhs: Ref<T0>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AIG<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Decl<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Fanin;
    pub struct BinaryInput<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Entrypoint<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Ref<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RefVec<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RefVecEntry<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct TernaryInput<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
