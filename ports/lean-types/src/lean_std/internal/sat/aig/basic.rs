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
#[lean(default =<Fanin as FaninApi>:: mk (lean_obj::Nat::from_u64 (0)))]
pub struct Fanin {
    val: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AIG<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Decl<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Fanin;
}
