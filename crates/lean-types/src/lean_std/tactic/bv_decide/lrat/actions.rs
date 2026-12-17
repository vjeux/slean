//! Lean module `Std.Tactic.BVDecide.LRAT.Actions`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.LRAT.Action")]
#[lean(skip(Elim))]
pub enum Action<T0, T1> {
    AddEmpty {
        id: lean_obj::Nat,
        rup_hints: lean_obj::LArray<lean_obj::Nat>,
    },
    AddRup {
        id: lean_obj::Nat,
        c: T0,
        rup_hints: lean_obj::LArray<lean_obj::Nat>,
    },
    AddRat {
        id: lean_obj::Nat,
        c: T0,
        pivot: lean_obj::Obj,
        rup_hints: lean_obj::LArray<lean_obj::Nat>,
        rat_hints: lean_obj::LArray<crate::Prod<lean_obj::Nat, lean_obj::LArray<lean_obj::Nat>>>,
    },
    Del {
        ids: lean_obj::LArray<lean_obj::Nat>,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Action<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
