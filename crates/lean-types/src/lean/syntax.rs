//! Lean module `Lean.Syntax`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Syntax.MonadTraverser", trivial)]
pub struct MonadTraverser<T0> {
    st: crate::init::prelude::MonadState<T0>,
}

#[lean_obj::lean_struct("Lean.Syntax.Range")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = <Range as RangeApi>::mk(<crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0)), <crate::init::prelude::PosRaw as crate::init::prelude::PosRawApi>::mk(lean_obj::Nat::from_u64(0))))]
pub struct Range {
    start: crate::init::prelude::PosRaw,
    stop: crate::init::prelude::PosRaw,
}

#[lean_obj::lean_struct("Lean.Syntax.TopDown")]
pub struct TopDown {
    first_choice_only: bool,
    stx: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Syntax.Traverser")]
pub struct Traverser {
    cur: crate::init::prelude::Syntax,
    parents: lean_obj::LArray<crate::init::prelude::Syntax>,
    idxs: lean_obj::LArray<lean_obj::Nat>,
}

/// `Hash`/`Eq` of [`Range`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::Range {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<Range as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <Range as lean_obj::Value>::cast_ref(a),
            <Range as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadTraverser<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Range;
    pub struct TopDown;
    pub struct Traverser;
}
