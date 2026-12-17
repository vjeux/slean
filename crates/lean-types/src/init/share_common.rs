//! Lean module `Init.ShareCommon`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("MonadShareCommon", trivial)]
pub struct MonadShareCommon<T0> {
    with_share_common: lean_obj::Obj,
}

#[lean_obj::lean_struct("ShareCommon.StateFactoryBuilder")]
pub struct StateFactoryBuilder {
    mk_map: lean_obj::Obj,
    #[lean("mapFind?")]
    map_find_q: lean_obj::Obj,
    map_insert: lean_obj::Obj,
    mk_set: lean_obj::Obj,
    #[lean("setFind?")]
    set_find_q: lean_obj::Obj,
    set_insert: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadShareCommon<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct StateFactoryBuilder;
}
