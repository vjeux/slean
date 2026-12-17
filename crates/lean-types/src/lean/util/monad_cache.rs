//! Lean module `Lean.Util.MonadCache`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MonadCache")]
pub struct MonadCache<T0, T1, T2> {
    #[lean("findCached?")]
    find_cached_q: lean_obj::Obj,
    cache: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.MonadHashMapCacheAdapter")]
pub struct MonadHashMapCacheAdapter<T0, T1, T2> {
    get_cache: T2,
    modify_cache: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MonadCache<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct MonadHashMapCacheAdapter<T0, T1, T2>(
        core::marker::PhantomData<fn() -> (T0, T1, T2)>,
    );
}
