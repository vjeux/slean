//! Lean module `Std.Sync.CancellationContext`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Std.CancellationContext",
    ctor = "_private.Std.Sync.CancellationContext.0.Std.CancellationContext.mk"
)]
pub struct CancellationContext {
    state: crate::lean_std::sync::mutex::Mutex<State>,
    token: crate::lean_std::sync::cancellation_token::CancellationToken,
    id: u64,
    #[lean("parent?")]
    parent_q: crate::Option<crate::Boxed<u64>>,
}

#[lean_obj::lean_struct("_private.Std.Sync.CancellationContext.0.Std.CancellationContext.State")]
pub struct State {
    tokens: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::Boxed<u64>,
        crate::Prod<
            crate::lean_std::sync::cancellation_token::CancellationToken,
            crate::lean_std::data::tree_set::basic::TreeSet<crate::Boxed<u64>>,
        >,
    >,
    id: u64,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CancellationContext;
    pub struct State;
}
