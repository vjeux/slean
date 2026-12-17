//! Lean module `Lean.EnvExtension`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.MapDeclarationExtension", trivial)]
pub struct MapDeclarationExtension<T0> {
    to_persistent_env_extension: crate::lean::environment::PersistentEnvExtension<
        crate::Prod<crate::init::prelude::Name, T0>,
        crate::Prod<crate::init::prelude::Name, T0>,
        lean_obj::Obj,
    >,
}

#[lean_obj::lean_struct("Lean.SimplePersistentEnvExtensionDescr")]
pub struct SimplePersistentEnvExtensionDescr<T0, T1> {
    name: crate::init::prelude::Name,
    add_entry_fn: lean_obj::Obj,
    add_imported_fn: lean_obj::Obj,
    to_array_fn: lean_obj::Obj,
    #[lean("exportEntriesFnEx?")]
    export_entries_fn_ex_q: crate::Option<lean_obj::Obj>,
    async_mode: crate::lean::environment::AsyncMode,
    #[lean("replay?")]
    replay_q: crate::Option<lean_obj::Obj>,
    log_writes: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MapDeclarationExtension<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct SimplePersistentEnvExtensionDescr<T0, T1>(
        core::marker::PhantomData<fn() -> (T0, T1)>,
    );
}
