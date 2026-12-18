//! Lean module `Lean.ScopedEnvExtension`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.ScopedEnvExtension")]
pub struct ScopedEnvExtension<T0, T1, T2> {
    descr: ScopedEnvExtensionDescr<T0, T1, T2>,
    ext: crate::lean::environment::PersistentEnvExtension<
        Entry<T0>,
        Entry<T1>,
        StateStack<T0, T1, T2>,
    >,
}

#[lean_obj::lean_struct("Lean.ScopedEnvExtension.Descr")]
pub struct ScopedEnvExtensionDescr<T0, T1, T2> {
    name: crate::init::prelude::Name,
    mk_initial: lean_obj::Obj,
    of_o_lean_entry: lean_obj::Obj,
    to_o_lean_entry: lean_obj::Obj,
    add_entry: lean_obj::Obj,
    add_imported_entry: lean_obj::Obj,
    finalize_import: lean_obj::Obj,
    #[lean("exportEntry?")]
    export_entry_q: lean_obj::Obj,
    track_gen: bool,
    log_writes: bool,
    #[lean("entryDecl?")]
    entry_decl_q: crate::Option<lean_obj::Obj>,
    import_globals: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.ScopedEnvExtension.Entry")]
pub enum Entry<T0> {
    Global(T0),
    Scoped(crate::init::prelude::Name, T0),
}

#[lean_obj::lean_struct("Lean.ScopedEnvExtension.ScopedEntries", trivial)]
pub struct ScopedEntries<T0> {
    map: crate::lean::data::s_map::SMap<crate::init::prelude::Name, lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.ScopedEnvExtension.State")]
pub struct State<T0> {
    state: T0,
    active_scopes: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
    delimits_local: bool,
    scope_changed: bool,
    scope_changed_decls: lean_obj::LArray<crate::init::prelude::Name>,
}

#[lean_obj::lean_struct("Lean.ScopedEnvExtension.StateStack")]
pub struct StateStack<T0, T1, T2> {
    state_stack: crate::List<State<T2>>,
    scoped_entries: ScopedEntries<T1>,
    new_entries: crate::List<Entry<T0>>,
}

#[lean_obj::lean_struct("Lean.SimpleScopedEnvExtension.Descr")]
pub struct SimpleScopedEnvExtensionDescr<T0, T1> {
    name: crate::init::prelude::Name,
    add_entry: lean_obj::Obj,
    add_imported_entry: lean_obj::Obj,
    initial: T1,
    finalize_import: lean_obj::Obj,
    #[lean("exportEntry?")]
    export_entry_q: lean_obj::Obj,
    track_gen: bool,
    log_writes: bool,
    #[lean("entryDecl?")]
    entry_decl_q: crate::Option<lean_obj::Obj>,
    import_globals: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ScopedEnvExtension<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct ScopedEnvExtensionDescr<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct Entry<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ScopedEntries<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct State<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct StateStack<T0, T1, T2>(core::marker::PhantomData<fn() -> (T0, T1, T2)>);
    pub struct SimpleScopedEnvExtensionDescr<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
