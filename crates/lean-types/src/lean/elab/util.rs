//! Lean module `Lean.Elab.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.MacroStackElem")]
pub struct MacroStackElem {
    before: crate::init::prelude::Syntax,
    after: crate::init::prelude::Syntax,
}

#[lean_obj::lean_struct("Lean.Elab.MonadMacroAdapter")]
pub struct MonadMacroAdapter<T0> {
    to_monad_quotation: crate::init::prelude::MonadQuotation<T0>,
    get_next_macro_scope: T0,
    set_next_macro_scope: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MacroStackElem;
    pub struct MonadMacroAdapter<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
