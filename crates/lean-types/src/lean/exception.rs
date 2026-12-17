//! Lean module `Lean.Exception`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.AddErrorMessageContext", trivial)]
pub struct AddErrorMessageContext<T0> {
    add: lean_obj::Obj,
}

#[lean_obj::lean_enum("Lean.Exception")]
pub enum Exception {
    Error {
        r#ref: crate::init::prelude::Syntax,
        msg: crate::lean::message::MessageData,
    },
    Internal {
        id: crate::lean::internal_exception_id::InternalExceptionId,
        extra: crate::lean::data::kv_map::KVMap,
    },
}

#[lean_obj::lean_struct("Lean.MonadError")]
pub struct MonadError<T0> {
    to_monad_except_of: crate::init::prelude::MonadExceptOf<T0>,
    to_monad_ref: crate::init::prelude::MonadRef<T0>,
    to_add_error_message_context: AddErrorMessageContext<T0>,
}

#[lean_obj::lean_struct("Lean.MonadRecDepth")]
pub struct MonadRecDepth<T0> {
    with_rec_depth: lean_obj::Obj,
    get_rec_depth: T0,
    get_max_rec_depth: T0,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AddErrorMessageContext<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Exception;
    pub struct MonadError<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct MonadRecDepth<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
