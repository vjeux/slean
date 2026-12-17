//! Lean module `Std.Internal.Parsec.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Std.Internal.Parsec.Error")]
#[derive(LeanRepr)]
#[lean(skip(Elim))]
pub enum Error {
    Eof,
    Other { s: lean_obj::LString },
}

#[lean_obj::lean_struct("Std.Internal.Parsec.Input")]
pub struct Input<T0> {
    pos: lean_obj::Obj,
    next: lean_obj::Obj,
    curr: lean_obj::Obj,
    has_next: lean_obj::Obj,
    #[lean("next'")]
    next_prime: lean_obj::Obj,
    #[lean("curr'")]
    curr_prime: lean_obj::Obj,
}

#[lean_obj::lean_enum("Std.Internal.Parsec.ParseResult")]
#[derive(LeanRepr)]
#[lean(skip(Repr), skip(Elim))]
pub enum ParseResult<T0, T1> {
    Success { pos: T1, res: T0 },
    Error { pos: T1, err: Error },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Error;
    pub struct Input<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ParseResult<T0, T1>(core::marker::PhantomData<fn() -> (T0, T1)>);
}
