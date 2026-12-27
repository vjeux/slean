//! Exceptions and Lean's catch combinators (spec 003 FR11, spec 023 FR15).
//!
//! A computation in a Lean monad returns `Result<T, E>`, `E` the monad's exception type
//! (`Lean.Exception`, generated in lean-types, implements [`LeanException`]). Ported code catches
//! only through the combinators here, which have the semantics of Lean's own:
//!
//! - [`try_catch`] is `Core.tryCatch` (the `MonadExcept` instance of `CoreM`, `MetaM` and
//!   `TermElabM`): it never catches an interrupt or a runtime exception (the heartbeat and
//!   recursion-depth limits), which must reach the top.
//! - [`try_catch_runtime`] is `tryCatchRuntimeEx`: runtime exceptions too, never interrupts.
//! - [`catch_internal_id`] is `catchInternalId`: only the internal exception with that id.
//!
//! Matching `Err(_)` directly would also catch interrupts and heartbeat errors; `cargo xtask
//! unsafe-report --check` rejects it in ported code (spec 003 FR11).

use crate::obj::Value;

/// What the catch combinators need to know about a Lean exception.
pub trait LeanException: Value {
    /// `Exception.isInterrupt`: the internal exception `interruptExceptionId`.
    fn is_interrupt(&self) -> bool;
    /// `Exception.isRuntime`: the heartbeat or recursion-depth limit (by the message's tag).
    fn is_runtime(&self) -> bool;
    /// `.internal id _`'s id (`InternalExceptionId.idx`), for an internal exception.
    fn internal_id(&self) -> Option<usize>;
}

/// `try x catch ex => h ex` with `Core.tryCatch`'s rule: interrupts and runtime exceptions are
/// not caught.
#[inline]
pub fn try_catch<M: ?Sized, T, E: LeanException>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<T, E>,
    h: impl FnOnce(&mut M, E) -> Result<T, E>,
) -> Result<T, E> {
    match x(m) {
        Err(ex) if !(ex.is_interrupt() || ex.is_runtime()) => h(m, ex),
        r => r,
    }
}

/// `tryCatchRuntimeEx x h`: runtime exceptions are caught too, interrupts never.
#[inline]
pub fn try_catch_runtime<M: ?Sized, T, E: LeanException>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<T, E>,
    h: impl FnOnce(&mut M, E) -> Result<T, E>,
) -> Result<T, E> {
    match x(m) {
        Err(ex) if !ex.is_interrupt() => h(m, ex),
        r => r,
    }
}

/// `catchInternalId id x h`: catches only the internal exception `id`.
#[inline]
pub fn catch_internal_id<M: ?Sized, T, E: LeanException>(
    m: &mut M,
    id: usize,
    x: impl FnOnce(&mut M) -> Result<T, E>,
    h: impl FnOnce(&mut M, E) -> Result<T, E>,
) -> Result<T, E> {
    match x(m) {
        Err(ex) if ex.internal_id() == Some(id) => h(m, ex),
        r => r,
    }
}

/// `tryFinally x f` (`try x finally f`): `f` runs whatever `x` does; an error of `f` wins.
#[inline]
pub fn try_finally<M: ?Sized, T, E: LeanException>(
    m: &mut M,
    x: impl FnOnce(&mut M) -> Result<T, E>,
    f: impl FnOnce(&mut M) -> Result<(), E>,
) -> Result<T, E> {
    let r = x(m);
    f(m)?;
    r
}

/// [`LeanException`] for a typed handle, through its kind: lean-types implements it for
/// `Lean.Exception`'s kind (the orphan rule allows a foreign trait on its local kind type, not on
/// `Lean<kind>`).
pub trait ExceptionKind: crate::obj::Kind + Sized {
    fn is_interrupt(e: &crate::obj::Lean<Self>) -> bool;
    fn is_runtime(e: &crate::obj::Lean<Self>) -> bool;
    fn internal_id(e: &crate::obj::Lean<Self>) -> Option<usize>;
}

impl<K: ExceptionKind> LeanException for crate::obj::Lean<K> {
    #[inline]
    fn is_interrupt(&self) -> bool {
        K::is_interrupt(self)
    }
    #[inline]
    fn is_runtime(&self) -> bool {
        K::is_runtime(self)
    }
    #[inline]
    fn internal_id(&self) -> Option<usize> {
        K::internal_id(self)
    }
}
