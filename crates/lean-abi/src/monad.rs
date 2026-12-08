//! Monad handles and results of the generated calls (PORT-DESIGN.md §3, "Monad handles").
//!
//! A compiled function in a monad takes, after its own arguments, the contexts and state cells the
//! monad's definition unfolds to (`MetaM := ReaderT Meta.Context (StateRefT Meta.State CoreM)`,
//! `CoreM := ReaderT Core.Context (StateRefT Core.State (EIO Exception))`). A handle holds them,
//! borrowed, and [`MetaM::abi_args`] lists them in that order. The world argument of `EIO` and
//! `BaseIO` is not passed in direct calls (v4.36.0's compiler omits `Void` parameters). An `EIO`
//! function returns an `EST.Out` (`ok [value]`, tag 0, or `error [exception]`, tag 1), read by
//! [`eio`]; a `BaseIO` function returns its value.
//!
//! The handles are plain data. Their runtime methods (save and restore, telescopes, traces) are
//! extension traits in slean-core and slean-meta (elaborator core).

use crate::init::system::st::Ref;
use crate::lean::exception::Exception;
use crate::{Handle, Obj, lean_object};

/// The result of a `CoreM` computation.
pub type CoreResult<T> = Result<T, Exception>;
/// The result of a `MetaM` computation.
pub type MetaResult<T> = Result<T, Exception>;

/// `ST.Ref IO.RealWorld σ`: the state cell of a `StateRefT` layer.
pub type StateRef<S> = Ref<Obj, S>;

/// `CoreM`'s context and state cell.
#[derive(Clone, Copy)]
pub struct CoreM<'a> {
    pub ctx: &'a crate::lean::core_m::Context,
    pub st: &'a StateRef<crate::lean::core_m::State>,
}

impl CoreM<'_> {
    /// The arguments a compiled `CoreM` function takes after its own, borrowed: `Core.Context`,
    /// the `Core.State` cell.
    pub fn abi_args(&self) -> [*mut lean_object; 2] {
        [self.ctx.as_raw(), self.st.as_raw()]
    }
}

/// `MetaM`'s context and state cell, over `CoreM`'s.
#[derive(Clone, Copy)]
pub struct MetaM<'a> {
    pub ctx: &'a crate::lean::meta::basic::Context,
    pub st: &'a StateRef<crate::lean::meta::basic::State>,
    pub core: CoreM<'a>,
}

impl MetaM<'_> {
    /// The arguments a compiled `MetaM` function takes after its own, borrowed: `Meta.Context`,
    /// the `Meta.State` cell, then `CoreM`'s.
    pub fn abi_args(&self) -> [*mut lean_object; 4] {
        let [c, s] = self.core.abi_args();
        [self.ctx.as_raw(), self.st.as_raw(), c, s]
    }
}

/// The result of a compiled `EIO ε` function: `Ok(value)` or `Err(error)`.
///
/// # Safety
/// `r` must be an owned `EST.Out ε σ α` whose value is a `T` and whose error is an `E`.
pub unsafe fn eio<T: Handle, E: Handle>(r: *mut lean_object) -> Result<T, E> {
    let out = unsafe { Obj::from_raw(r) };
    let ok = out.tag() == 0;
    let v = unsafe { out.field::<Obj>(0) }.clone().into_raw();
    drop(out);
    if ok {
        Ok(unsafe { T::from_raw(v) })
    } else {
        Err(unsafe { E::from_raw(v) })
    }
}
