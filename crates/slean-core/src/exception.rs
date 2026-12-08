//! `Lean.Exception` (`src/Lean/Exception.lean`, `src/Lean/CoreM.lean`): errors with a syntax
//! reference and a message, and internal exceptions used for control flow, identified by ids
//! registered at initialization.

use crate::views::{Handle, Nat, O, own};
use lean_abi::lean::exception::ExceptionView;
use slean_rt::lean::*;

pub use lean_abi::lean::exception::Exception;

unsafe extern "C" {
    fn l_Lean_Exception_isRuntime(e: O) -> u8;
    fn l_Lean_Exception_toMessageData(e: O) -> O;
    static l_Lean_interruptExceptionId: O;
}

/// What the runtime adds to `Exception`.
pub trait ExceptionExt {
    /// Whether this is the internal exception `id` (see [`ids`]).
    fn is_internal(&self, id: &Nat) -> bool;
    /// `ex.isInterrupt`.
    fn is_interrupt(&self) -> bool;
    /// `ex.isRuntime`: the heartbeat and recursion-depth errors (by their message's tag).
    fn is_runtime(&self) -> bool;
    /// `ex.toMessageData`.
    fn to_message_data(&self) -> crate::message::MessageData;
}

impl ExceptionExt for Exception {
    fn is_internal(&self, id: &Nat) -> bool {
        match self.view() {
            ExceptionView::Internal { id: i, .. } => unsafe {
                lean_nat_dec_eq(i.as_raw(), id.as_raw()) != 0
            },
            _ => false,
        }
    }
    fn is_interrupt(&self) -> bool {
        self.is_internal(&ids::interrupt())
    }
    fn is_runtime(&self) -> bool {
        unsafe { l_Lean_Exception_isRuntime(self.clone().into_raw()) != 0 }
    }
    fn to_message_data(&self) -> crate::message::MessageData {
        unsafe { own(l_Lean_Exception_toMessageData(self.clone().into_raw())) }
    }
}

/// Internal exception ids, registered by their modules' initializers.
pub mod ids {
    use super::*;

    /// The id in an `InternalExceptionId` global.
    ///
    /// # Safety
    /// `g` is the global of an initialized module.
    pub unsafe fn of_global(g: O) -> Nat {
        unsafe {
            lean_inc(g);
            own(g)
        }
    }

    /// `interruptExceptionId`.
    pub fn interrupt() -> Nat {
        unsafe { of_global(l_Lean_interruptExceptionId) }
    }
}
