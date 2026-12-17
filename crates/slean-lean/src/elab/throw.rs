//! Port of Lean v4.36.0's `throwError` and `throwErrorAt` (`src/Lean/Exception.lean`, Copyright
//! Microsoft Corporation, Apache 2.0) at `CoreM` and every monad over `MetaM` (through `TraceM`):
//! the one Rust implementation the ports call, so they reach no compiled specialization.

#![forbid(unsafe_code)]

use crate::core::rt::trace::TraceM;
use lean_types::init::prelude::Syntax;
use lean_types::lean::core_m::ContextApi as _;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::prelude::*;

/// `throwError msg`: an error at the current reference, the message in its context.
pub fn throw_error<'a, H: TraceM<'a>, T>(h: &mut H, msg: MessageData) -> Result<T, Exception> {
    let r = h.trace_core().ctx().r#ref().clone();
    let msg = h.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `throwErrorAt ref msg`: `withRef ref (throwError msg)`.
pub fn throw_error_at<'a, H: TraceM<'a>, T>(
    h: &mut H,
    r: &Syntax,
    msg: MessageData,
) -> Result<T, Exception> {
    let current = h.trace_core().ctx().r#ref().clone();
    let r = slean_init::core_data::init::prelude::replace_ref(r, &current);
    let msg = h.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}
