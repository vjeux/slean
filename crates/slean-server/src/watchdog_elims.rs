//! `Lean.Server.Watchdog.LogMsg`'s constructor eliminators (`LogMsg.ctorElim`,
//! `LogMsg.deserialized.elim`, `LogMsg.serialized.elim`: what Lean generates for
//! `inductive LogMsg` in src/Lean/Server/Watchdog.lean, Copyright Microsoft Corporation and the
//! Lean FRO, Apache 2.0), which compiled code calls: the continuation applied to the
//! constructor's fields. Both constructors carry a `MessageDirection` (a scalar, boxed for the
//! call) and an object.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `LogMsg.ctorElim._redArg t k`: `k direction msg` of `t`'s fields.
pub fn log_msg_ctor_elim_red_arg(t: Obj, k: Obj) -> Obj {
    let c = t.ctor().expect("a LogMsg constructor");
    let direction = Obj::boxed(c.u8(0) as usize);
    let msg = c.field(0).clone();
    Closure::from_obj(k).apply2(direction, msg)
}

/// `LogMsg.ctorElim motive ctorIdx t h k` (the erased motive and proof are not passed).
pub fn log_msg_ctor_elim(
    _ctor_idx: &lean_obj::Nat,
    t: lean_types::lean::server::watchdog::LogMsg,
    k: Obj,
) -> Obj {
    log_msg_ctor_elim_red_arg(t.into_obj(), k)
}

/// `LogMsg.deserialized.elim motive t h k`.
pub fn log_msg_deserialized_elim(t: lean_types::lean::server::watchdog::LogMsg, k: Obj) -> Obj {
    log_msg_ctor_elim_red_arg(t.into_obj(), k)
}

/// `LogMsg.serialized.elim motive t h k`.
pub fn log_msg_serialized_elim(t: lean_types::lean::server::watchdog::LogMsg, k: Obj) -> Obj {
    log_msg_ctor_elim_red_arg(t.into_obj(), k)
}

/// `LogMsg.deserialized.elim._redArg t k` (one Rust function per export).
pub fn log_msg_deserialized_elim_red_arg(t: Obj, k: Obj) -> Obj {
    log_msg_ctor_elim_red_arg(t, k)
}

/// `LogMsg.serialized.elim._redArg t k`.
pub fn log_msg_serialized_elim_red_arg(t: Obj, k: Obj) -> Obj {
    log_msg_ctor_elim_red_arg(t, k)
}
