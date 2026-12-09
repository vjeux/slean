//! Port of Lake's `Lake.Util.Exit` (`src/lake/Lake/Util/Exit.lean`): `exitIfErrorCode`. The
//! `MonadExit` instance through `MonadLift` builds a closure, so it is the original's (export!'s
//! forwarder). Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::Pure;

/// `Lake.exitIfErrorCode rc := if rc != 0 then exit rc else pure ()`: `MonadExit` and `Pure`
/// have one method each, so each instance is that method's closure (its type argument erased).
pub fn exit_if_error_code(pure: Pure<Obj>, exit: Obj, rc: u32) -> Obj {
    if rc != 0 {
        Closure::from_obj(exit).apply2(Obj::boxed(0), Obj::boxed(rc as usize))
    } else {
        Closure::from_obj(pure.into_obj()).apply2(Obj::boxed(0), Obj::boxed(0))
    }
}
