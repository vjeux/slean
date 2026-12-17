//! Std/Sync/Broadcast.lean (Copyright (c) 2025 Lean FRO, LLC, Apache 2.0): the compiler-made
//! lambdas of `Broadcast.Error`'s `ToString` and of the `MonadLift (EIO Broadcast.Error) IO`
//! instance (spec 002 FR29, FR7).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

/// `instance instToStringBroadcastError : ToString Broadcast.Error`'s `toString` (`_lam_0`), of
/// the error's index (`closed`, `alreadyClosed`, `notSubscribed`).
#[lean_obj::lean_export("Std.instToStringBroadcastError._lam_0", boxed)]
pub fn inst_to_string_broadcast_error_lam_0(e: u8) -> Obj {
    lean_obj::LString::new(match e {
        0 => "attempted to send on an already closed channel",
        1 => "attempted to close an already closed broadcast channel",
        _ => "receiver not subscribed in a broadcast channel",
    })
    .into_obj()
}

/// `instance instMonadLiftBroadcastIO : MonadLift (EIO Broadcast.Error) IO`'s `monadLift x :=
/// EIO.toIO (.userError <| toString ·) x` (`_lam_0`), run: `x`'s value, or its error as
/// `IO.userError` of its message.
#[lean_obj::lean_export("Std.instMonadLiftBroadcastIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_broadcast_io_lam_0(x: Obj) -> Obj {
    let r = lean_obj::closure::decode_est_out(Closure::cast_ref(&x).apply1(Obj::boxed(0)));
    lean_obj::closure::est_out(r.map_err(|e| {
        let index = e.unbox().expect("a Broadcast.Error") as u8;
        let msg = lean_obj::LString::from_obj(inst_to_string_broadcast_error_lam_0(index));
        crate::system::init::system::io_error::user_error(msg).into_obj()
    }))
}
