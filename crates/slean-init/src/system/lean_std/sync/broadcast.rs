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

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_std_instmonadliftbroadcastio_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_instMonadLiftBroadcastIO___lam__0___boxed" / 3;
        pap fn p_l_std_insttostringbroadcasterror_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_instToStringBroadcastError___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1", module = "Std.Sync.Broadcast")] pub c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1" = {
        c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_26()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_0 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_1 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_10 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_2 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_26 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_26" = {
        let v5451_x_1 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let v5451_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_9();
        let v5451_x_3 = boxed(2);
        let v5452_x_1 = ctor(1, [v5451_x_3.clone(), v5451_x_2.clone(), v5451_x_1.clone()], 0).finish();
        let v5452_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let v5453_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5452_x_2.clone()).push(v5452_x_1.clone()));
        let v5450_x_1 = s("optConfig");
        let v5450_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_2();
        let v5450_x_3 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_1();
        let v5450_x_4 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_0();
        let v5453_x_2 = f_l_lean_name_mkstr4(v5450_x_4.clone(), v5450_x_3.clone(), v5450_x_2.clone(), v5450_x_1.clone());
        let v5453_x_3 = boxed(2);
        let v5454_x_1 = ctor(1, [v5453_x_3.clone(), v5453_x_2.clone(), v5453_x_1.clone()], 0).finish();
        let v5447_x_1 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_10();
        let v5448_x_1 = f_l_lean_mkatom(v5447_x_1.clone());
        let v5448_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let v5454_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5448_x_2.clone()).push(v5448_x_1.clone()));
        let v5455_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5454_x_2.clone()).push(v5454_x_1.clone()));
        let v5446_x_1 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_10();
        let v5446_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_2();
        let v5446_x_3 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_1();
        let v5446_x_4 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_0();
        let v5455_x_2 = f_l_lean_name_mkstr4(v5446_x_4.clone(), v5446_x_3.clone(), v5446_x_2.clone(), v5446_x_1.clone());
        let v5455_x_3 = boxed(2);
        let v5456_x_1 = ctor(1, [v5455_x_3.clone(), v5455_x_2.clone(), v5455_x_1.clone()], 0).finish();
        let v5456_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let v5457_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5456_x_2.clone()).push(v5456_x_1.clone()));
        let v5457_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_9();
        let v5457_x_3 = boxed(2);
        let v5458_x_1 = ctor(1, [v5457_x_3.clone(), v5457_x_2.clone(), v5457_x_1.clone()], 0).finish();
        let v5458_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let v5459_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5458_x_2.clone()).push(v5458_x_1.clone()));
        let v5464_x_1 = s("tacticSeq1Indented");
        let v5464_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_2();
        let v5464_x_3 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_1();
        let v5464_x_4 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_0();
        let v5459_x_2 = f_l_lean_name_mkstr4(v5464_x_4.clone(), v5464_x_3.clone(), v5464_x_2.clone(), v5464_x_1.clone());
        let v5459_x_3 = boxed(2);
        let v5460_x_1 = ctor(1, [v5459_x_3.clone(), v5459_x_2.clone(), v5459_x_1.clone()], 0).finish();
        let v5460_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5460_x_2.clone()).push(v5460_x_1.clone()));
        let v5462_x_1 = s("tacticSeq");
        let v5462_x_2 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_2();
        let v5462_x_3 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_1();
        let v5462_x_4 = c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v5462_x_4.clone(), v5462_x_3.clone(), v5462_x_2.clone(), v5462_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_5 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_9 "_private.Std.Sync.Broadcast.0.Std.Bounded.new._auto_1._closed_9" = {
        let x_1 = s("null");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Broadcast.new._auto_1", module = "Std.Sync.Broadcast")] pub c_l_std_broadcast_new_auto_1 "Std.Broadcast.new._auto_1" = { c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Broadcast.Sync.new._auto_3", module = "Std.Sync.Broadcast")] pub c_l_std_broadcast_sync_new_auto_3 "Std.Broadcast.Sync.new._auto_3" = { c_l_private_std_sync_broadcast_0_std_bounded_new_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.instMonadLiftBroadcastIO", module = "Std.Sync.Broadcast")] pub c_l_std_instmonadliftbroadcastio "Std.instMonadLiftBroadcastIO" = { obj(p_l_std_instmonadliftbroadcastio_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.instToStringBroadcastError", module = "Std.Sync.Broadcast")] pub c_l_std_insttostringbroadcasterror "Std.instToStringBroadcastError" = { obj(p_l_std_insttostringbroadcasterror_lam_0_boxed_0()) } }
}
