//! Port of Lake's `Lake.Util.Exit` (`src/lake/Lake/Util/Exit.lean`): `exitIfErrorCode` and
//! `MonadExit` through a `MonadLift`. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{MonadLift, Pure};

/// `Lake.instMonadExitOfMonadLift`: `exit rc := liftM (m := m) (exit rc)`, over the one-method
/// instances' closures; the result takes the erased type and the exit code.
pub fn inst_monad_exit_of_monad_lift(lift: MonadLift<Obj>, exit: Obj) -> Obj {
    let lift = Closure::from_obj(lift.into_obj());
    let exit = Closure::from_obj(exit);
    Closure::from_fn(2, move |mut args| {
        let rc = args.pop().expect("two arguments");
        let ty = args.pop().expect("two arguments");
        lift.apply2(ty.clone(), exit.apply2(ty, rc))
    })
    .into_obj()
}

/// `Lake.exitIfErrorCode rc := if rc != 0 then exit rc else pure ()`: `MonadExit` and `Pure`
/// have one method each, so each instance is that method's closure (its type argument erased).
pub fn exit_if_error_code(pure: Pure<Obj>, exit: Obj, rc: u32) -> Obj {
    if rc != 0 {
        Closure::from_obj(exit).apply2(Obj::boxed(0), Obj::boxed(rc as usize))
    } else {
        Closure::from_obj(pure.into_obj()).apply2(Obj::boxed(0), Obj::boxed(0))
    }
}
