//! Port of Lake's `Lake.Util.Exit` (`src/lake/Lake/Util/Exit.lean`): `exitIfErrorCode` and
//! `MonadExit` through a `MonadLift`. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{MonadLift, Pure};

/// `Lake.instMonadExitOfMonadLift`: `exit rc := liftM (m := m) (exit rc)`, over the one-method
/// instances' closures; the result takes the erased type and the exit code.
#[lean_obj::lean_export("Lake.instMonadExitOfMonadLift", erased = [0, 1])]
pub fn inst_monad_exit_of_monad_lift(lift: MonadLift<Obj>, exit: Obj) -> Obj {
    let lift = lean_obj::Shared::new(lift.into_obj());
    let exit = lean_obj::Shared::new(exit);
    Closure::from_fn(2, move |mut args| {
        let rc = args.pop().expect("two arguments");
        let ty = args.pop().expect("two arguments");
        Closure::cast_ref(lift.get())
            .apply2(ty.clone(), Closure::cast_ref(exit.get()).apply2(ty, rc))
    })
    .into_obj()
}

/// `Lake.exitIfErrorCode rc := if rc != 0 then exit rc else pure ()`: `MonadExit` and `Pure`
/// have one method each, so each instance is that method's closure (its type argument erased).
#[lean_obj::lean_export("Lake.exitIfErrorCode", erased = [0], boxed)]
pub fn exit_if_error_code(pure: Pure<Obj>, exit: Obj, rc: u32) -> Obj {
    if rc != 0 {
        Closure::from_obj(exit).into_apply2(Obj::boxed(0), Obj::boxed(rc as usize))
    } else {
        Closure::from_obj(pure.into_obj()).into_apply2(Obj::boxed(0), Obj::boxed(0))
    }
}

/// `Lake.instMonadExitOfMonadLift._redArg`: [`inst_monad_exit_of_monad_lift`] on untyped objects.
#[lean_obj::lean_export("Lake.instMonadExitOfMonadLift._redArg")]
pub fn inst_monad_exit_of_monad_lift_red_arg(lift: Obj, exit: Obj) -> Obj {
    inst_monad_exit_of_monad_lift(MonadLift::from_obj(lift), exit)
}

/// `Lake.exitIfErrorCode._redArg`: [`exit_if_error_code`] on untyped objects.
#[lean_obj::lean_export("Lake.exitIfErrorCode._redArg", boxed)]
pub fn exit_if_error_code_red_arg(pure: Obj, exit: Obj, rc: u32) -> Obj {
    exit_if_error_code(Pure::from_obj(pure), exit, rc)
}
