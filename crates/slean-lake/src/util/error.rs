//! Port of Lake's `Lake.Util.Error` (`src/lake/Lake/Util/Error.lean`): `MonadError` through a
//! `MonadLift`. The instances for `IO`, `EIO String` and `Except String` are the original's static
//! objects (export!'s aliases); `MonadError.runEIO` and `runIO` (inlined at their uses) are the
//! original's. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::MonadLift;

/// `Lake.instMonadErrorOfMonadLift`: `error msg := liftM (m := m) (error msg)`. `MonadLift` and
/// `MonadError` have one method each, so the instances are those methods' closures; the result
/// takes the erased type and the message.
pub fn inst_monad_error_of_monad_lift(lift: MonadLift<Obj>, error: Obj) -> Obj {
    let lift = Closure::from_obj(lift.into_obj());
    let error = Closure::from_obj(error);
    Closure::from_fn(2, move |mut args| {
        let msg = args.pop().expect("two arguments");
        let ty = args.pop().expect("two arguments");
        lift.apply2(ty.clone(), error.apply2(ty, msg))
    })
    .into_obj()
}

/// `Lake.instMonadErrorOfMonadLift._redArg`: [`inst_monad_error_of_monad_lift`] on untyped
/// objects.
pub fn inst_monad_error_of_monad_lift_red_arg(lift: Obj, error: Obj) -> Obj {
    inst_monad_error_of_monad_lift(MonadLift::from_obj(lift), error)
}
