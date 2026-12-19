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
#[lean_obj::lean_export("Lake.instMonadErrorOfMonadLift", erased = [0, 1])]
pub fn inst_monad_error_of_monad_lift(lift: MonadLift<Obj>, error: Obj) -> Obj {
    let lift = lean_obj::Shared::new(lift.into_obj());
    let error = lean_obj::Shared::new(error);
    Closure::from_fn(2, move |mut args| {
        let msg = args.pop().expect("two arguments");
        let ty = args.pop().expect("two arguments");
        Closure::cast_ref(lift.get())
            .apply2(ty.clone(), Closure::cast_ref(error.get()).apply2(ty, msg))
    })
    .into_obj()
}

/// `Lake.instMonadErrorOfMonadLift._redArg`: [`inst_monad_error_of_monad_lift`] on untyped
/// objects.
#[lean_obj::lean_export("Lake.instMonadErrorOfMonadLift._redArg")]
pub fn inst_monad_error_of_monad_lift_red_arg(lift: Obj, error: Obj) -> Obj {
    inst_monad_error_of_monad_lift(MonadLift::from_obj(lift), error)
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn eio_string_pap() -> lean_obj::closure::Closure = "l_Lake_instMonadErrorEIOString___lam__0___boxed" / 3;
    pap fn except_string_pap() -> lean_obj::closure::Closure = "l_Lake_instMonadErrorExceptString___lam__0" / 2;
    pap fn io_pap() -> lean_obj::closure::Closure = "l_Lake_instMonadErrorIO___lam__0___boxed" / 3;
}

/// `Lake.instMonadErrorEIOString`: `⟨throw⟩`.
#[lean_obj::lean_export("Lake.instMonadErrorEIOString", module = "Lake.Util.Error")]
pub fn inst_monad_error_eio_string() -> Obj {
    eio_string_pap().into_obj()
}

/// `Lake.instMonadErrorExceptString`: `⟨throw⟩`.
#[lean_obj::lean_export("Lake.instMonadErrorExceptString", module = "Lake.Util.Error")]
pub fn inst_monad_error_except_string() -> Obj {
    except_string_pap().into_obj()
}

/// `Lake.instMonadErrorIO`: `⟨(throw <| IO.userError ·)⟩`.
#[lean_obj::lean_export("Lake.instMonadErrorIO", module = "Lake.Util.Error")]
pub fn inst_monad_error_io() -> Obj {
    io_pap().into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.instMonadErrorEIOString._lam_0`: `throw msg` in `EIO String`.
#[lean_obj::lean_export("Lake.instMonadErrorEIOString._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_error_eio_string_lam_0(msg: Obj) -> Obj {
    Obj::new_ctor(1, [msg], 0).finish()
}

/// `Lake.instMonadErrorExceptString._lam_0`: `throw msg` in `Except String`.
#[lean_obj::lean_export("Lake.instMonadErrorExceptString._lam_0", erased = [0])]
pub fn inst_monad_error_except_string_lam_0(msg: Obj) -> Obj {
    Obj::new_ctor(0, [msg], 0).finish()
}

/// `Lake.instMonadErrorIO._lam_0`: `throw <| IO.userError msg`.
#[lean_obj::lean_export("Lake.instMonadErrorIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_error_io_lam_0(msg: Obj) -> Obj {
    let e =
        slean_init::system::init::system::io_error::user_error(lean_obj::LString::from_obj(msg));
    Obj::new_ctor(1, [e.into_obj()], 0).finish()
}

// ----- `MonadError.runEIO`/`runIO`

lean_obj::import! {
    pap fn eio_to_base_io_pap(e1: Obj, e2: Obj, act: Obj) -> Closure = "l_EIO_toBaseIO___boxed" / 4;
    pap fn run_eio_k_pap(to_string: Obj, error: Obj, pure: Obj) -> Closure = "l_Lake_MonadError_runEIO___redArg___lam__0" / 4;
    pap fn run_io_k_pap(error: Obj, pure: Obj) -> Closure = "l_Lake_MonadError_runIO___redArg___lam__0" / 3;
}

fn efield(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn eapp(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// `liftM act.toBaseIO >>= k`.
fn run_base(monad: &Obj, lift: &Obj, act: Obj, k: Obj) -> Obj {
    let bind = efield(monad, 1);
    let base = eio_to_base_io_pap(Obj::boxed(0), Obj::boxed(0), act).into_obj();
    let x = eapp(lift, vec![Obj::boxed(0), base]);
    eapp(&bind, vec![Obj::boxed(0), Obj::boxed(0), x, k])
}

/// `Lake.MonadError.runEIO x`: `x`'s value, or `error (toString e)`.
#[lean_obj::lean_export("Lake.MonadError.runEIO", erased = [0, 1, 2], red_arg(x3, x4, x5, x6, x7))]
pub fn run_eio(
    monad: lean_types::init::prelude::Monad<Obj>,
    error: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    to_string: lean_types::init::data::to_string::basic::ToString<Obj>,
    act: Obj,
) -> Obj {
    let (monad, lift, to_string) = (monad.into_obj(), lift.into_obj(), to_string.into_obj());
    let pure = efield(&efield(&monad, 0), 1);
    let k = run_eio_k_pap(to_string, error, pure).into_obj();
    run_base(&monad, &lift, act, k)
}

/// Its continuation.
#[lean_obj::lean_export("Lake.MonadError.runEIO._redArg._lam_0")]
pub fn run_eio_lam_0(to_string: Obj, error: Obj, pure: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        let msg = eapp(&to_string, vec![c.field(0).clone()]);
        eapp(&error, vec![Obj::boxed(0), msg])
    } else {
        eapp(&pure, vec![Obj::boxed(0), c.field(0).clone()])
    }
}

/// `Lake.MonadError.runIO x`: `x`'s value, or `error e.toString`.
#[lean_obj::lean_export("Lake.MonadError.runIO", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn run_io(
    monad: lean_types::init::prelude::Monad<Obj>,
    error: Obj,
    lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    act: Obj,
) -> Obj {
    let (monad, lift) = (monad.into_obj(), lift.into_obj());
    let pure = efield(&efield(&monad, 0), 1);
    let k = run_io_k_pap(error, pure).into_obj();
    run_base(&monad, &lift, act, k)
}

/// Its continuation.
#[lean_obj::lean_export("Lake.MonadError.runIO._redArg._lam_0")]
pub fn run_io_lam_0(error: Obj, pure: Obj, r: Obj) -> Obj {
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        let e = lean_types::init::system::io_error::Error::from_obj(c.field(0).clone());
        let msg = slean_init::system::init::system::io_error::to_string(e).into_obj();
        eapp(&error, vec![Obj::boxed(0), msg])
    } else {
        eapp(&pure, vec![Obj::boxed(0), c.field(0).clone()])
    }
}
