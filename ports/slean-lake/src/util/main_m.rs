//! Port of Lake's `Lake.Util.MainM` (`src/lake/Lake/Util/MainM.lean`): `MainM`, the monad of
//! Lake's `main`-like functions, `EIO ExitCode`.
//!
//! A `MainM` action is a closure over the world; running it returns an `EST.Out`: `ok a` (tag 0)
//! or `error rc` (tag 1, `rc` a boxed `UInt32` exit code). The instances are built like the
//! compiled closed terms, from paps of the exported functions.

#![forbid(unsafe_code)]

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{Obj, Value};

/// Runs an action on the world: its `EST.Out`.
fn run_action(x: &Obj) -> Obj {
    Closure::cast_ref(x).apply(vec![Obj::boxed(0)])
}

/// Runs an action on the world: its result (`Err` the exit code or error).
fn run_eio(x: &Obj) -> Result<Obj, Obj> {
    decode_est_out(run_action(x))
}

/// An action's result applied to more arguments (the world last).
fn apply_eio(f: &Obj, args: Vec<Obj>) -> Result<Obj, Obj> {
    decode_est_out(Closure::cast_ref(f).apply(args))
}

/// `EST.Out.ok a`.
fn ok(a: Obj) -> Obj {
    Obj::new_ctor(0, [a], 0).finish()
}

/// `EST.Out.error rc`.
fn exit_with(rc: u32) -> Obj {
    Obj::new_ctor(1, [Obj::boxed(rc as usize)], 0).finish()
}

/// An `EST.Out`'s tag and payload.
fn out_parts(r: &Obj) -> (u8, Obj) {
    let c = r.ctor().expect("an EST.Out");
    (c.tag(), c.field(0).clone())
}

/// `OutStream.stderr`.
fn stderr_stream() -> Obj {
    Obj::boxed(1)
}

lean_obj::import! {
    pap fn log_entry_pap(out: Obj, min_lv: Obj, ansi_mode: Obj) -> Closure = "l_Lake_MainM_instMonadLog___lam__0___boxed" / 5;
    pap fn run_logger_pap(out: Obj, min_lv: Obj, use_ansi: Obj) -> Closure = "l_Lake_MainM_runLoggerIO___redArg___lam__0___boxed" / 5;
    pap fn lift_logger_pap(out: Obj, min_lv: Obj, use_ansi: Obj) -> Closure = "l_Lake_MainM_liftLoggerIO___redArg___lam__0___boxed" / 5;
    pap fn map_pap() -> Closure = "l_Lake_instMonadMainM___aux__1___boxed" / 5;
    pap fn map_const_pap() -> Closure = "l_Lake_instMonadMainM___aux__3___boxed" / 5;
    pap fn pure_pap() -> Closure = "l_Lake_instMonadMainM___aux__5___boxed" / 3;
    pap fn seq_pap() -> Closure = "l_Lake_instMonadMainM___aux__7___boxed" / 5;
    pap fn seq_left_pap() -> Closure = "l_Lake_instMonadMainM___aux__9___boxed" / 5;
    pap fn seq_right_pap() -> Closure = "l_Lake_instMonadMainM___aux__11___boxed" / 5;
    pap fn bind_pap() -> Closure = "l_Lake_instMonadMainM___aux__13___boxed" / 5;
    pap fn try_finally_pap() -> Closure = "l_Lake_instMonadFinallyMainM___aux__1___boxed" / 5;
    pap fn lift_base_io_pap() -> Closure = "l_Lake_instMonadLiftBaseIOMainM___aux__1___boxed" / 3;
    pap fn failure_pap() -> Closure = "l_Lake_MainM_failure___boxed" / 2;
    pap fn or_else_pap() -> Closure = "l_Lake_MainM_orElse___boxed" / 4;
    pap fn exit_pap() -> Closure = "l_Lake_MainM_exit___boxed" / 3;
    pap fn error_pap() -> Closure = "l_Lake_MainM_instMonadError___lam__0___boxed" / 3;
    pap fn lift_io_pap() -> Closure = "l_Lake_MainM_instMonadLiftIO___lam__0___boxed" / 3;
    pap fn lift_log_io_pap() -> Closure = "l_Lake_MainM_liftLogIO___boxed" / 3;
    pap fn lift_logger_io_pap() -> Closure = "l_Lake_MainM_liftLoggerIO___boxed" / 3;
}

// ----- `MainM`'s `Monad`, `MonadFinally` and `MonadLift BaseIO` instances (`EIO ExitCode`'s)

/// `Lake.instMonadMainM._aux_1` (`Functor.map`): `f <$> x`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_1", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_1(f: Obj, x: Obj) -> Result<Obj, Obj> {
    run_eio(&x).map(|a| Closure::from_obj(f).into_apply(vec![a]))
}

/// `Lake.instMonadMainM._aux_3` (`Functor.mapConst`): `a <$ x`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_3", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_3(a: Obj, x: Obj) -> Result<Obj, Obj> {
    run_eio(&x).map(|_| a)
}

/// `Lake.instMonadMainM._aux_5` (`Pure.pure`).
#[lean_obj::lean_export("Lake.instMonadMainM._aux_5", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn inst_monad_aux_5(a: Obj) -> Result<Obj, Obj> {
    Ok(a)
}

/// `Lake.instMonadMainM._aux_7` (`Seq.seq`): `f <*> x ()`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_7", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_7(f: Obj, x: Obj) -> Result<Obj, Obj> {
    let g = run_eio(&f)?;
    let a = apply_eio(&x, vec![Obj::boxed(0), Obj::boxed(0)])?;
    Ok(Closure::from_obj(g).into_apply(vec![a]))
}

/// `Lake.instMonadMainM._aux_9` (`SeqLeft.seqLeft`): `x <* y ()`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_9", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_9(x: Obj, y: Obj) -> Result<Obj, Obj> {
    let a = run_eio(&x)?;
    apply_eio(&y, vec![Obj::boxed(0), Obj::boxed(0)])?;
    Ok(a)
}

/// `Lake.instMonadMainM._aux_11` (`SeqRight.seqRight`): `x *> y ()`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_11", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_11(x: Obj, y: Obj) -> Result<Obj, Obj> {
    run_eio(&x)?;
    apply_eio(&y, vec![Obj::boxed(0), Obj::boxed(0)])
}

/// `Lake.instMonadMainM._aux_13` (`Bind.bind`): `x >>= f`.
#[lean_obj::lean_export("Lake.instMonadMainM._aux_13", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_aux_13(x: Obj, f: Obj) -> Result<Obj, Obj> {
    let a = run_eio(&x)?;
    apply_eio(&f, vec![a, Obj::boxed(0)])
}

/// `Lake.instMonadMainM`: `EIO ExitCode`'s `Monad`.
#[lean_obj::lean_export("Lake.instMonadMainM", module = "Lake.Util.MainM")]
pub fn inst_monad_main_m() -> Obj {
    let functor = Obj::new_ctor(0, [map_pap().into_obj(), map_const_pap().into_obj()], 0).finish();
    let applicative = Obj::new_ctor(
        0,
        [
            functor,
            pure_pap().into_obj(),
            seq_pap().into_obj(),
            seq_left_pap().into_obj(),
            seq_right_pap().into_obj(),
        ],
        0,
    )
    .finish();
    Obj::new_ctor(0, [applicative, bind_pap().into_obj()], 0).finish()
}

/// `Lake.instMonadFinallyMainM._aux_1` (`MonadFinally.tryFinally'`): `x`, then `h (some a)` or
/// `h none`; the pair of results, or the first error.
#[lean_obj::lean_export("Lake.instMonadFinallyMainM._aux_1", erased = [0, 1], io, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn inst_monad_finally_aux_1(x: Obj, h: Obj) -> Result<lean_types::Prod<Obj, Obj>, Obj> {
    match run_eio(&x) {
        Ok(a) => {
            let b = apply_eio(
                &h,
                vec![Obj::new_ctor(1, [a.clone()], 0).finish(), Obj::boxed(0)],
            )?;
            Ok(lean_types::Prod::from_obj(
                Obj::new_ctor(0, [a, b], 0).finish(),
            ))
        }
        // the finalizer's error wins over the action's
        Err(e) => {
            apply_eio(&h, vec![Obj::boxed(0), Obj::boxed(0)])?;
            Err(e)
        }
    }
}

/// `Lake.instMonadFinallyMainM`.
#[lean_obj::lean_export("Lake.instMonadFinallyMainM", module = "Lake.Util.MainM")]
pub fn inst_monad_finally_main_m() -> Obj {
    try_finally_pap().into_obj()
}

/// `Lake.instMonadLiftBaseIOMainM._aux_1`: a `BaseIO` action's value.
#[lean_obj::lean_export("Lake.instMonadLiftBaseIOMainM._aux_1", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn inst_monad_lift_base_io_aux_1(x: Obj) -> Result<Obj, Obj> {
    Ok(run_action(&x))
}

/// `Lake.instMonadLiftBaseIOMainM`.
#[lean_obj::lean_export("Lake.instMonadLiftBaseIOMainM", module = "Lake.Util.MainM")]
pub fn inst_monad_lift_base_io_main_m() -> Obj {
    lift_base_io_pap().into_obj()
}

// ----- `MainM`'s operations

/// `Lake.MainM.mk x`: the `EIO ExitCode` action.
#[lean_obj::lean_export("Lake.MainM.mk", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn mk(x: Obj) -> Result<Obj, Obj> {
    run_eio(&x)
}

/// `Lake.MainM.toEIO self`.
#[lean_obj::lean_export("Lake.MainM.toEIO", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn to_eio(x: Obj) -> Result<Obj, Obj> {
    run_eio(&x)
}

/// `Lake.MainM.toBaseIO self`: the result as an `Except ExitCode`.
#[lean_obj::lean_export("Lake.MainM.toBaseIO", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn to_base_io(x: Obj) -> lean_types::init::prelude::Except<lean_types::Boxed<u32>, Obj> {
    let e = match run_eio(&x) {
        Ok(a) => Obj::new_ctor(1, [a], 0).finish(),
        Err(rc) => Obj::new_ctor(0, [rc], 0).finish(),
    };
    lean_types::init::prelude::Except::from_obj(e)
}

/// `Lake.MainM.run self`: the exit code, `0` on success.
#[lean_obj::lean_export("Lake.MainM.run", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn run(x: Obj) -> u32 {
    match run_eio(&x) {
        Ok(_) => 0,
        Err(rc) => rc.unbox().expect("a boxed exit code") as u32,
    }
}

/// `Lake.MainM.exit rc`.
#[lean_obj::lean_export("Lake.MainM.exit", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn exit(rc: u32) -> Result<Obj, Obj> {
    Err(Obj::boxed(rc as usize))
}

/// `Lake.MainM.instMonadExit`: `⟨MainM.exit⟩`.
#[lean_obj::lean_export("Lake.MainM.instMonadExit", module = "Lake.Util.MainM")]
pub fn inst_monad_exit() -> Obj {
    exit_pap().into_obj()
}

/// `Lake.MainM.tryCatchExit f self`: `f rc` on an exit.
#[lean_obj::lean_export("Lake.MainM.tryCatchExit", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn try_catch_exit(f: Obj, x: Obj) -> Result<Obj, Obj> {
    match run_eio(&x) {
        Ok(a) => Ok(a),
        Err(rc) => apply_eio(&f, vec![rc, Obj::boxed(0)]),
    }
}

/// `Lake.MainM.tryCatchError f self`: `f rc` on a nonzero exit (`exit 0` stays).
#[lean_obj::lean_export("Lake.MainM.tryCatchError", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn try_catch_error(f: Obj, x: Obj) -> Result<Obj, Obj> {
    match run_eio(&x) {
        Ok(a) => Ok(a),
        Err(rc) if rc.unbox() == Some(0) => Err(Obj::boxed(0)),
        Err(rc) => apply_eio(&f, vec![rc, Obj::boxed(0)]),
    }
}

/// `Lake.MainM.failure`: `exit 1`.
#[lean_obj::lean_export("Lake.MainM.failure", erased = [0], io, boxed, red_arg(void), red_arg_boxed)]
pub fn failure() -> Result<Obj, Obj> {
    Err(Obj::boxed(1))
}

/// `Lake.MainM.orElse self other`: `other ()` on a nonzero exit (`exit 0` stays).
#[lean_obj::lean_export("Lake.MainM.orElse", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn or_else(x: Obj, other: Obj) -> Result<Obj, Obj> {
    match run_eio(&x) {
        Ok(a) => Ok(a),
        Err(rc) if rc.unbox() == Some(0) => Err(Obj::boxed(0)),
        Err(_) => apply_eio(&other, vec![Obj::boxed(0), Obj::boxed(0)]),
    }
}

/// `Lake.MainM.instAlternative` (private): `⟨MainM.failure, MainM.orElse⟩` over `MainM`'s
/// applicative.
#[lean_obj::lean_export(
    "_private.Lake.Util.MainM.0.Lake.MainM.instAlternative",
    module = "Lake.Util.MainM"
)]
pub fn inst_alternative() -> Obj {
    let applicative = inst_monad_main_m()
        .ctor()
        .expect("a Monad")
        .field(0)
        .clone();
    Obj::new_ctor(
        0,
        [
            applicative,
            failure_pap().into_obj(),
            or_else_pap().into_obj(),
        ],
        0,
    )
    .finish()
}

/// `Lake.MainM.instMonadLog._lam_0`: `OutStream.logEntry out e minLv ansiMode`.
#[lean_obj::lean_export("Lake.MainM.instMonadLog._lam_0", world, boxed)]
pub fn inst_monad_log_lam_0(out: &Obj, min_lv: u8, ansi_mode: u8, e: &Obj) -> Obj {
    crate::util::log::out_stream_log_entry(out, e, min_lv, ansi_mode);
    ok(Obj::boxed(0))
}

/// `Lake.MainM.instMonadLog`: `.stderr` (at `info`, ANSI `auto`).
#[lean_obj::lean_export("Lake.MainM.instMonadLog", module = "Lake.Util.MainM")]
pub fn inst_monad_log() -> Obj {
    log_entry_pap(stderr_stream(), Obj::boxed(1), Obj::boxed(0)).into_obj()
}

/// `LogEntry.error msg` written to standard error (at `info`, ANSI `auto`).
fn log_error_stderr(msg: Obj) {
    let e = Obj::new_ctor(0, [msg], 1).u8(0, 3).finish();
    crate::util::log::out_stream_log_entry(&stderr_stream(), &e, 1, 0);
}

/// `Lake.MainM.error msg rc`: `logError msg; exit rc`.
#[lean_obj::lean_export("Lake.MainM.error", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
pub fn error(msg: lean_obj::LString, rc: u32) -> Result<Obj, Obj> {
    log_error_stderr(msg.into_obj());
    Err(Obj::boxed(rc as usize))
}

/// `Lake.MainM.instMonadError._lam_0`: `MainM.error msg` (exit code 1).
#[lean_obj::lean_export("Lake.MainM.instMonadError._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_error_lam_0(msg: Obj) -> Obj {
    log_error_stderr(msg);
    exit_with(1)
}

/// `Lake.MainM.instMonadError`.
#[lean_obj::lean_export("Lake.MainM.instMonadError", module = "Lake.Util.MainM")]
pub fn inst_monad_error() -> Obj {
    error_pap().into_obj()
}

/// `Lake.MainM.instMonadLiftIO._lam_0` (`MonadError.runIO`): the action's value, or its error
/// logged and `exit 1`.
#[lean_obj::lean_export("Lake.MainM.instMonadLiftIO._lam_0", erased = [0], world, boxed)]
pub fn inst_monad_lift_io_lam_0(x: Obj) -> Obj {
    let r = run_action(&x);
    match out_parts(&r) {
        (0, a) => ok(a),
        (_, e) => {
            let msg = slean_init::system::init::system::io_error::to_string(
                lean_types::init::system::io_error::Error::from_obj(e),
            );
            log_error_stderr(msg.into_obj());
            exit_with(1)
        }
    }
}

/// `Lake.MainM.instMonadLiftIO`.
#[lean_obj::lean_export("Lake.MainM.instMonadLiftIO", module = "Lake.Util.MainM")]
pub fn inst_monad_lift_io() -> Obj {
    lift_io_pap().into_obj()
}

/// `Lake.MainM.runLogIO._redArg._lam_0` (`logToStream e out outLv useAnsi`, the replay's step).
#[lean_obj::lean_export("Lake.MainM.runLogIO._redArg._lam_0", world, boxed)]
pub fn run_log_io_lam_0(out: Obj, out_lv: u8, use_ansi: u8, _acc: Obj, e: &Obj) -> Obj {
    crate::util::log::log_to_stream(
        e,
        lean_types::init::system::io::Stream::from_obj(out),
        out_lv,
        use_ansi != 0,
    );
    Obj::boxed(0)
}

/// `Lake.MainM.runLogIO x cfg`: `(← x.toBaseIO cfg).getDM (exit 1)`.
#[lean_obj::lean_export("Lake.MainM.runLogIO", erased = [0], io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn run_log_io(x: Obj, cfg: &Obj) -> Result<Obj, Obj> {
    crate::util::log::log_io_to_base_io_with(x, cfg).ok_or_else(|| Obj::boxed(1))
}

/// `Lake.MainM.liftLogIO x`: `runLogIO x` with the default `LogConfig`.
#[lean_obj::lean_export("Lake.MainM.liftLogIO", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn lift_log_io(x: Obj) -> Result<Obj, Obj> {
    run_log_io(x, &crate::util::log::default_log_config())
}

/// `Lake.MainM.instMonadLiftLogIO`.
#[lean_obj::lean_export("Lake.MainM.instMonadLiftLogIO", module = "Lake.Util.MainM")]
pub fn inst_monad_lift_log_io() -> Obj {
    lift_log_io_pap().into_obj()
}

/// `Lake.MainM.runLoggerIO._redArg._lam_0` (the logger: `logToStream e out outLv useAnsi`).
#[lean_obj::lean_export("Lake.MainM.runLoggerIO._redArg._lam_0", world, boxed)]
pub fn run_logger_io_lam_0(out: Obj, out_lv: u8, use_ansi: u8, e: &Obj) -> Obj {
    crate::util::log::log_to_stream(
        e,
        lean_types::init::system::io::Stream::from_obj(out),
        out_lv,
        use_ansi != 0,
    );
    Obj::boxed(0)
}

/// `Lake.MainM.liftLoggerIO._redArg._lam_0` (the same logger).
#[lean_obj::lean_export("Lake.MainM.liftLoggerIO._redArg._lam_0", world, boxed)]
pub fn lift_logger_io_lam_0(out: Obj, out_lv: u8, use_ansi: u8, e: &Obj) -> Obj {
    run_logger_io_lam_0(out, out_lv, use_ansi, e)
}

/// Runs a `LoggerIO` action with the logger of a `LogConfig` (`LoggerIO.toBaseIO`), the logger
/// a pap of `logger`.
fn run_logger(x: Obj, cfg: &Obj, logger: fn(Obj, Obj, Obj) -> Closure) -> Result<Obj, Obj> {
    let c = cfg.ctor().expect("a LogConfig");
    let (out_lv, ansi_mode) = (c.u8(1), c.u8(2));
    let out = crate::util::log::out_stream_get(c.field(0));
    let use_ansi = crate::util::log::ansi_mode_is_enabled(out.clone(), ansi_mode);
    let f = logger(
        out.into_obj(),
        Obj::boxed(out_lv as usize),
        Obj::boxed(use_ansi as usize),
    );
    apply_eio(&x, vec![f.into_obj(), Obj::boxed(0)]).map_err(|_| Obj::boxed(1))
}

/// `Lake.MainM.runLoggerIO x cfg`: `(← x.toBaseIO cfg).getDM (exit 1)`.
#[lean_obj::lean_export("Lake.MainM.runLoggerIO", erased = [0], io, boxed, red_arg(x1, x2 borrowed, void), red_arg_boxed)]
pub fn run_logger_io(x: Obj, cfg: &Obj) -> Result<Obj, Obj> {
    run_logger(x, cfg, run_logger_pap)
}

/// `Lake.MainM.liftLoggerIO x`: `runLoggerIO x` with the default `LogConfig`.
#[lean_obj::lean_export("Lake.MainM.liftLoggerIO", erased = [0], io, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn lift_logger_io(x: Obj) -> Result<Obj, Obj> {
    run_logger(x, &crate::util::log::default_log_config(), lift_logger_pap)
}

/// `Lake.MainM.instMonadLiftLoggerIO`.
#[lean_obj::lean_export("Lake.MainM.instMonadLiftLoggerIO", module = "Lake.Util.MainM")]
pub fn inst_monad_lift_logger_io() -> Obj {
    lift_logger_io_pap().into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.MainM.failure._redArg._boxed_const_1", module = "Lake.Util.MainM")] pub c_l_lake_mainm_failure_redarg_boxed_const_1 "Lake.MainM.failure._redArg._boxed_const_1" = { let x_1 = 1u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.MainM.tryCatchError._redArg._boxed_const_1", module = "Lake.Util.MainM")] pub c_l_lake_mainm_trycatcherror_redarg_boxed_const_1 "Lake.MainM.tryCatchError._redArg._boxed_const_1" = { let x_1 = 0u32; boxed(x_1 as usize) } }
}
