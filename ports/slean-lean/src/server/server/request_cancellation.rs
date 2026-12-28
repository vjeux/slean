//! Port of `Lean.Server.RequestCancellation` (`src/Lean/Server/RequestCancellation.lean`): the
//! cancellation tokens of requests (by a `$/cancelRequest` or by an edit) and the `CancellableM`
//! monad. The monad-generic `CancellableT` functions and the `MonadCancellable` instances work
//! over the caller's dictionaries.
//!
//! `RequestCancellation` is a structure without fields (`box(0)`).

use crate::server::server::server_task::{PRIO_DEFAULT, task_map};
use crate::server::support;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::init::system::promise::Promise;
use lean_types::lean::server::request_cancellation::{
    RequestCancellationToken, RequestCancellationTokenApi,
};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

/// `Lean.Server.RequestCancellationToken.new` (BaseIO).
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.new", world, boxed)]
pub fn request_cancellation_token_new() -> RequestCancellationToken {
    RequestCancellationToken::mk(
        slean_init::system::init::system::cancel_token::new(),
        slean_init::system::init::system::cancel_token::new(),
        lean_types::externs::init::system::promise::new(),
        lean_types::externs::init::system::promise::new(),
    )
}

/// `Lean.Server.RequestCancellationToken.cancelByCancelRequest tk` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.RequestCancellationToken.cancelByCancelRequest",
    world,
    boxed
)]
pub fn request_cancellation_token_cancel_by_cancel_request(tk: &RequestCancellationToken) {
    let _ = slean_init::system::init::system::cancel_token::set(tk.cancelled_by_cancel_request());
    let _ = lean_types::externs::init::system::promise::resolve(
        Obj::boxed(0),
        tk.request_cancellation_promise(),
    );
}

/// `Lean.Server.RequestCancellationToken.cancelByEdit tk` (BaseIO).
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.cancelByEdit", world, boxed)]
pub fn request_cancellation_token_cancel_by_edit(tk: &RequestCancellationToken) {
    let _ = slean_init::system::init::system::cancel_token::set(tk.cancelled_by_edit());
    let _ = lean_types::externs::init::system::promise::resolve(
        Obj::boxed(0),
        tk.edit_cancellation_promise(),
    );
}

/// `promise.resultD ()`: `promise.result?.map (sync := true) (·.getD ())`.
fn result_d_unit(p: &Promise<Obj>) -> ServerTask<Obj> {
    let get_d =
        crate::server::support::closure_fn(1, |a| match LOption::<Obj>::cast_ref(&a[0]).get() {
            Some(x) => x.clone(),
            None => Obj::boxed(0),
        });
    let t = lean_types::externs::init::system::promise::result_q(p);
    ServerTask::from_obj(
        task_map(
            get_d.into_obj(),
            lean_types::Task::from_obj(t.into_obj()),
            PRIO_DEFAULT,
            true,
        )
        .into_obj(),
    )
}

/// `Lean.Server.RequestCancellationToken.requestCancellationTask tk`.
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.requestCancellationTask", boxed)]
pub fn request_cancellation_token_request_cancellation_task(
    tk: &RequestCancellationToken,
) -> ServerTask<Obj> {
    result_d_unit(tk.request_cancellation_promise())
}

/// `Lean.Server.RequestCancellationToken.editCancellationTask tk`.
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.editCancellationTask", boxed)]
pub fn request_cancellation_token_edit_cancellation_task(
    tk: &RequestCancellationToken,
) -> ServerTask<Obj> {
    result_d_unit(tk.edit_cancellation_promise())
}

/// `Lean.Server.RequestCancellationToken.cancellationTasks tk`.
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.cancellationTasks", boxed)]
pub fn request_cancellation_token_cancellation_tasks(
    tk: &RequestCancellationToken,
) -> List<ServerTask<Obj>> {
    List::from_vec(vec![
        request_cancellation_token_request_cancellation_task(tk),
        request_cancellation_token_edit_cancellation_task(tk),
    ])
}

/// `Lean.Server.RequestCancellationToken.wasCancelledByCancelRequest tk` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.RequestCancellationToken.wasCancelledByCancelRequest",
    world,
    boxed
)]
pub fn request_cancellation_token_was_cancelled_by_cancel_request(
    tk: &RequestCancellationToken,
) -> bool {
    slean_init::system::init::system::cancel_token::is_set(tk.cancelled_by_cancel_request())
}

/// `Lean.Server.RequestCancellationToken.wasCancelledByEdit tk` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.RequestCancellationToken.wasCancelledByEdit",
    world,
    boxed
)]
pub fn request_cancellation_token_was_cancelled_by_edit(tk: &RequestCancellationToken) -> bool {
    slean_init::system::init::system::cancel_token::is_set(tk.cancelled_by_edit())
}

/// `Lean.Server.RequestCancellationToken.wasCancelled tk` (BaseIO).
#[lean_obj::lean_export("Lean.Server.RequestCancellationToken.wasCancelled", world, boxed)]
pub fn request_cancellation_token_was_cancelled(tk: &RequestCancellationToken) -> bool {
    request_cancellation_token_was_cancelled_by_cancel_request(tk)
        || request_cancellation_token_was_cancelled_by_edit(tk)
}

/// `Lean.Server.RequestCancellation.requestCancelled`: `{}`.
#[lean_obj::lean_export(
    "Lean.Server.RequestCancellation.requestCancelled",
    module = "Lean.Server.RequestCancellation"
)]
pub fn request_cancellation_request_cancelled() -> Obj {
    Obj::boxed(0)
}

/// `Lean.Server.CancellableM.run tk x` (IO): `x tk`.
#[lean_obj::lean_export("Lean.Server.CancellableM.run", erased = [0], io, boxed)]
pub fn cancellable_m_run(tk: RequestCancellationToken, x: Obj) -> Result<Obj, IoError> {
    support::run_io(&x, vec![tk.into_obj()]).map_err(IoError::from_obj)
}

/// `Lean.Server.CancellableM.checkCancelled` (`ReaderT RequestCancellationToken (ExceptT
/// RequestCancellation IO) Unit`): throws `.requestCancelled` once the request was cancelled
/// by a `$/cancelRequest`.
#[lean_obj::lean_export("Lean.Server.CancellableM.checkCancelled", io, boxed)]
pub fn cancellable_m_check_cancelled(tk: &RequestCancellationToken) -> Result<Obj, IoError> {
    if request_cancellation_token_was_cancelled_by_cancel_request(tk) {
        Ok(Except::<Obj, Obj>::error(request_cancellation_request_cancelled()).into_obj())
    } else {
        Ok(Except::<Obj, Obj>::ok(Obj::boxed(0)).into_obj())
    }
}

/// `Lean.Server.CancellableM.run._redArg tk x` (the erased type argument dropped): its `EST.Out`
/// cell, as compiled callers take it.
#[lean_obj::lean_export("Lean.Server.CancellableM.run._redArg", world, boxed)]
pub fn cancellable_m_run_red_arg(tk: Obj, x: Obj) -> Obj {
    lean_obj::closure::est_out(
        cancellable_m_run(RequestCancellationToken::from_obj(tk), x)
            .map_err(lean_obj::Value::into_obj),
    )
}

// The monad-generic definitions (plain Rust over the caller's `Monad` dictionary).

/// `tk.wasCancelledByCancelRequest`, a `BaseIO Bool` action (a closure of the world). It can't fail, so what it returns is the
/// `Bool` itself.
fn was_cancelled_by_cancel_request_action(tk: RequestCancellationToken) -> Closure {
    Closure::from_fn_with(vec![tk.into_obj()], 1, |c, _| {
        let tk = RequestCancellationToken::cast_ref(&c[0]);
        Obj::boxed(request_cancellation_token_was_cancelled_by_cancel_request(tk) as usize)
    })
}

/// `Lean.Server.CancellableT.run tk x`: `x tk`.
#[lean_obj::lean_export("Lean.Server.CancellableT.run", erased = [0, 1])]
pub fn cancellable_t_run(tk: RequestCancellationToken, x: Obj) -> Obj {
    Closure::from_obj(x).into_apply1(tk.into_obj())
}

/// `Lean.Server.CancellableT.run._redArg`.
#[lean_obj::lean_export("Lean.Server.CancellableT.run._redArg")]
pub fn cancellable_t_run_red_arg(tk: Obj, x: Obj) -> Obj {
    cancellable_t_run(RequestCancellationToken::from_obj(tk), x)
}

/// `Lean.Server.CancellableT.checkCancelled tk`: in `m`, `.error .requestCancelled` once the
/// token was cancelled by a cancel request (asked through the `MonadLiftT BaseIO m` lift), else
/// `.ok ()`. `CancellableT m` is a `ReaderT` over an `ExceptT`: `read` is a `pure` that the rest is bound to, and what's asked goes
/// into `ExceptT` by a `map`. Both are the caller's, so a monad that keeps no law sees them.
#[lean_obj::lean_export("Lean.Server.CancellableT.checkCancelled", erased = [0], boxed, red_arg(x1, x2, x3 borrowed), red_arg_boxed)]
pub fn cancellable_t_check_cancelled(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    tk: &RequestCancellationToken,
) -> Obj {
    use crate::data::monad::Dict;
    // The instances are the continuations' captures (spec 003 FR13).
    let d = Dict::new(&inst_monad);
    d.bind_with(
        d.pure(ok(tk.clone().into_obj())),
        vec![d.inst(), inst_lift.into_obj()],
        |c, read| {
            let d = Dict::of(&c[0]);
            let tk = match value_of(read) {
                Ok(tk) => RequestCancellationToken::from_obj(tk),
                Err(e) => return d.pure(error(e)),
            };
            let asked = Closure::from_obj(c[1].take()).into_apply2(
                Obj::boxed(0),
                was_cancelled_by_cancel_request_action(tk).into_obj(),
            );
            d.bind_with(d.map(ok, asked), vec![d.inst()], |c, cancelled| {
                let d = Dict::of(&c[0]);
                match value_of(cancelled) {
                    // `RequestCancellation.requestCancelled`: the empty structure.
                    Ok(b) if support::to_bool(&b) => d.pure(error(Obj::boxed(0))),
                    Ok(_) => d.pure(ok(Obj::boxed(0))),
                    Err(e) => d.pure(error(e)),
                }
            })
        },
    )
}

/// `Except.ok a`.
fn ok(a: Obj) -> Obj {
    Except::<Obj, Obj>::ok(a).into_obj()
}
/// `Except.error e`.
fn error(e: Obj) -> Obj {
    Except::<Obj, Obj>::error(e).into_obj()
}
/// What an `Except` holds.
fn value_of(x: Obj) -> Result<Obj, Obj> {
    let x = Except::<Obj, Obj>::from_obj(x);
    match x.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone()),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// `Lean.Server.instMonadCancellableCancellableTOfMonadOfMonadLiftTBaseIO`:
/// `⟨CancellableT.checkCancelled⟩`.
#[lean_obj::lean_export("Lean.Server.instMonadCancellableCancellableTOfMonadOfMonadLiftTBaseIO", erased = [0])]
pub fn inst_monad_cancellable_cancellable_t_of_monad_of_monad_lift_t_base_io(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
) -> lean_types::lean::server::request_cancellation::MonadCancellable<Obj> {
    Value::from_obj(
        Closure::from_fn_with(
            vec![inst_monad.into_obj(), inst_lift.into_obj()],
            1,
            |c, a| {
                cancellable_t_check_cancelled(
                    Value::from_obj(c[0].take()),
                    Value::from_obj(c[1].take()),
                    RequestCancellationToken::cast_ref(&a[0]),
                )
            },
        )
        .into_obj(),
    )
}

/// `Lean.Server.instMonadCancellableCancellableTOfMonadOfMonadLiftTBaseIO._redArg`.
#[lean_obj::lean_export(
    "Lean.Server.instMonadCancellableCancellableTOfMonadOfMonadLiftTBaseIO._redArg"
)]
pub fn inst_monad_cancellable_cancellable_t_of_monad_of_monad_lift_t_base_io_red_arg(
    inst_monad: Obj,
    inst_lift: Obj,
) -> Obj {
    inst_monad_cancellable_cancellable_t_of_monad_of_monad_lift_t_base_io(
        Value::from_obj(inst_monad),
        Value::from_obj(inst_lift),
    )
    .into_obj()
}

/// `Lean.Server.instMonadCancellableOfMonadLift`: `⟨liftM MonadCancellable.checkCancelled⟩`.
#[lean_obj::lean_export("Lean.Server.instMonadCancellableOfMonadLift", erased = [0, 1])]
pub fn inst_monad_cancellable_of_monad_lift(
    inst_lift: lean_types::init::prelude::MonadLift<Obj>,
    inst: lean_types::lean::server::request_cancellation::MonadCancellable<Obj>,
) -> lean_types::lean::server::request_cancellation::MonadCancellable<Obj> {
    Value::from_obj(
        Closure::from_obj(inst_lift.into_obj()).into_apply2(Obj::boxed(0), inst.into_obj()),
    )
}

/// `Lean.Server.instMonadCancellableOfMonadLift._redArg`.
#[lean_obj::lean_export("Lean.Server.instMonadCancellableOfMonadLift._redArg")]
pub fn inst_monad_cancellable_of_monad_lift_red_arg(inst_lift: Obj, inst: Obj) -> Obj {
    inst_monad_cancellable_of_monad_lift(Value::from_obj(inst_lift), Value::from_obj(inst))
        .into_obj()
}

/// `Lean.Server.RequestCancellation.check`: `MonadCancellable.checkCancelled` (the instance's one
/// field).
#[lean_obj::lean_export("Lean.Server.RequestCancellation.check", erased = [0], boxed)]
pub fn request_cancellation_check(
    inst: &lean_types::lean::server::request_cancellation::MonadCancellable<Obj>,
) -> Obj {
    inst.as_obj().clone()
}

/// `Lean.Server.RequestCancellation.check._redArg`.
#[lean_obj::lean_export("Lean.Server.RequestCancellation.check._redArg", boxed)]
pub fn request_cancellation_check_red_arg(inst: &Obj) -> Obj {
    inst.clone()
}
