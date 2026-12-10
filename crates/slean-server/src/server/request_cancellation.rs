//! Port of `Lean.Server.RequestCancellation` (`src/Lean/Server/RequestCancellation.lean`): the
//! cancellation tokens of requests (by a `$/cancelRequest` or by an edit) and the `CancellableM`
//! monad. The monad-generic `CancellableT` functions and the `MonadCancellable` instances stay
//! compiled.
//!
//! `RequestCancellation` is a structure without fields (`box(0)`).

use crate::server::server_task::{PRIO_DEFAULT, task_map};
use crate::support;
use lean_calls::init::system::cancel_token as tk_calls;
use lean_calls::init::system::promise as promise_calls;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::init::system::promise::Promise;
use lean_types::lean::server::request_cancellation::RequestCancellationToken;
use lean_types::lean::server::server_task::ServerTask;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

/// `Lean.Server.RequestCancellationToken.new` (BaseIO).
pub fn request_cancellation_token_new() -> RequestCancellationToken {
    RequestCancellationToken::mk(
        tk_calls::new(),
        tk_calls::new(),
        promise_calls::new(),
        promise_calls::new(),
    )
}

/// `Lean.Server.RequestCancellationToken.cancelByCancelRequest tk` (BaseIO).
pub fn request_cancellation_token_cancel_by_cancel_request(tk: &RequestCancellationToken) {
    let _ = tk_calls::set(tk.cancelled_by_cancel_request());
    let _ = promise_calls::resolve(Obj::boxed(0), tk.request_cancellation_promise());
}

/// `Lean.Server.RequestCancellationToken.cancelByEdit tk` (BaseIO).
pub fn request_cancellation_token_cancel_by_edit(tk: &RequestCancellationToken) {
    let _ = tk_calls::set(tk.cancelled_by_edit());
    let _ = promise_calls::resolve(Obj::boxed(0), tk.edit_cancellation_promise());
}

/// `promise.resultD ()`: `promise.result?.map (sync := true) (·.getD ())`.
fn result_d_unit(p: &Promise<Obj>) -> ServerTask<Obj> {
    let get_d = Closure::from_fn(1, |a| match LOption::<Obj>::cast_ref(&a[0]).get() {
        Some(x) => x.clone(),
        None => Obj::boxed(0),
    });
    let t = promise_calls::result_q(p);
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
pub fn request_cancellation_token_request_cancellation_task(
    tk: &RequestCancellationToken,
) -> ServerTask<Obj> {
    result_d_unit(tk.request_cancellation_promise())
}

/// `Lean.Server.RequestCancellationToken.editCancellationTask tk`.
pub fn request_cancellation_token_edit_cancellation_task(
    tk: &RequestCancellationToken,
) -> ServerTask<Obj> {
    result_d_unit(tk.edit_cancellation_promise())
}

/// `Lean.Server.RequestCancellationToken.cancellationTasks tk`.
pub fn request_cancellation_token_cancellation_tasks(
    tk: &RequestCancellationToken,
) -> List<ServerTask<Obj>> {
    List::from_vec(vec![
        request_cancellation_token_request_cancellation_task(tk),
        request_cancellation_token_edit_cancellation_task(tk),
    ])
}

/// `Lean.Server.RequestCancellationToken.wasCancelledByCancelRequest tk` (BaseIO).
pub fn request_cancellation_token_was_cancelled_by_cancel_request(
    tk: &RequestCancellationToken,
) -> bool {
    tk_calls::is_set(tk.cancelled_by_cancel_request())
}

/// `Lean.Server.RequestCancellationToken.wasCancelledByEdit tk` (BaseIO).
pub fn request_cancellation_token_was_cancelled_by_edit(tk: &RequestCancellationToken) -> bool {
    tk_calls::is_set(tk.cancelled_by_edit())
}

/// `Lean.Server.RequestCancellationToken.wasCancelled tk` (BaseIO).
pub fn request_cancellation_token_was_cancelled(tk: &RequestCancellationToken) -> bool {
    request_cancellation_token_was_cancelled_by_cancel_request(tk)
        || request_cancellation_token_was_cancelled_by_edit(tk)
}

/// `Lean.Server.RequestCancellation.requestCancelled`: `{}`.
pub fn request_cancellation_request_cancelled() -> Obj {
    Obj::boxed(0)
}

/// `Lean.Server.CancellableM.run tk x` (IO): `x tk`.
pub fn cancellable_m_run(tk: RequestCancellationToken, x: Obj) -> Result<Obj, IoError> {
    support::run_io(&x, vec![tk.into_obj()]).map_err(IoError::from_obj)
}

/// `Lean.Server.CancellableM.checkCancelled` (`ReaderT RequestCancellationToken (ExceptT
/// RequestCancellation IO) Unit`): throws `.requestCancelled` once the request was cancelled
/// by a `$/cancelRequest`.
pub fn cancellable_m_check_cancelled(tk: &RequestCancellationToken) -> Result<Obj, IoError> {
    if request_cancellation_token_was_cancelled_by_cancel_request(tk) {
        Ok(Except::<Obj, Obj>::error(request_cancellation_request_cancelled()).into_obj())
    } else {
        Ok(Except::<Obj, Obj>::ok(Obj::boxed(0)).into_obj())
    }
}

/// `Lean.Server.CancellableM.run._redArg tk x` (the erased type argument dropped): its `EST.Out`
/// cell, as compiled callers take it.
pub fn cancellable_m_run_red_arg(tk: Obj, x: Obj) -> Obj {
    lean_obj::closure::est_out(
        cancellable_m_run(RequestCancellationToken::from_obj(tk), x)
            .map_err(lean_obj::Value::into_obj),
    )
}
