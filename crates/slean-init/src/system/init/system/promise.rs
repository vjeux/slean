//! `Init.System.Promise` (src/Init/System/Promise.lean). `new`, `resolve` and `result?` are the
//! runtime's (`@[extern]`).

use lean_obj::Obj;
use lean_types::init::system::promise::Promise;

/// `IO.Promise.isResolved promise` (BaseIO): `IO.hasFinished promise.result?`.
pub fn is_resolved(promise: &Promise<Obj>) -> bool {
    let task = lean_calls::init::system::promise::result_q(promise);
    // `IO.TaskState.finished`
    lean_calls::init::system::io::get_task_state(&task) == 2
}
