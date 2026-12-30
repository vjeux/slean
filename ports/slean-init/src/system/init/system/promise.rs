//! `Init.System.Promise` (src/Init/System/Promise.lean). `new`, `resolve` and `result?` are the
//! runtime's (`@[extern]`).

use lean_obj::Obj;
use lean_types::init::system::promise::Promise;

/// `IO.Promise.isResolved promise` (BaseIO): `IO.hasFinished promise.result?`.
#[lean_obj::lean_export("IO.Promise.isResolved", erased = [0], world, boxed, reads = threads, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn is_resolved(promise: &Promise<Obj>) -> bool {
    let task = lean_types::externs::init::system::promise::result_q(promise);
    // `IO.TaskState.finished`
    lean_types::externs::init::system::io::get_task_state(&task) == 2
}

lean_obj::import! {
    /// `Task.map`'s runtime entry (lean.h's `lean_task_map` with `keep_alive` false).
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: bool, keep_alive: bool) -> Obj = "lean_task_map_core";
    /// `Option.getOrBlock!` (private, the runtime's): a closure.
    pap fn get_or_block_pap() -> lean_obj::closure::Closure = "lean_option_get_or_block" / 1;
}

/// `IO.Promise.result! promise`: `promise.result?.map (sync := true) Option.getOrBlock!`, a task
/// that panics and blocks if the promise is dropped unresolved (a `Task.map`, so it does not run
/// once nothing holds it).
#[lean_obj::lean_export("IO.Promise.result!", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn result_bang(promise: &Promise<Obj>) -> lean_types::Task<Obj> {
    use lean_obj::Value as _;
    let t = lean_types::externs::init::system::promise::result_q(promise);
    lean_types::Task::from_obj(task_map_core(
        get_or_block_pap().into_obj(),
        t.into_obj(),
        0,
        true,
        false,
    ))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.System.Promise.0.IO.PromisePointed", module = "Init.System.Promise")] pub c_l_private_init_system_promise_0_io_promisepointed "_private.Init.System.Promise.0.IO.PromisePointed" = { boxed(0) } }
}
