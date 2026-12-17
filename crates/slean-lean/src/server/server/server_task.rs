//! Port of `Lean.Server.ServerTask` (`src/Lean/Server/ServerTask.lean`): the thin wrapper over
//! the `Task` API that every task of the language server goes through. New tasks are dedicated
//! (`Task.Priority.dedicated`) so the elaborator cannot starve them; cheap continuations run
//! with `sync := true`. Its `Coe` instance is built here; the derived
//! `Inhabited` is lean-derive's.
//!
//! Type parameters are erased: values of type `α` are `Obj`, actions (`BaseIO α`, `EIO ε α`,
//! `IO α`) and continuations are the Lean closures the caller passed.

use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::lean::server::server_task::{ServerTask, ServerTaskApi};
use lean_types::{List, Task};

/// `Task.Priority.default`.
pub const PRIO_DEFAULT: u32 = 0;
/// `Task.Priority.dedicated`.
pub const PRIO_DEDICATED: u32 = 9;

lean_obj::import! {
    /// `Task.map f t prio sync` (lean.h's `lean_task_map` is an inline over this).
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    /// `Task.bind t f prio sync` (lean.h's `lean_task_bind` is an inline over this).
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
}

/// The task of a server task (a structure of one field: the same object).
fn task_of<A: Value>(t: ServerTask<A>) -> Task<A> {
    Task::from_obj(t.into_obj())
}

/// `Task.map f t (prio) (sync)` on erased values.
pub fn task_map(f: Obj, t: Task<Obj>, prio: u32, sync: bool) -> Task<Obj> {
    Task::from_obj(task_map_core(f, t.into_obj(), prio, u8::from(sync), 0))
}

/// `Task.bind t f (prio) (sync)` on erased values (`f` returns a task).
pub fn task_bind(t: Task<Obj>, f: Obj, prio: u32, sync: bool) -> Task<Obj> {
    Task::from_obj(task_bind_core(t.into_obj(), f, prio, u8::from(sync), 0))
}

/// `Lean.Server.ServerTask.pure x`.
#[lean_obj::lean_export("Lean.Server.ServerTask.pure", erased = [0])]
pub fn pure(x: Obj) -> ServerTask<Obj> {
    ServerTask::mk(Task::pure(x))
}

/// `Lean.Server.ServerTask.get t`.
#[lean_obj::lean_export("Lean.Server.ServerTask.get", erased = [0])]
pub fn get(t: ServerTask<Obj>) -> Obj {
    t.task().get().clone()
}

/// `Lean.Server.ServerTask.wait t` (BaseIO).
#[lean_obj::lean_export("Lean.Server.ServerTask.wait", erased = [0], world, boxed)]
pub fn wait(t: ServerTask<Obj>) -> Obj {
    lean_types::externs::init::system::io::io_wait(task_of(t))
}

/// `Lean.Server.ServerTask.mapCheap f t`: `t.task.map f (sync := true)`.
#[lean_obj::lean_export("Lean.Server.ServerTask.mapCheap", erased = [0, 1], red_arg(x2, x3))]
pub fn map_cheap(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    ServerTask::mk(task_map(f, task_of(t), PRIO_DEFAULT, true))
}

/// `Lean.Server.ServerTask.mapCostly f t`: `t.task.map f (prio := .dedicated)`.
#[lean_obj::lean_export("Lean.Server.ServerTask.mapCostly", erased = [0, 1], red_arg(x2, x3))]
pub fn map_costly(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    ServerTask::mk(task_map(f, task_of(t), PRIO_DEDICATED, false))
}

/// `Lean.Server.ServerTask.bindCheap t f`: `t.task.bind (f · |>.task) (sync := true)` (a server
/// task is its task's object, so `f` serves as is).
#[lean_obj::lean_export("Lean.Server.ServerTask.bindCheap", erased = [0, 1], red_arg(x2, x3))]
pub fn bind_cheap(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    ServerTask::mk(task_bind(task_of(t), f, PRIO_DEFAULT, true))
}

/// `Lean.Server.ServerTask.bindCostly t f`: `t.task.bind (f · |>.task) (prio := .dedicated)`.
#[lean_obj::lean_export("Lean.Server.ServerTask.bindCostly", erased = [0, 1], red_arg(x2, x3))]
pub fn bind_costly(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    ServerTask::mk(task_bind(task_of(t), f, PRIO_DEDICATED, false))
}

/// `Lean.Server.ServerTask.join ts`: the array of the tasks' values, in order, chained with
/// `bindCheap` and `mapCheap` from `pure #[]`.
#[lean_obj::lean_export("Lean.Server.ServerTask.join", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn join(ts: &LArray<ServerTask<Obj>>) -> ServerTask<LArray<Obj>> {
    let mut r = pure(LArray::<Obj>::new().into_obj());
    for t in ts.iter() {
        let t = Shared::new(t.clone());
        let k = crate::server::support::closure_fn(1, move |args| {
            let acc = Shared::new(args.into_iter().next().expect("one argument"));
            let push = crate::server::support::closure_fn(1, move |a| {
                let acc = LArray::<Obj>::from_obj(acc.get().clone());
                acc.push(a.into_iter().next().expect("one argument"))
                    .into_obj()
            });
            map_cheap(push.into_obj(), t.get().clone()).into_obj()
        });
        r = bind_cheap(r, k.into_obj());
    }
    ServerTask::from_obj(r.into_obj())
}

/// `Lean.Server.ServerTask.BaseIO.asTask act`: `BaseIO.asTask (prio := .dedicated) act`.
#[lean_obj::lean_export("Lean.Server.ServerTask.BaseIO.asTask", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn base_io_as_task(act: Obj) -> ServerTask<Obj> {
    ServerTask::mk(lean_types::externs::init::system::io::base_io_as_task(
        act,
        Nat::small(PRIO_DEDICATED as usize),
    ))
}

/// `Lean.Server.ServerTask.BaseIO.mapTaskCheap f t`: `BaseIO.mapTask f t.task (sync := true)`.
#[lean_obj::lean_export("Lean.Server.ServerTask.BaseIO.mapTaskCheap", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn base_io_map_task_cheap(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    ServerTask::mk(lean_types::externs::init::system::io::base_io_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEFAULT as usize),
        true,
    ))
}

/// `Lean.Server.ServerTask.BaseIO.mapTaskCostly f t`: `BaseIO.mapTask f t.task (prio :=
/// .dedicated)`.
#[lean_obj::lean_export("Lean.Server.ServerTask.BaseIO.mapTaskCostly", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn base_io_map_task_costly(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    ServerTask::mk(lean_types::externs::init::system::io::base_io_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEDICATED as usize),
        false,
    ))
}

/// `Lean.Server.ServerTask.BaseIO.bindTaskCheap t f`: `BaseIO.bindTask t.task (ServerTask.task
/// <$> f ·) (sync := true)` (the map is the identity on objects).
#[lean_obj::lean_export("Lean.Server.ServerTask.BaseIO.bindTaskCheap", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn base_io_bind_task_cheap(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    ServerTask::mk(lean_types::externs::init::system::io::base_io_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEFAULT as usize),
        true,
    ))
}

/// `Lean.Server.ServerTask.BaseIO.bindTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.ServerTask.BaseIO.bindTaskCostly", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn base_io_bind_task_costly(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    ServerTask::mk(lean_types::externs::init::system::io::base_io_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEDICATED as usize),
        false,
    ))
}

/// `Lean.Server.ServerTask.EIO.asTask act`: `EIO.asTask (prio := .dedicated) act`.
#[lean_obj::lean_export("Lean.Server.ServerTask.EIO.asTask", erased = [0, 1], world, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn eio_as_task(act: Obj) -> ServerTask<Obj> {
    let t: Task<Obj> =
        slean_init::system::init::system::io::eio_as_task(act, Nat::small(PRIO_DEDICATED as usize))
            .into_obj()
            .pipe(Task::from_obj);
    ServerTask::mk(t)
}

/// `Lean.Server.ServerTask.EIO.mapTaskCheap f t`.
#[lean_obj::lean_export("Lean.Server.ServerTask.EIO.mapTaskCheap", erased = [0, 1, 2], world, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn eio_map_task_cheap(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::eio_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEFAULT as usize),
        true,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.EIO.mapTaskCostly f t`.
#[lean_obj::lean_export("Lean.Server.ServerTask.EIO.mapTaskCostly", erased = [0, 1, 2], world, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn eio_map_task_costly(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::eio_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEDICATED as usize),
        false,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.EIO.bindTaskCheap t f`.
#[lean_obj::lean_export("Lean.Server.ServerTask.EIO.bindTaskCheap", erased = [0, 1, 2], world, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn eio_bind_task_cheap(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::eio_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEFAULT as usize),
        true,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.EIO.bindTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.ServerTask.EIO.bindTaskCostly", erased = [0, 1, 2], world, boxed, red_arg(x3, x4, void), red_arg_boxed)]
pub fn eio_bind_task_costly(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::eio_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEDICATED as usize),
        false,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.IO.asTask act`: `IO.asTask (prio := .dedicated) act`.
#[lean_obj::lean_export("Lean.Server.ServerTask.IO.asTask", erased = [0], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn io_as_task(act: Obj) -> ServerTask<Obj> {
    let r =
        slean_init::system::init::system::io::io_as_task(act, Nat::small(PRIO_DEDICATED as usize));
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.IO.mapTaskCheap f t`.
#[lean_obj::lean_export("Lean.Server.ServerTask.IO.mapTaskCheap", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn io_map_task_cheap(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::io_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEFAULT as usize),
        true,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.IO.mapTaskCostly f t`.
#[lean_obj::lean_export("Lean.Server.ServerTask.IO.mapTaskCostly", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn io_map_task_costly(f: Obj, t: ServerTask<Obj>) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::io_map_task(
        f,
        task_of(t),
        Nat::small(PRIO_DEDICATED as usize),
        false,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.IO.bindTaskCheap t f`.
#[lean_obj::lean_export("Lean.Server.ServerTask.IO.bindTaskCheap", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn io_bind_task_cheap(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::io_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEFAULT as usize),
        true,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.IO.bindTaskCostly t f`.
#[lean_obj::lean_export("Lean.Server.ServerTask.IO.bindTaskCostly", erased = [0, 1], world, boxed, red_arg(x2, x3, void), red_arg_boxed)]
pub fn io_bind_task_costly(t: ServerTask<Obj>, f: Obj) -> ServerTask<Obj> {
    let r = slean_init::system::init::system::io::io_bind_task(
        task_of(t),
        f,
        Nat::small(PRIO_DEDICATED as usize),
        false,
    );
    ServerTask::mk(Task::from_obj(r.into_obj()))
}

/// `Lean.Server.ServerTask.hasFinished t`: `IO.hasFinished t.task`, whether the task state is
/// `finished` (2).
#[lean_obj::lean_export("Lean.Server.ServerTask.hasFinished", erased = [0], world, boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
pub fn has_finished(t: &ServerTask<Obj>) -> bool {
    lean_types::externs::init::system::io::get_task_state(t.task()) == 2
}

/// `Lean.Server.ServerTask.waitAny tasks`: `IO.waitAny (tasks.map (·.task))`.
#[lean_obj::lean_export("Lean.Server.ServerTask.waitAny", erased = [0, 2], world, boxed, red_arg(x1, void), red_arg_boxed)]
pub fn wait_any(tasks: List<ServerTask<Obj>>) -> Obj {
    let tasks: List<Task<Obj>> = List::from_obj(tasks.into_obj());
    lean_types::externs::init::system::io::wait_any(&tasks)
}

/// `Lean.Server.ServerTask.cancel t`: `IO.cancel t.task`.
#[lean_obj::lean_export("Lean.Server.ServerTask.cancel", erased = [0], world, boxed)]
pub fn cancel(t: &ServerTask<Obj>) {
    let _ = lean_types::externs::init::system::io::cancel(t.task());
}

/// `Lean.Task.asServerTask t`: `.mk t`.
#[lean_obj::lean_export("Lean.Task.asServerTask", erased = [0], boxed)]
pub fn as_server_task(t: &Task<Obj>) -> ServerTask<Obj> {
    ServerTask::mk(t.clone())
}

/// `x.pipe(f)`: `f x`, for chains over conversions.
trait Pipe: Sized {
    fn pipe<R>(self, f: impl FnOnce(Self) -> R) -> R {
        f(self)
    }
}
impl<T> Pipe for T {}

/// `ts.mapCheap (·.push a)`-style helper: the list of the server tasks' tasks (same objects).
pub fn tasks_of(ts: &List<ServerTask<Obj>>) -> List<Task<Obj>> {
    List::from_obj(ts.as_obj().clone())
}

/// `Lean.Server.ServerTask.waitAny._auto_1`: the auto-parameter tactic `by exact Nat.zero_lt_succ
/// _` as `waitAny`'s signature elaborates it (syntax without source information).
#[lean_obj::lean_export(
    "Lean.Server.ServerTask.waitAny._auto_1",
    module = "Lean.Server.ServerTask"
)]
pub fn wait_any_auto_1() -> lean_types::init::prelude::Syntax {
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    use lean_types::prelude::*;
    let node = |kind: &[&str], args: Vec<Syntax>| {
        Syntax::node(
            SourceInfo::none(),
            crate::server::support::name(kind),
            lean_obj::LArray::from_vec(args),
        )
    };
    let atom = |s: &str| {
        Syntax::from_obj(
            slean_init::core_data::init::prelude::mk_atom(lean_obj::LString::new(s)).into_obj(),
        )
    };
    let ident = Syntax::ident(
        SourceInfo::none(),
        slean_init::core_data::init::prelude::string_to_raw_substring_prime(
            lean_obj::LString::new("Nat.zero_lt_succ"),
        ),
        crate::server::support::name(&["Nat", "zero_lt_succ"]),
        lean_types::List::nil(),
    );
    let app = node(
        &["Lean", "Parser", "Term", "app"],
        vec![
            ident,
            node(
                &["null"],
                vec![node(&["Lean", "Parser", "Term", "hole"], vec![atom("_")])],
            ),
        ],
    );
    let exact = node(
        &["Lean", "Parser", "Tactic", "exact"],
        vec![atom("exact"), app],
    );
    node(
        &["Lean", "Parser", "Tactic", "tacticSeq"],
        vec![node(
            &["Lean", "Parser", "Tactic", "tacticSeq1Indented"],
            vec![node(&["null"], vec![exact])],
        )],
    )
}

// The compiler's `_redArg` forms (the erased type argument dropped), which compiled callers
// reach: raw objects, as the compiled forms take and return them.

/// `Lean.Server.ServerTask.get._redArg`.
#[lean_obj::lean_export("Lean.Server.ServerTask.get._redArg")]
pub fn get_red_arg(t: Obj) -> Obj {
    get(ServerTask::from_obj(t))
}

/// `Lean.Server.ServerTask.pure._redArg`.
#[lean_obj::lean_export("Lean.Server.ServerTask.pure._redArg")]
pub fn pure_red_arg(x: Obj) -> Obj {
    pure(x).into_obj()
}

/// `Lean.Server.ServerTask.wait._redArg` (`BaseIO`: the value itself).
#[lean_obj::lean_export("Lean.Server.ServerTask.wait._redArg", world, boxed)]
pub fn wait_red_arg(t: Obj) -> Obj {
    wait(ServerTask::from_obj(t))
}

/// `Lean.Server.ServerTask.cancel._redArg` (`BaseIO Unit`).
#[lean_obj::lean_export("Lean.Server.ServerTask.cancel._redArg", world, boxed)]
pub fn cancel_red_arg(t: &Obj) -> Obj {
    cancel(ServerTask::cast_ref(t));
    Obj::boxed(0)
}

/// `Lean.Task.asServerTask._redArg`.
#[lean_obj::lean_export("Lean.Task.asServerTask._redArg", boxed)]
pub fn as_server_task_red_arg(t: &Obj) -> Obj {
    as_server_task(Task::cast_ref(t)).into_obj()
}

// The module's instances (spec 002 FR16: closed terms built once per process).

/// `Lean.Server.instCoeTaskServerTask`: `⟨fun t => ⟨t⟩⟩` (a one-field structure: the task itself).
#[lean_obj::lean_export("Lean.Server.instCoeTaskServerTask", erased = [0])]
pub fn inst_coe_task_server_task() -> lean_types::init::coe::Coe<ServerTask<Obj>> {
    static COE: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        crate::server::support::closure_fn(1, |mut a| a.pop().expect("the task")).into_obj()
    });
    lean_types::init::coe::Coe::from_obj(COE.get().clone())
}

/// `Lean.Server.instCoeTaskServerTask._redArg`.
#[lean_obj::lean_export("Lean.Server.instCoeTaskServerTask._redArg", world, boxed)]
pub fn inst_coe_task_server_task_red_arg() -> Obj {
    inst_coe_task_server_task().into_obj()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "server_task/derived.rs"]
pub mod derived;
