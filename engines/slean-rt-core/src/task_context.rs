//! Contexts that follow tasks ("frames follow tasks"): a hook registered by
//! slean-record captures the context current on the thread that creates a task (its recording
//! frame) and installs it on the thread that runs the task's closure, so that what the task
//! reads is recorded in the frame of the query that spawned it (spec 031 FR88). Nothing is
//! registered unless something records; then a task's creation costs the hook's `capture` (a
//! thread-local check), and its runs and its end one atomic load each while no task carries a
//! context. Whether nobody is to hear of a panic goes with a task in the same way
//! ([`crate::panics::unheard`]).

use slean_base::sync::{Mutex, OnceLock};
use std::cell::Cell;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The hooks: `capture` returns the creating thread's context (0 for none), told whether a program makes the task ([`by_a_program`]), `enter` installs a
/// captured context on the current thread while a task runs and `exit` removes it, `release`
/// drops a captured context once its task can no longer run. That's done with a task's lock held, so nothing goes with it that runs code or is a task.
#[derive(Clone, Copy)]
pub struct TaskContextHooks {
    pub capture: fn(bool) -> usize,
    pub enter: fn(usize),
    pub exit: fn(usize),
    pub release: fn(usize),
}

static HOOKS: OnceLock<TaskContextHooks> = OnceLock::new();

/// What a task has of whoever made it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Context {
    /// The hooks' ([`TaskContextHooks::capture`]), or 0.
    captured: usize,
    /// Whether nobody is to hear of a panic that it comes to.
    is_unheard: bool,
}

/// The contexts of those tasks that have one (by the task object's address, unique while it lives).
static CONTEXTS: Mutex<Option<HashMap<usize, Context>>> = Mutex::new(None);

/// How many contexts [`CONTEXTS`] holds, read without its lock.
static LIVE: AtomicUsize = AtomicUsize::new(0);

/// Registers the hooks (once per process); whether they were registered now.
pub fn set_task_context_hooks(hooks: TaskContextHooks) -> bool {
    HOOKS.set(hooks).is_ok()
}

fn contexts() -> slean_base::sync::MutexGuard<'static, Option<HashMap<usize, Context>>> {
    CONTEXTS.lock().unwrap_or_else(|e| e.into_inner())
}

/// A task was created on this thread: carry this thread's context to it.
pub(crate) fn created(task: usize) {
    let hooks = HOOKS.get();
    let its = Context {
        captured: hooks.map_or(0, |h| (h.capture)(BY_A_PROGRAM.get())),
        is_unheard: crate::panics::is_unheard(),
    };
    if its == Context::default() {
        return;
    }
    let old = contexts()
        .get_or_insert_with(HashMap::new)
        .insert(task, its);
    match old {
        // The leftover of a task freed without notice at the same address.
        Some(old) => release(old),
        None => {
            LIVE.fetch_add(1, Ordering::Relaxed);
        }
    }
}

fn release(its: Context) {
    if its.captured != 0
        && let Some(h) = HOOKS.get()
    {
        (h.release)(its.captured);
    }
}

thread_local! {
    /// The tasks that this thread makes are a program's ([`by_a_program`]).
    static BY_A_PROGRAM: Cell<bool> = const { Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { by_a_program: cell(BY_A_PROGRAM) }
}

/// Lean code calls a function that makes tasks: what this thread makes until the guard drops is a program's. That one can keep it, ask whether it has ended, and have it run as long as it
/// likes. (slean's own code makes its tasks by functions of its own, and nobody sees when one of those ends.)
pub(crate) fn by_a_program() -> slean_base::scoped::Set<bool> {
    slean_base::scoped::set(&BY_A_PROGRAM, true)
}

/// The context that `task` was created in, unless it has ended (0: none, or not known).
pub(crate) fn of(task: usize) -> usize {
    its(task).captured
}

fn its(task: usize) -> Context {
    if LIVE.load(Ordering::Relaxed) == 0 {
        return Context::default();
    }
    let contexts = contexts();
    let its = contexts.as_ref().and_then(|m| m.get(&task).copied());
    its.unwrap_or_default()
}

/// What a task's run has of its context: gone with it ([`exit`]).
pub(crate) struct Entered {
    captured: usize,
    _is_heard: Option<slean_base::scoped::Set<bool>>,
}

/// The task's closure is about to run on this thread: installs its context; returns what
/// [`exit`] takes afterwards.
pub(crate) fn enter(task: usize) -> Entered {
    let its = its(task);
    if its.captured != 0
        && let Some(h) = HOOKS.get()
    {
        (h.enter)(its.captured);
    }
    Entered {
        captured: its.captured,
        // (a task can run in the middle of other work, which may be heard where the task isn't, or the other way round)
        _is_heard: crate::panics::as_the_work_of(its.is_unheard),
    }
}

/// The task's closure returned: removes the context [`enter`] installed.
pub(crate) fn exit(entered: Entered) {
    if entered.captured != 0
        && let Some(h) = HOOKS.get()
    {
        (h.exit)(entered.captured);
    }
}

/// The task finished or was freed: its context can go.
pub(crate) fn finished(task: usize) {
    if LIVE.load(Ordering::Relaxed) == 0 {
        return;
    }
    let its = contexts().as_mut().and_then(|m| m.remove(&task));
    if let Some(its) = its {
        LIVE.fetch_sub(1, Ordering::Relaxed);
        release(its);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    thread_local! {
        static CURRENT: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    }
    static RELEASED: Mutex<Vec<usize>> = Mutex::new(Vec::new());

    fn capture(_: bool) -> usize {
        CURRENT.with(|c| c.borrow().last().copied().unwrap_or(0))
    }
    fn enter_hook(ctx: usize) {
        CURRENT.with(|c| c.borrow_mut().push(ctx));
    }
    fn exit_hook(_ctx: usize) {
        CURRENT.with(|c| {
            c.borrow_mut().pop();
        });
    }
    fn release(ctx: usize) {
        RELEASED.lock().unwrap().push(ctx);
    }

    /// spec 031 FR88: a task created inside a context runs in it, on another thread too, every
    /// time it runs (a `bind` task runs twice), and its context is released once, when it
    /// finishes; a task created outside any context runs in none.
    #[test]
    fn tasks_run_in_their_creators_context() {
        set_task_context_hooks(TaskContextHooks {
            capture,
            enter: enter_hook,
            exit: exit_hook,
            release,
        });
        // No context where it is created: nothing is carried.
        created(0x1000);
        assert_eq!(enter(0x1000).captured, 0);
        finished(0x1000);
        // Created in context 7, run on another thread twice.
        CURRENT.with(|c| c.borrow_mut().push(7));
        created(0x2000);
        CURRENT.with(|c| c.borrow_mut().pop());
        let seen = slean_base::thread::spawn(|| {
            let mut seen = Vec::new();
            for _ in 0..2 {
                let ctx = enter(0x2000);
                seen.push(capture(false));
                exit(ctx);
                seen.push(capture(false));
            }
            seen
        })
        .join()
        .unwrap();
        assert_eq!(seen, vec![7, 0, 7, 0]);
        assert!(RELEASED.lock().unwrap().is_empty());
        finished(0x2000);
        finished(0x2000);
        assert_eq!(*RELEASED.lock().unwrap(), vec![7]);
        assert_eq!(LIVE.load(Ordering::Relaxed), 0);
        // A task run inside another context (a `sync` task resolved on a busy thread) runs in
        // its own, then the thread's context comes back.
        CURRENT.with(|c| c.borrow_mut().push(9));
        created(0x3000);
        CURRENT.with(|c| c.borrow_mut().push(5));
        let ctx = enter(0x3000);
        assert_eq!(capture(false), 9);
        exit(ctx);
        assert_eq!(capture(false), 5);
        finished(0x3000);
    }
}
