//! spec 031 FR88, spec 043 FR5: the values compiled Lean code takes out of tasks, told to a hook
//! (slean-lean's recorder of what a command read). An environment's constants are behind tasks
//! (`Environment.checked`, `AsyncConstantInfo.constInfo`), so code that projects such a task from
//! its structure and gets its value reads them without calling any of slean's ports, which record
//! what their callers read. The functions compiled code gets a task's value from (`Task.get`,
//! `IO.wait`, `IO.waitAny`), and the ones that apply its closures to it (`Task.map`, `Task.bind`,
//! `BaseIO.mapTask` and those built on them), tell the hook that value first. slean's own Rust code
//! gets a task's value from [`crate::task::task_value`], which tells no one, and maps an
//! environment's tasks in [`by_ports`]. Without a hook, each costs one load.

use crate::lean::lean_object;
use core::cell::Cell;
use slean_base::sync::OnceLock;

/// Told a value as compiled code takes it out of a task (borrowed for the call).
pub type Hook = fn(*mut lean_object);

static HOOK: OnceLock<Hook> = OnceLock::new();

thread_local! {
    /// How many [`by_ports`] scopes this thread is in.
    static BY_PORTS: Cell<u32> = const { Cell::new(0) };
}

/// Sets the hook (once per process).
pub fn set_hook(hook: Hook) {
    let _ = HOOK.set(hook);
}

/// `f`, whose maps and binds of tasks are a port's over an environment's own tasks, and whose reads
/// and writes of cells ([`crate::cell_reads`]) are a port's of a cell it keeps: the port reads
/// nothing of the value, or records what it reads.
pub fn by_ports<R>(f: impl FnOnce() -> R) -> R {
    /// Leaves the scope, also on unwinding.
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            BY_PORTS.with(|n| n.set(n.get() - 1));
        }
    }
    BY_PORTS.with(|n| n.set(n.get() + 1));
    let _scope = Scope;
    f()
}

slean_base::noted! {
    pub(crate) fn note { by_ports: cell(BY_PORTS) }
}

/// Whether this thread is in a [`by_ports`] scope.
#[inline]
pub(crate) fn in_port() -> bool {
    BY_PORTS.with(Cell::get) != 0
}

/// Whether a map or bind made now tells the value its closure is applied to.
#[inline]
pub(crate) fn telling() -> bool {
    HOOK.get().is_some() && !in_port()
}

/// Compiled code takes the value `v` out of a task.
#[inline]
pub(crate) fn taken(v: *mut lean_object) {
    if let Some(hook) = HOOK.get() {
        hook(v);
    }
}
