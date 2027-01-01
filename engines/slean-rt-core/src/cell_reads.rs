//! spec 043 FR19: the reference cells (`ST.Ref`) several threads share, told to hooks as compiled Lean
//! code reads and writes them. A cell that the command being elaborated did not make itself (a cache or
//! a registry an initializer made, one another command left in an extension's state) holds what
//! others put there: a read of it is a read of what they did, and whoever reads it later sees a write.
//! So does every other object with a state of its own ([`Stateful`]).
//!
//! Compiled code reaches a cell only through `lean_st_ref_get`, `_take`, `_put` and `_swap`, which
//! tell of a cell that is persistent or shared between threads: any other is its thread's own work.
//! A command's own cell becomes shared while the command runs, which [`shared`] tells. slean's own Rust code
//! reads and writes cells through [`crate::object::cell_get`] and its siblings, which tell of nothing
//! but a write to a persistent cell, and a port that keeps a cell of its own calls the compiled
//! code's functions in [`crate::task_reads::by_ports`]. Without hooks, each costs one load.

use crate::frame::{AsObj as _, Borrowed};
use crate::lean::{
    LeanMaxCtorTag, LeanRef, LeanTask, b_lean_obj_arg, lean_ctor_get, lean_ctor_num_objs,
    lean_is_persistent, lean_is_scalar, lean_object, lean_ptr_tag,
};
use crate::object::ref_maybe_mt;
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

/// Who is told of the accesses: each gets the cell's address, and `read` and `written` whether it is a registry, one that a builtin
/// initializer made ([`a_builtin_made`]) and slean's ports read.
pub struct Hooks {
    /// The cell is about to be read.
    pub read: fn(usize, bool),
    /// The cell, the flag of a cancellation token of slean's own, is about to be read: by work that asks whether it's still wanted.
    pub token: fn(usize),
    /// The cell is about to be written, which [`Hooks::written`] follows: whoever reads it from here on may find that.
    pub writes: fn(usize),
    /// The cell was written.
    pub written: fn(usize, bool),
    /// Whether the cell of a builtin initializer's, by the address that the program has for it, is no registry: it keeps what somebody has worked out.
    pub is_a_cache: fn(usize) -> bool,
    /// The cell becomes shared between threads, or a [`Stateful`] is made.
    pub shared: fn(usize),
    /// Which state it's in is about to be asked for; a task's only while it hasn't ended.
    pub asked: fn(Stateful),
    /// It's in another state.
    pub changed: fn(Stateful),
    /// It's a lock that was taken (`true`) or freed.
    pub lock: fn(Stateful, bool),
}

/// An object that commands can keep and change besides cells: a promise, known by its task, which is what those have
/// who wait for it; a task, which another command may cancel; a lock; a SAT solver.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stateful {
    pub address: usize,
    /// Whether it's persistent, as what an initializer makes is.
    pub persistent: bool,
    pub task: bool,
    /// The context it was made in, for a task that hasn't ended ([`crate::task_context`]; 0: none, or not known).
    pub context: usize,
}

static HOOKS: OnceLock<Hooks> = OnceLock::new();

/// Sets the hooks (once per process).
pub fn set_hooks(hooks: Hooks) {
    let _ = HOOKS.set(hooks);
}

/// Whether anyone is told.
#[inline]
pub(crate) fn on() -> bool {
    HOOKS.get().is_some()
}

/// Compiled code is about to read the cell `r`.
///
/// # Safety
/// `r` is a live reference cell.
#[inline]
pub(crate) unsafe fn read(r: b_lean_obj_arg) {
    if let Some(hooks) = HOOKS.get() {
        // SAFETY: a live cell (the caller's contract), as the one the bound session has for it.
        unsafe {
            let cell = crate::session::cell_of(r);
            if ref_maybe_mt(cell) && !crate::task_reads::in_port() {
                (hooks.read)(cell as usize, is_a_registry(r, hooks));
            }
        }
    }
}

/// Compiled code is about to ask whether a cancellation token of slean's own is set, whose flag the cell `r` is.
pub fn asks_a_token(r: Borrowed<'_>) {
    if let Some(hooks) = HOOKS.get() {
        // SAFETY: a live cell (borrowed), as the one the bound session has for it.
        let cell = unsafe { crate::session::cell_of(r.obj()) };
        // SAFETY: as above.
        if unsafe { ref_maybe_mt(cell) } && !crate::task_reads::in_port() {
            (hooks.token)(cell as usize);
        }
    }
}

/// A write of the cell `r` is told of, just before it and just after it: one by compiled code where the cell is shared, and one by slean's own (`quiet`) where it's persistent.
///
/// # Safety
/// `r` is a live reference cell, and the write is one of it.
#[inline]
pub(crate) unsafe fn told_of<T>(r: b_lean_obj_arg, quiet: bool, write: impl FnOnce() -> T) -> T {
    let Some(hooks) = HOOKS.get() else {
        return write();
    };
    // SAFETY: a live cell (the caller's contract), as the one the bound session has for it.
    let (cell, is_told) = unsafe {
        let cell = crate::session::cell_of(r);
        let is_told = if quiet {
            lean_is_persistent(r) || lean_is_persistent(cell)
        } else {
            ref_maybe_mt(cell)
        };
        (cell, is_told && !crate::task_reads::in_port())
    };
    if !is_told {
        return write();
    }
    // (`modify` has said so as it took the value out)
    if quiet || !crate::object::is_taken(cell) {
        (hooks.writes)(cell as usize);
    }
    let its = write();
    // SAFETY: as above.
    (hooks.written)(cell as usize, unsafe { is_a_registry(r, hooks) });
    its
}

/// Compiled code is about to take the value of the cell `r` out, to put another one there.
///
/// # Safety
/// `r` is a live reference cell.
#[inline]
pub(crate) unsafe fn takes(r: b_lean_obj_arg) {
    if let Some(hooks) = HOOKS.get() {
        // SAFETY: a live cell (the caller's contract), as the one the bound session has for it.
        let cell = unsafe { crate::session::cell_of(r) };
        // SAFETY: as above.
        if unsafe { ref_maybe_mt(cell) } && !crate::task_reads::in_port() {
            (hooks.writes)(cell as usize);
        }
    }
}

/// The cell `r`, one thread's until now, becomes shared.
#[inline]
pub(crate) fn shared(r: *mut lean_object) {
    if let Some(hooks) = HOOKS.get() {
        (hooks.shared)(r as usize);
    }
}

/// `o` as the hooks are told of it.
fn stateful(o: Borrowed<'_>) -> Stateful {
    let o = o.obj();
    // SAFETY: a live object, borrowed.
    let (persistent, task) = unsafe { (lean_is_persistent(o), lean_ptr_tag(o) == LeanTask as u8) };
    Stateful {
        address: o as usize,
        persistent,
        task,
        context: match task {
            true => crate::task_context::of(o as usize),
            false => 0,
        },
    }
}

/// `o`, which has a state, was made.
pub fn made(o: Borrowed<'_>) {
    crate::init_watch::note_create(o.obj());
    shared(o.obj());
}

/// Compiled code is about to ask which state `o` is in.
pub(crate) fn asked(o: Borrowed<'_>) {
    if let Some(hooks) = HOOKS.get() {
        (hooks.asked)(stateful(o));
    }
}

/// Compiled code has changed the state of `o`.
pub fn changed(o: Borrowed<'_>) {
    crate::init_watch::note_write(o.obj());
    if let Some(hooks) = HOOKS.get() {
        (hooks.changed)(stateful(o));
    }
}

/// Compiled code has taken the lock `o`, or freed it.
pub(crate) fn lock(o: Borrowed<'_>, taken: bool) {
    crate::init_watch::note_write(o.obj());
    if let Some(hooks) = HOOKS.get() {
        (hooks.lock)(stateful(o), taken);
    }
}

/// Slean's own code that keeps some of what a cell should hold elsewhere, or in a form of its own: each has
/// a mark in the headers of such cells (beside [`crate::session::GLOBAL_CELL`] and those of
/// [`crate::states`]), and code that puts
/// the real thing in one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Keeper {
    /// Entries that wait for the builtin table they belong to (slean-lean's `keyed_decls_attribute`).
    BuiltinEntries = 0x02,
    /// The values realized for an environment, kept in parts (slean-lean's `environment`).
    RealizedValues = 0x04,
}

/// The mark of a cell that a builtin initializer made ([`a_builtin_made`]).
pub(crate) const BUILTIN: u8 = 0x40;
const _: () = assert!(
    BUILTIN & (crate::session::GLOBAL_CELL | KEPT | crate::layout::LEAN_LINEAR_MARK_MASK) == 0
);

/// `value` is what a builtin initializer made for a constant: if it's a cell, or has one in it (a `Std.Mutex`, an attribute with its table), that's marked, and whoever is told of its writes hears whose it is.
/// (So it is in every process. [`crate::session::GLOBAL_CELL`] is there only in one that has sessions.)
///
/// # Safety
/// `value` is a live object, or a scalar.
pub unsafe fn a_builtin_made(value: b_lean_obj_arg) {
    // SAFETY: the caller's contract; what a constructor's object holds lives as long.
    unsafe {
        let mark = |o: *mut lean_object| {
            if !lean_is_scalar(o) && lean_ptr_tag(o) == LeanRef as u8 {
                marks(o).fetch_or(BUILTIN, Ordering::Relaxed);
            }
        };
        mark(value);
        if !lean_is_scalar(value) && lean_ptr_tag(value) <= LeanMaxCtorTag as u8 {
            (0..lean_ctor_num_objs(value)).for_each(|i| mark(lean_ctor_get(value, i)));
        }
    }
}

/// Whether the cell `r` is a builtin initializer's, and no cache.
///
/// # Safety
/// `r` is a live reference cell.
unsafe fn is_a_registry(r: b_lean_obj_arg, hooks: &Hooks) -> bool {
    // SAFETY: the caller's contract.
    let marks = unsafe { marks(r) }.load(Ordering::Relaxed);
    marks & BUILTIN != 0 && !(hooks.is_a_cache)(r as usize)
}

const KEEPERS: [Keeper; 2] = [Keeper::BuiltinEntries, Keeper::RealizedValues];
/// The keepers' marks.
pub(crate) const KEPT: u8 = Keeper::BuiltinEntries as u8 | Keeper::RealizedValues as u8;

/// Has a cell's keeper put in it what Lean code should find.
static SETTLE: OnceLock<fn(Keeper, b_lean_obj_arg)> = OnceLock::new();

/// spec 017 FR72: `settle`, the same function at each call, is called with `by` and the cell `r` before
/// compiled Lean code reads or writes the cell, until [`settled`].
///
/// # Safety
/// `r` is a live reference cell.
pub unsafe fn unsettled(r: b_lean_obj_arg, by: Keeper, settle: fn(Keeper, b_lean_obj_arg)) {
    let _ = SETTLE.set(settle);
    // SAFETY: the caller's contract.
    unsafe { marks(r) }.fetch_or(by as u8, Ordering::SeqCst);
}

/// The cell `r` holds what Lean code should find in it, as far as `by` is concerned.
///
/// # Safety
/// `r` is a live reference cell.
pub unsafe fn settled(r: b_lean_obj_arg, by: Keeper) {
    // SAFETY: the caller's contract.
    unsafe { marks(r) }.fetch_and(!(by as u8), Ordering::SeqCst);
}

/// Whether the cell `r` is `by`'s still.
///
/// # Safety
/// `r` is a live reference cell.
pub unsafe fn is_unsettled(r: b_lean_obj_arg, by: Keeper) -> bool {
    // SAFETY: the caller's contract.
    unsafe { marks(r) }.load(Ordering::SeqCst) & by as u8 != 0
}

/// Compiled code is about to read or write the cell `r`.
///
/// # Safety
/// `r` is a live reference cell.
#[inline(always)]
pub(crate) unsafe fn settle(r: b_lean_obj_arg) {
    // SAFETY: the caller's contract.
    let marks = unsafe { marks(r) }.load(Ordering::SeqCst);
    if marks & KEPT != 0 {
        settle_marked(r, marks);
    }
}

#[cold]
fn settle_marked(r: b_lean_obj_arg, marks: u8) {
    let Some(settle) = SETTLE.get() else { return };
    for by in KEEPERS {
        if marks & by as u8 != 0 {
            settle(by, r);
        }
    }
}

/// The byte of the marks in the header of the cell `r`: [`crate::session::GLOBAL_CELL`], the keepers'
/// ([`Keeper`]), that of a state in slean's form ([`crate::states`]), and [`BUILTIN`].
///
/// # Safety
/// `r` is a live reference cell.
#[inline(always)]
pub(crate) unsafe fn marks<'a>(r: b_lean_obj_arg) -> &'a AtomicU8 {
    // SAFETY: a live cell (the caller's contract): its header's `m_other`, which a cell uses for its
    // marks alone. Threads change it while others read it only through this.
    unsafe { AtomicU8::from_ptr(&raw mut (*r).m_other) }
}
