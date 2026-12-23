//! spec 043 FR19: the reference cells (`ST.Ref`) several threads share, told to hooks as compiled Lean
//! code reads and writes them. A cell that the command being elaborated did not make itself (a cache or
//! a registry an initializer made, one another command left in an extension's state) holds what
//! others put there: a read of it is a read of what they did, and whoever reads it later sees a write.
//!
//! Compiled code reaches a cell only through `lean_st_ref_get`, `_take`, `_put` and `_swap`, which
//! tell of a cell that is persistent or shared between threads: any other is its thread's own work.
//! A command's own cell becomes shared while the command runs, which [`shared`] tells. slean's own Rust code
//! reads and writes cells through [`crate::object::cell_get`] and its siblings, which tell of nothing
//! but a write to a persistent cell, and a port that keeps a cell of its own calls the compiled
//! code's functions in [`crate::task_reads::by_ports`]. Without hooks, each costs one load.

use crate::lean::{b_lean_obj_arg, lean_is_persistent, lean_object};
use crate::object::ref_maybe_mt;
use slean_base::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

/// Who is told of the accesses: each gets the cell's address.
pub struct Hooks {
    /// The cell is about to be read.
    pub read: fn(usize),
    /// The cell was written; whether it is one of the builtin initializers' ([`crate::session`]'s
    /// global cells: the registries slean's ports read).
    pub written: fn(usize, bool),
    /// The cell becomes shared between threads.
    pub shared: fn(usize),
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
                (hooks.read)(cell as usize);
            }
        }
    }
}

/// The cell `r` was written: by compiled code, or by slean's own when `quiet`, which only a persistent
/// cell is told of.
///
/// # Safety
/// `r` is a live reference cell.
#[inline]
pub(crate) unsafe fn written(r: b_lean_obj_arg, quiet: bool) {
    if let Some(hooks) = HOOKS.get() {
        // SAFETY: a live cell (the caller's contract), as the one the bound session has for it.
        unsafe {
            let cell = crate::session::cell_of(r);
            let told = if quiet {
                lean_is_persistent(r) || lean_is_persistent(cell)
            } else {
                ref_maybe_mt(cell)
            };
            if told && !crate::task_reads::in_port() {
                (hooks.written)(cell as usize, crate::session::is_global_cell(r));
            }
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
/// ([`Keeper`]), and that of a state in slean's form ([`crate::states`]).
///
/// # Safety
/// `r` is a live reference cell.
#[inline(always)]
pub(crate) unsafe fn marks<'a>(r: b_lean_obj_arg) -> &'a AtomicU8 {
    // SAFETY: a live cell (the caller's contract): its header's `m_other`, which a cell uses for its
    // marks alone. Threads change it while others read it only through this.
    unsafe { AtomicU8::from_ptr(&raw mut (*r).m_other) }
}
