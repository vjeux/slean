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
