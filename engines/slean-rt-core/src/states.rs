//! spec 003 FR27: reference cells that hold a state slean keeps in a form of its own.
//!
//! `grind`, `Sym` and `simp` keep the maps of their states (`Goal.enodeMap`, `Sym.State.inferType`,
//! `Simp.State.cache`, ...) in structures of their own, and a state's Lean fields are brought up to
//! date only when Lean's code looks at them. The state sits in its monad's reference cell, which
//! compiled and interpreted code reads and writes only through `lean_st_ref_get`, `_take`, `_put`
//! and `_swap`:
//!
//! - slean's own code marks the cell when it takes the value up ([`own`]): from then on the value's
//!   Lean fields may be behind.
//! - A read of a marked cell by Lean's code first fills them ([`Form::fill`]) and takes the mark
//!   off. The value is Lean's now, which may change any field of it, in place or by a write.
//! - slean's next access finds no mark and takes the value up again ([`Form::take_up`]), which looks
//!   whether a field was changed.
//!
//! A cell that several threads share is never marked: slean's code takes up what it reads there, and
//! fills what it writes ([`take_up`], [`fill`]). The cells of the monad Lean's code runs in are filled
//! before it runs (`lean_obj::states`), so that a C function may read `m_value` itself.

use crate::lean::*;
use slean_base::sync::OnceLock;

/// The bits of a reference cell's `m_other` that hold its mark: the kind of the state slean's code
/// left in it, or 0. (Bit 0 is [`crate::session::GLOBAL_CELL`].)
const MARK: u8 = 0b1110;
const SHIFT: u32 = 1;
/// The largest kind.
pub const KINDS: usize = 7;

/// How a kind of state passes between slean's form and Lean's. Both take an owned state and answer
/// one.
#[derive(Clone, Copy)]
pub struct Form {
    /// Every field as Lean's code would have it.
    pub fill: fn(*mut lean_object) -> *mut lean_object,
    /// slean's own structures as the fields say, where Lean's code may have changed them.
    pub take_up: fn(*mut lean_object) -> *mut lean_object,
}

static FORMS: [OnceLock<Form>; KINDS] = [const { OnceLock::new() }; KINDS];

/// Registers the states of kind `kind` (1 to [`KINDS`]), before any is made.
pub fn register(kind: u8, form: Form) {
    let _ = FORMS[usize::from(kind) - 1].set(form);
}

fn form(kind: u8) -> Form {
    *FORMS[usize::from(kind) - 1]
        .get()
        .expect("a kind of state registered at start-up")
}

/// [`Form::fill`] of the owned state `v` of kind `kind`.
pub fn fill(kind: u8, v: lean_obj_arg) -> lean_obj_res {
    (form(kind).fill)(v)
}

/// [`Form::take_up`] of the owned state `v` of kind `kind`.
pub fn take_up(kind: u8, v: lean_obj_arg) -> lean_obj_res {
    (form(kind).take_up)(v)
}

/// slean's code is about to use the value of the cell `r`, a state of kind `kind`: taken up and
/// marked, unless the cell is marked already or shared.
///
/// # Safety
/// `r` is a live reference cell holding a state of kind `kind`, which nothing borrows.
#[inline(always)]
pub unsafe fn own(r: b_lean_obj_arg, kind: u8) {
    // SAFETY: a live cell (the caller's contract), whose header is readable.
    if unsafe { (*r).m_other } & MARK != kind << SHIFT {
        // SAFETY: the caller's contract.
        unsafe { own_cell(r, kind) }
    }
}

#[cold]
#[inline(never)]
unsafe fn own_cell(r: b_lean_obj_arg, kind: u8) {
    // SAFETY: a single-threaded cell is this thread's, so its slot and header are its own to write;
    // the value is out of the slot while `take_up` has it.
    unsafe {
        if !lean_is_st(r) {
            return;
        }
        let slot = &raw mut (*lean_to_ref(r)).m_value;
        let v = slot.replace(core::ptr::null_mut());
        slot.write(take_up(kind, v));
        (*r).m_other = (*r).m_other & !MARK | kind << SHIFT;
    }
}

/// Lean's code is about to read the cell `r`: filled if it is marked, and its mark taken off.
///
/// # Safety
/// `r` is a live reference cell, which no other thread writes if it is marked.
#[inline(always)]
pub unsafe fn leave(r: b_lean_obj_arg) {
    // SAFETY: a live cell (the caller's contract), whose header is readable.
    if unsafe { (*r).m_other } & MARK != 0 {
        // SAFETY: the caller's contract.
        unsafe { leave_cell(r) }
    }
}

#[cold]
#[inline(never)]
unsafe fn leave_cell(r: b_lean_obj_arg) {
    // SAFETY: a marked cell is one thread's ([`own_cell`]) or being marked as shared by that thread
    // (`push_children`): its slot and header are this thread's to write.
    unsafe {
        let kind = ((*r).m_other & MARK) >> SHIFT;
        (*r).m_other &= !MARK;
        let slot = &raw mut (*lean_to_ref(r)).m_value;
        let v = slot.replace(core::ptr::null_mut());
        if !v.is_null() {
            slot.write(fill(kind, v));
        }
    }
}

/// Lean's code writes the cell `r`: its value is Lean's.
///
/// # Safety
/// `r` is a live reference cell.
#[inline(always)]
pub(crate) unsafe fn written(r: b_lean_obj_arg) {
    // SAFETY: a live cell (the caller's contract); a marked one is this thread's to write.
    unsafe {
        if (*r).m_other & MARK != 0 {
            (*r).m_other &= !MARK;
        }
    }
}

/// The mark of the cell `r`, for a journal that puts its value back ([`crate::refs`]).
///
/// # Safety
/// `r` is a live reference cell.
pub(crate) unsafe fn mark_of(r: b_lean_obj_arg) -> u8 {
    // SAFETY: a live cell (the caller's contract), whose header is readable.
    unsafe { (*r).m_other & MARK }
}

/// Gives the cell `r` the mark that went with the value put back.
///
/// # Safety
/// `r` is a live single-threaded reference cell of this thread's.
pub(crate) unsafe fn set_mark(r: b_lean_obj_arg, mark: u8) {
    // SAFETY: the caller's contract.
    unsafe { (*r).m_other = (*r).m_other & !MARK | mark }
}
