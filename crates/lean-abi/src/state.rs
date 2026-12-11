//! State cells (`ST.Ref`, the cell of a `StateRefT` layer): reading and updating the state of a
//! monad handle ([`crate::monad`]).
//!
//! The rule that keeps updates in place and reentrancy sound: [`StateRef::take`] leaves `box(0)`
//! in the cell until [`StateRef::set`], so nothing may call into Lean between the two (Lean code
//! reading the cell meanwhile would see `box(0)`); [`StateRef::modify`] is take, `f`, set, with `f`
//! plain Rust.

use crate::monad::StateRef;
use crate::{Handle, lean_object};
use slean_rt::lean::lean_box;

unsafe extern "C-unwind" {
    fn lean_st_ref_get(r: *mut lean_object) -> *mut lean_object;
    fn lean_st_ref_take(r: *mut lean_object) -> *mut lean_object;
    fn lean_st_ref_put(r: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
    fn lean_st_ref_swap(r: *mut lean_object, a: *mut lean_object) -> *mut lean_object;
}

impl<S: Handle> StateRef<S> {
    /// The state (a new reference).
    pub fn get(&self) -> S {
        unsafe { S::from_raw(lean_st_ref_get(self.as_raw())) }
    }

    /// The state, leaving `box(0)` in the cell until [`StateRef::set`] (so an exclusive state can
    /// be updated in place). Nothing may call into Lean before the `set`.
    pub fn take(&self) -> S {
        unsafe { S::from_raw(lean_st_ref_take(self.as_raw())) }
    }

    /// Replaces the state.
    pub fn set(&self, s: S) {
        unsafe {
            let unit = lean_st_ref_put(self.as_raw(), s.into_raw());
            debug_assert_eq!(unit, lean_box(0));
        }
    }

    /// Replaces the state, returning the previous one.
    pub fn swap(&self, s: S) -> S {
        unsafe { S::from_raw(lean_st_ref_swap(self.as_raw(), s.into_raw())) }
    }

    /// `modify f`: take, `f`, set. `f` must not call into Lean.
    pub fn modify(&self, f: impl FnOnce(S) -> S) {
        let s = self.take();
        self.set(f(s));
    }

    /// `modifyGet f`: take, `f`, set the new state, return the value.
    pub fn modify_get<T>(&self, f: impl FnOnce(S) -> (T, S)) -> T {
        let s = self.take();
        let (t, s) = f(s);
        self.set(s);
        t
    }
}
