//! spec 016 FR6: who frees an argument of a `#[lean_export]` function, by each of its C entries: one that C hands over is freed by the Rust
//! function that takes it, or by the entry where that one only borrows it (`lends`); one that C lends, by its caller alone. Every entry is
//! called as compiled Lean calls it, and the object's references are counted before and after.

use lean_obj::{LString, Obj, Value};
use slean_rt_full as _;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// How many references the function sees, by [`Obj::rc`].
fn seen(s: &LString) -> u8 {
    s.as_obj().rc() as u8
}

/// The function has it.
#[lean_obj::lean_export("LentTest.own", boxed, red_arg(x0), red_arg_boxed)]
pub fn own(s: LString, _k: Obj) -> u8 {
    seen(&s)
}

/// C lends it, and the function borrows it.
#[lean_obj::lean_export("LentTest.borrow", boxed, red_arg(x0 borrowed), red_arg_boxed)]
pub fn borrow(s: &LString, _k: Obj) -> u8 {
    seen(s)
}

/// C hands it over, and the function only borrows it.
#[lean_obj::lean_export("LentTest.lent", lends = [0], boxed, red_arg(x0), red_arg_boxed)]
pub fn lent(s: &LString, _k: Obj) -> u8 {
    seen(s)
}

/// As [`lent`], where the short form is only lent it, as one of Lean's can be; and a second one.
#[lean_obj::lean_export("LentTest.both", lends = [0, 1], boxed, red_arg(x0 borrowed), red_arg_boxed)]
pub fn both(s: &LString, k: &Obj) -> u8 {
    seen(s).max(k.rc() as u8)
}

/// The entries as Lean's code calls them: the full form, the short one, and the two that take every argument as an object of its own.
mod c {
    use super::*;
    lean_obj::import! {
        pub fn own(s: LString, k: Obj) -> u8 = "l_LentTest_own";
        pub fn own_red(s: LString) -> u8 = "l_LentTest_own___redArg";
        pub fn own_boxed(s: LString, k: Obj) -> Obj = "l_LentTest_own___boxed";
        pub fn own_red_boxed(s: LString) -> Obj = "l_LentTest_own___redArg___boxed";
        pub fn borrow(s: &LString, k: Obj) -> u8 = "l_LentTest_borrow";
        pub fn borrow_red(s: &LString) -> u8 = "l_LentTest_borrow___redArg";
        pub fn borrow_boxed(s: LString, k: Obj) -> Obj = "l_LentTest_borrow___boxed";
        pub fn borrow_red_boxed(s: LString) -> Obj = "l_LentTest_borrow___redArg___boxed";
        pub fn lent(s: LString, k: Obj) -> u8 = "l_LentTest_lent";
        pub fn lent_red(s: LString) -> u8 = "l_LentTest_lent___redArg";
        pub fn lent_boxed(s: LString, k: Obj) -> Obj = "l_LentTest_lent___boxed";
        pub fn lent_red_boxed(s: LString) -> Obj = "l_LentTest_lent___redArg___boxed";
        pub fn both(s: LString, k: Obj) -> u8 = "l_LentTest_both";
        pub fn both_red(s: &LString) -> u8 = "l_LentTest_both___redArg";
        pub fn both_boxed(s: LString, k: Obj) -> Obj = "l_LentTest_both___boxed";
        pub fn both_red_boxed(s: LString) -> Obj = "l_LentTest_both___redArg___boxed";
    }
}

/// `call` with a text of its own and one more reference held here: the function sees `during` of them, and one is left.
#[track_caller]
fn check(during: u8, call: impl FnOnce(&LString) -> u8) {
    let s = LString::new("a text long enough for an object of its own");
    assert_eq!(s.as_obj().rc(), 1);
    assert_eq!(call(&s), during, "while the function runs");
    assert_eq!(s.as_obj().rc(), 1, "after the call");
}

#[test]
fn each_entry_frees_what_c_hands_over_once() {
    let n = |o: Obj| o.unbox().expect("a small number") as u8;
    let k = || Obj::boxed(0);
    check(2, |s| c::own(s.clone(), k()));
    check(2, |s| c::own_red(s.clone()));
    check(2, |s| n(c::own_boxed(s.clone(), k())));
    check(2, |s| n(c::own_red_boxed(s.clone())));
    check(1, |s| c::borrow(s, k()));
    check(1, |s| c::borrow_red(s));
    check(2, |s| n(c::borrow_boxed(s.clone(), k())));
    check(2, |s| n(c::borrow_red_boxed(s.clone())));
    check(2, |s| c::lent(s.clone(), k()));
    check(2, |s| c::lent_red(s.clone()));
    check(2, |s| n(c::lent_boxed(s.clone(), k())));
    check(2, |s| n(c::lent_red_boxed(s.clone())));
    check(3, |s| c::both(s.clone(), s.clone().into_obj()));
    check(1, |s| c::both_red(s));
    check(3, |s| n(c::both_boxed(s.clone(), s.clone().into_obj())));
    check(2, |s| n(c::both_red_boxed(s.clone())));
}
