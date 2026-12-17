//! spec 002 FR30: a Rust driver's main module initializer (`lean_main::initialize_imports`) runs its
//! imports' initializers in order, as Lean's generated `initialize_<Main>` does, and stops at the
//! first `IO` error, which it returns: the drivers (`lake`, `leanchecker`, `leanexport`) link
//! nothing of their modules' compiled code, C or `.ir`.

use lean_obj::Obj;
use lean_obj::closure::{decode_est_out, est_out};
use slean_rt::lean::lean_object;
use slean_rt_full as _;
use std::sync::atomic::{AtomicUsize, Ordering};

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    slean_rt::lean::lean_box(0)
}

/// The initializers run, in order: each pushes its digit (`RUN = RUN * 10 + digit`).
static RUN: AtomicUsize = AtomicUsize::new(0);

fn run(digit: usize) {
    RUN.store(RUN.load(Ordering::SeqCst) * 10 + digit, Ordering::SeqCst);
}

fn first(builtin: u8) -> Obj {
    run(1);
    assert_eq!(builtin, 1, "builtin is passed on");
    est_out(Ok(Obj::boxed(0)))
}

fn second(_: u8) -> Obj {
    run(2);
    est_out(Ok(Obj::boxed(0)))
}

fn failing(_: u8) -> Obj {
    run(3);
    est_out(Err(Obj::boxed(42)))
}

fn never(_: u8) -> Obj {
    run(9);
    est_out(Ok(Obj::boxed(0)))
}

/// spec 002 FR30: every import's initializer runs in order and the result is the `IO` unit; an
/// error stops the chain (the next initializer does not run) and is the result.
#[test]
fn imports_initialize_in_order_and_stop_at_an_error() {
    let ok = lean_obj::lean_main::initialize_imports(1, &[first, second]);
    assert_eq!(decode_est_out(ok).unwrap().unbox(), Some(0));
    assert_eq!(RUN.swap(0, Ordering::SeqCst), 12);
    let err = lean_obj::lean_main::initialize_imports(1, &[first, failing, never]);
    assert_eq!(decode_est_out(err).unwrap_err().unbox(), Some(42));
    assert_eq!(RUN.swap(0, Ordering::SeqCst), 13);
}
