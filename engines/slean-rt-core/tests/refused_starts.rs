//! spec 010 FR122: a program that the system refuses to start leaves no pipe open. Its own process: it lowers the process's limits.
#![cfg(all(feature = "abi", unix))]

use slean_rt_core::lean::*;
use slean_rt_core::process::lean_io_process_spawn;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// `IO.Process.spawn {cmd := "true", stdin, stdout and stderr := .piped}`: whether it was started.
fn starts() -> bool {
    // SAFETY: a `SpawnArgs` as Lean lays it out (its three modes, each `.piped`, five object fields, then two `Bool`s), passed owned; the result is released.
    unsafe {
        let modes = lean_alloc_ctor(0, 0, 3);
        (0..3).for_each(|i| lean_ctor_set_uint8(modes, i, 0));
        let asked = lean_alloc_ctor(0, 5, 2);
        let (program, none) = (mk_string("true"), lean_box(0));
        let fields = [
            modes,
            program,
            lean_mk_empty_array(),
            none,
            lean_mk_empty_array(),
        ];
        for (i, field) in (0..).zip(fields) {
            lean_ctor_set(asked, i, field);
        }
        lean_ctor_set_uint8(asked, 5 * 8, 1);
        lean_ctor_set_uint8(asked, 5 * 8 + 1, 0);
        let r = lean_io_process_spawn(asked);
        let started = lean_io_result_is_ok(r);
        lean_dec(r);
        started
    }
}

/// The soft limit that this process has of `what`, and that one changed to `to`.
fn limited(what: libc::c_int, to: libc::rlim_t) {
    // SAFETY: a plain C struct, filled in by the first call.
    unsafe {
        let mut limit: libc::rlimit = std::mem::zeroed();
        let what = what.try_into().unwrap();
        assert_eq!(libc::getrlimit(what, &mut limit), 0);
        limit.rlim_cur = to.min(limit.rlim_max);
        assert_eq!(libc::setrlimit(what, &limit), 0);
    }
}

/// How many of the first descriptors are open.
fn open() -> usize {
    // SAFETY: a question about a number, whatever it stands for.
    let is_open = |fd: &i32| unsafe { libc::fcntl(*fd, libc::F_GETFD) } != -1;
    (0..256).filter(is_open).count()
}

/// spec 010 FR122: no pipe of a program that wasn't started stays open: where there's no descriptor for its second or third pipe, and where the system has no place for one
/// process more. (Red first: a `lake build` that was short of files once had 312 of its 1,024 taken so at its end.)
#[test]
fn a_program_that_is_refused_leaves_no_pipe() {
    // SAFETY: once, before any Lean object of this test: the handle class and Lean's signals.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    assert!(starts());
    let before = open();
    // SAFETY: a descriptor that's opened and closed.
    let next = unsafe {
        let next = libc::dup(0);
        libc::close(next);
        libc::rlim_t::try_from(next).unwrap()
    };
    for left in [2, 3, 4, 5] {
        limited(libc::RLIMIT_NOFILE as _, next + left);
        assert!(!starts(), "{left} descriptors");
        assert_eq!(open(), before, "{left} descriptors");
    }
    limited(libc::RLIMIT_NOFILE as _, 256);
    limited(libc::RLIMIT_NPROC as _, 1);
    // (whoever may exceed the limit, as root, has it started)
    if !starts() {
        assert_eq!(open(), before, "no place for a process");
    }
}
