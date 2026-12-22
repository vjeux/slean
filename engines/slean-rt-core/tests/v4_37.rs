//! v4.37's runtime behavior that tests can check from outside (spec 036 FR3).

use slean_rt_core::lean::{LEAN_MAX_SMALL_NAT, lean_box, lean_is_exclusive_obj};

/// spec 036 FR3: a scalar is exclusive (`isExclusiveUnsafe` on a small `Nat`, a constructor without
/// fields or `()`, #15677).
#[test]
fn scalars_are_exclusive_from_v4_37() {
    for n in [0, 1, 42, LEAN_MAX_SMALL_NAT] {
        // SAFETY: a boxed scalar, which the check never dereferences.
        assert_eq!(unsafe { lean_is_exclusive_obj(lean_box(n)) }, 1);
    }
}

/// spec 036 FR3: v4.37's non-linearity aborts (an object marked by `markLinear` used non-linearly
/// under `LEAN_ABORT_ON_NONLINEAR`) print "backtrace:" and the stack before the internal panic,
/// unless `LEAN_BACKTRACE=0`. Run in a child process (this test binary again), which exits.
#[test]
fn nonlinear_aborts_print_the_backtrace_first() {
    if std::env::var_os("NONLINEAR_ABORT_CHILD").is_some() {
        // SAFETY: a fresh array, marked and shared once more: its copy is the abort.
        unsafe {
            use slean_rt_core::lean::*;
            let a = lean_array_push(lean_mk_empty_array(), lean_box(1));
            lean_array_mark_linear_core(a);
            lean_inc(a);
            lean_array_push(a, lean_box(2));
        }
        unreachable!("the array was copied");
    }
    let run = |backtrace: Option<&str>| {
        let mut c = std::process::Command::new(std::env::current_exe().unwrap());
        c.args([
            "--exact",
            "nonlinear_aborts_print_the_backtrace_first",
            "--nocapture",
        ])
        .env("NONLINEAR_ABORT_CHILD", "1")
        .env("LEAN_ABORT_ON_NONLINEAR", "1")
        .env_remove("LEAN_BACKTRACE");
        if let Some(b) = backtrace {
            c.env("LEAN_BACKTRACE", b);
        }
        let out = c.output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let err = run(None);
    let panic = err
        .find("INTERNAL PANIC: array marked by `Array.markLinear` was used non-linearly")
        .expect(&err);
    assert!(err.find("backtrace:").expect(&err) < panic, "{err}");
    assert!(!run(Some("0")).contains("backtrace:"));
}
