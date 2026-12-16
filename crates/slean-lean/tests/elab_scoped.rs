//! slean_lean::elab::scoped: synchronous Rust continuations as Lean closures that capture no Lean value.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use slean_lean::elab::scoped::scoped_fn;

// Init is not linked: the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
pub extern "C" fn lean_io_eprintln(
    _s: *mut slean_rt::lean::lean_object,
) -> *mut slean_rt::lean::lean_object {
    slean_rt::lean::lean_box(0)
}

/// spec 003 FR13: a scoped closure runs its Rust closure (Lean values and all) while its guard
/// lives, and may build and run scoped closures of its own.
#[test]
fn scoped_closure_runs_while_its_guard_lives() {
    let suffix = LString::new("!");
    let (inner, _inner_scope) = scoped_fn(1, move |args: Vec<Obj>| {
        let a = LString::cast_ref(&args[0]).as_str().to_string();
        LString::new(&(a + suffix.as_str())).into_obj()
    });
    let inner_obj = inner.into_obj();
    let (outer, _outer_scope) = scoped_fn(1, move |args: Vec<Obj>| {
        let a = LString::cast_ref(&args[0]).as_str().to_string();
        // a nested scoped closure, built and run while this one runs
        let (twice, _twice_scope) = scoped_fn(1, |args: Vec<Obj>| {
            let s = LString::cast_ref(&args[0]).as_str().to_string();
            LString::new(&format!("{s}{s}")).into_obj()
        });
        let doubled = twice.apply1(LString::new(&a).into_obj());
        Closure::cast_ref(&inner_obj).apply1(doubled)
    });
    let r = outer.apply1(LString::new("ab").into_obj());
    assert_eq!(LString::cast_ref(&r).as_str(), "abab!");
    let r = outer.apply1(LString::new("c").into_obj());
    assert_eq!(LString::cast_ref(&r).as_str(), "cc!");
}

/// Runs the ignored test `child` of this binary in a child process: it must abort (a panic inside a
/// closure Lean calls cannot unwind through the C ABI) with `message` on its standard error.
fn child_aborts_with(child: &str, message: &str) {
    let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args([
            child,
            "--exact",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .output()
        .expect("the child test ran");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "the child must abort: {stderr}");
    assert!(
        stderr.contains(message),
        "the child's panic names it: {stderr}"
    );
}

/// spec 003 FR13: running a scoped closure after its guard dropped panics (aborting the process)
/// instead of touching the dropped Rust closure.
#[test]
fn scoped_closure_after_its_scope_aborts() {
    child_aborts_with("child_after_scope", "ran after its scope");
}

/// The scenario of [`scoped_closure_after_its_scope_aborts`], in its child process.
#[test]
#[ignore = "run by scoped_closure_after_its_scope_aborts in a child process"]
fn child_after_scope() {
    let (c, scope) = scoped_fn(1, |args: Vec<Obj>| {
        args.into_iter().next().expect("an argument")
    });
    drop(scope);
    // a later scoped closure may reuse the slot: the generation tells them apart
    let (_other, _other_scope) = scoped_fn(1, |_| LString::new("other").into_obj());
    c.apply1(LString::new("x").into_obj());
}

/// spec 003 FR13: the Lean closure of a scoped closure captures no Lean value, so it may cross
/// threads (marked multi-threaded); running it on another thread panics (aborting the process)
/// instead of reaching this thread's Rust closure.
#[test]
fn scoped_closure_on_another_thread_aborts() {
    child_aborts_with("child_other_thread", "ran on another thread");
}

/// The scenario of [`scoped_closure_on_another_thread_aborts`], in its child process.
#[test]
#[ignore = "run by scoped_closure_on_another_thread_aborts in a child process"]
fn child_other_thread() {
    let local = LString::new("local");
    let (c, _scope) = scoped_fn(1, move |_| local.clone().into_obj());
    let r = c.apply1(Obj::boxed(0));
    assert_eq!(LString::cast_ref(&r).as_str(), "local");
    let shared = lean_obj::Shared::new(c.into_obj());
    let _ = std::thread::spawn(move || {
        Closure::cast_ref(shared.get()).apply1(Obj::boxed(0));
    })
    .join();
    unreachable!("the other thread's call aborts the process");
}
