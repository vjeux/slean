//! spec 031 FR129: what the functions Lean code calls tell `lake build`'s plan of what they saw or did
//! outside Lean: the observation when they have one, and, when they have none, that there was something.
#![cfg(all(feature = "abi", unix))]

use slean_base::observe::{Event, set_hook, set_on};
use slean_rt_core::io::*;
use slean_rt_core::lean::*;
use slean_rt_core::observe::own;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;
use std::sync::Mutex;

static TOLD: Mutex<Vec<String>> = Mutex::new(Vec::new());

fn hook(e: &Event<'_>) {
    let told = match e {
        Event::Unknown { .. } => "unknown".to_string(),
        Event::Stat { follow, stamp, .. } => format!("stat {follow} {}", stamp.is_some()),
        Event::Accessed { .. } => "accessed".to_string(),
        Event::Read { stamp, .. } => format!("read {}", stamp.is_some()),
        Event::List { names, .. } => format!("list {}", names.is_some()),
        Event::Env { value, .. } => format!("env {}", value.is_some()),
        Event::Mutate { what, changed, .. } => format!("{what} {changed}"),
        other => format!("{other:?}"),
    };
    TOLD.lock().unwrap().push(told);
}

/// What `f` tells.
fn told(f: impl FnOnce()) -> Vec<String> {
    TOLD.lock().unwrap().clear();
    f();
    TOLD.lock().unwrap().clone()
}

/// A call of a function of the runtime on live objects it borrows, its owned result released.
macro_rules! call {
    ($f:ident($($a:expr),*)) => {
        // SAFETY: the function's contract: each argument is a live object, or a scalar; its result is owned.
        unsafe { lean_dec($f($($a),*)) }
    };
}

/// `f` of the Lean string `s`.
fn with(s: &str, f: impl FnOnce(*mut lean_object)) {
    let s = slean_rt_core::lean::mk_string(s);
    f(s);
    // SAFETY: the string made above, owned.
    unsafe { lean_dec(s) }
}

/// The handle an open in Lean's `mode` gives, if it gives one.
fn open(path: &str, mode: u8) -> Option<*mut lean_object> {
    let mut handle = None;
    // SAFETY: an owned `IO` result, whose handle gets a reference of its own before it is released.
    with(path, |p| unsafe {
        let r = lean_io_prim_handle_mk(p, mode);
        if lean_io_result_is_ok(r) {
            let h = lean_io_result_get_value(r);
            lean_inc(h);
            handle = Some(h);
        }
        lean_dec(r);
    });
    handle
}

#[test]
fn what_a_function_does_not_say_is_unknown() {
    // SAFETY: once per process: the runtime's handle class registered.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    assert!(set_hook(hook));
    set_on(true);
    let dir = std::env::temp_dir().join(format!("slean-told-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("sub")).unwrap();
    std::fs::write(dir.join("file"), "text").unwrap();
    let at = |p: &str| dir.join(p).to_string_lossy().into_owned();

    // Nothing to hand over: the clock, an object's address.
    let clock = || call!(lean_io_mono_ms_now());
    assert_eq!(told(clock), ["unknown"]);
    let address = || {
        slean_rt_core::lean_h_exports::lean_ptr_addr(lean_box(0));
    };
    assert_eq!(told(address), ["unknown"]);
    // slean's own code knows what it asked the time for.
    assert_eq!(told(|| own(clock)), [""; 0]);

    let env = |n: &str| told(|| with(n, |n| call!(lean_io_getenv(n))));
    assert_eq!(env("PATH"), ["env true"]);
    assert_eq!(env("SLEAN_TOLD_NOBODY_SETS"), ["env false"]);

    // A file by its stamp; its bytes with it, but not who locks it or whether it is a terminal.
    let mut h = None;
    assert_eq!(told(|| h = open(&at("file"), 0)), ["read true"]);
    let h = h.expect("the file");
    assert_eq!(told(|| call!(lean_io_prim_handle_read(h, 9))), [""; 0]);
    let line = || call!(lean_io_prim_handle_get_line(h));
    assert_eq!(told(line), [""; 0]);
    let lock = || call!(lean_io_prim_handle_try_lock(h, 0));
    assert_eq!(told(lock), ["unknown"]);
    let tty = || {
        // SAFETY: a live handle, borrowed.
        unsafe { lean_io_prim_handle_is_tty(h) };
    };
    assert_eq!(told(tty), ["unknown"]);
    // SAFETY: the handle's last reference.
    unsafe { lean_dec(h) };
    assert_eq!(
        told(|| assert!(open(&at("none"), 0).is_none())),
        ["read false"]
    );

    let metadata = |f: &str| told(|| with(&at(f), |f| call!(lean_io_metadata(f))));
    assert_eq!(metadata("file"), ["stat true true", "accessed"]);
    assert_eq!(metadata("none"), ["stat true false"]);
    // (nobody looks at when it was last read)
    let own_metadata = || own(|| with(&at("file"), |f| call!(lean_io_metadata(f))));
    assert_eq!(told(own_metadata), ["stat true true"]);
    // The entries' order, which the names alone do not tell, by the directory's stamp.
    assert_eq!(
        told(|| with(&at(""), |d| call!(lean_io_read_dir(d)))),
        ["stat true true", "list true"]
    );

    // A change that was made, one there was no need for, those that found nothing where they need
    // something, and one that failed otherwise.
    let made = |d: &str| told(|| with(&at(d), |d| call!(lean_io_create_dir(d))));
    assert_eq!(made("new"), ["create-dir true"]);
    assert_eq!(made("new"), ["create-dir false"]);
    assert_eq!(made("none/new"), ["stat false false"]);
    assert_eq!(made("sub/../file2/new"), ["stat false false"]);
    let removed = || told(|| with(&at("file"), |f| call!(lean_io_remove_file(f))));
    assert_eq!(removed(), ["remove true"]);
    assert_eq!(removed(), ["stat false false"]);
    let write = |f: &str| told(|| assert!(open(&at(f), 1).is_none()));
    assert_eq!(write("none/f"), ["stat false false"]);
    assert_eq!(write("sub"), ["unknown"]);

    // A file that the caller reads by itself, by what it was before that, whatever became of it meanwhile. It isn't asked for where nobody hears of
    // it, and whoever hears only afterwards is told that nothing is known, not that no file was there.
    let read = |f: &str, before: bool, after: bool| {
        std::fs::write(dir.join("there"), "text").unwrap();
        let read = || {
            set_on(before);
            let (seen, file) = (slean_rt_core::observe::outside(), dir.join(f));
            let was = seen.before_a_read(&file);
            let _ = std::fs::remove_file(&file);
            set_on(after);
            seen.is_read(&file, was);
        };
        told(read)
    };
    assert_eq!(read("there", true, true), ["read true"]);
    assert_eq!(read("none", true, true), ["read false"]);
    assert_eq!(read("there", false, true), ["unknown"]);
    assert_eq!(read("there", false, false), [""; 0]);

    set_on(false);
    let _ = std::fs::remove_dir_all(&dir);
}
