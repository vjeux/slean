//! What the process has loaded is held by its name, on each system.

use slean_os::objects::{self, Object};
use std::ffi::{CString, c_void};
use std::path::Path;

/// A library that no program of slean's has from the start.
const LATE: &str = match () {
    () if cfg!(windows) => "mpr.dll",
    () if cfg!(target_vendor = "apple") => "/usr/lib/libbz2.1.0.dylib",
    () => "libBrokenLocale.so.1",
};

fn load() -> *mut c_void {
    objects::load(&CString::new(LATE).unwrap(), true).expect("the system has it")
}

/// spec 015 FR65: an object is held by the name that the loader has given it, however many others there are, and is the one that was meant: not one that lies elsewhere, nor one that's
/// gone. As long as it's held it stays, whoever else lets it go.
#[test]
fn an_object_is_held_by_its_name() {
    let before = objects::objects();
    let handle = load();
    let all = objects::objects();
    // (what it's linked with may have come along)
    let is_it = |o: &&Object| o.path().file_name() == Path::new(LATE).file_name();
    assert!(!before.iter().any(|o| is_it(&o)), "it was there");
    let late = all.iter().find(is_it).expect("it was loaded");
    let held = late.hold().expect("it's loaded");
    let name = CString::new(late.path().as_os_str().as_encoded_bytes()).unwrap();
    assert_eq!(objects::loaded_from(&name), Some(late.base));
    let is_there = || objects::objects().contains(late);
    // SAFETY: the handle above, and nobody uses what's there but by `held`.
    unsafe { objects::unload(handle) };
    assert!(is_there(), "it's held");
    // (each that the process has, the program too; but Linux' own one is of no file)
    let is_a_file = |o: &&Object| !o.path().starts_with("linux-vdso.so.1");
    let refused: Vec<_> = all
        .iter()
        .filter(is_a_file)
        .filter(|o| o.hold().is_none())
        .collect();
    assert!(refused.is_empty(), "{refused:?}");
    // (one that lies elsewhere)
    let elsewhere = Object {
        base: late.base + 4096,
        ..late.clone()
    };
    assert!(elsewhere.hold().is_none());
    drop(held);
    // (macOS may keep what came with the system)
    assert!(cfg!(target_vendor = "apple") || !is_there());
    assert_eq!(late.hold().is_some(), is_there());
}
