//! spec 003 FR14, FR25, spec 015 FR34, FR65: the libraries that a process has, as the loader has them: whose functions may be
//! a declaration's native code, whatever became of their files, and which names nobody has. (With whole programs, beside
//! stock Lean: `cargo xtask lake-precompile-check`, "libraries".)
#![cfg(target_os = "linux")]

use slean_ir::abi::{self, Object};
use slean_os::objects;
use std::ffi::{CString, OsStr, c_void};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A function of this program's under the name of a module's initializer, which it hides below: slean's `lean` has those
/// of its other tools.
#[unsafe(no_mangle)]
pub extern "C" fn initialize_SleanHiddenProbe() -> u32 {
    7
}

/// And one of its functions.
#[unsafe(no_mangle)]
pub extern "C" fn l_SleanHiddenProbe_kept() -> u32 {
    7
}

/// An empty directory of this test's.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("slean-libraries-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The shared library at `path` of the C text `c`, linked with `more`.
fn library(path: &Path, c: &str, more: &[&OsStr]) {
    let source = path.with_extension("c");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&source, c).unwrap();
    let mut cc = Command::new("cc");
    cc.args(["-shared", "-fPIC", "-o"])
        .arg(path)
        .arg(&source)
        .args(more);
    let said = cc.output().expect("a C compiler");
    let why = String::from_utf8_lossy(&said.stderr);
    assert!(said.status.success(), "{cc:?}: {why}");
}

fn load(path: &Path) -> *mut c_void {
    let path = CString::new(path.as_os_str().as_bytes()).unwrap();
    objects::load(&path, true).unwrap()
}

/// Closes the handle that [`load`] gave.
fn close(handle: *mut c_void) {
    unsafe extern "C" {
        fn dlclose(handle: *mut c_void) -> std::ffi::c_int;
    }
    // SAFETY: closed once by each test, which uses nothing of the library's afterwards that it hasn't kept.
    assert_eq!(unsafe { dlclose(handle) }, 0);
}

/// The library of this process that has the function `name`, which is a native one.
fn with(name: &str) -> Object {
    let p = abi::lookup_native(name);
    assert!(!p.is_null(), "{name}");
    let has = |o: &Object| o.symbol(name) == p;
    let mut all = Object::libraries().into_iter().filter(has);
    all.next()
        .unwrap_or_else(|| panic!("{name}: no library has it"))
}

/// spec 003 FR25: a library's functions are native code wherever its file is by now and whatever its path looks like; what it
/// calls is told by what was loaded; and it is what the loader has of its file, by any path to that. (They were found by the
/// file's path, as `/proc/self/maps` has it.)
#[test]
fn a_library_is_known_whatever_became_of_its_file() {
    let dir = scratch("files");
    let paths: [&[u8]; 4] = [b"plain", b"a\nb", b"x.so (deleted)", b"caf\xe9"];
    for (i, name) in paths.into_iter().enumerate() {
        let at = dir.join(OsStr::from_bytes(name)).join("lib (deleted)");
        let calls = "extern int puts(const char *);";
        let c = format!("{calls}\nint slean_file_{i}(void) {{ return puts(\"\"); }}\n");
        library(&at, &c, &[]);
        load(&at);
        let function = format!("slean_file_{i}");
        let known = with(&function);
        assert!(known.is_of(&at) && !known.is_program());
        let link = dir.join(format!("link-{i}"));
        std::os::unix::fs::symlink(&at, &link).unwrap();
        assert!(known.is_of(&link) && !known.is_of(&dir.join("plain")));
        std::fs::rename(at.parent().unwrap(), dir.join(format!("moved-{i}"))).unwrap();
        // (something is loaded since: the libraries are asked for again)
        let other = dir.join(format!("other-{i}.so"));
        library(&other, &format!("int slean_other_{i};\n"), &[]);
        load(&other);
        assert_eq!(with(&function), known);
        assert!(known.is_of(&at), "loaded from there");
        let calls = known.takes().expect("what it calls");
        assert!(calls.iter().any(|c| c == "puts"), "{calls:?}");
        assert!(!calls.contains(&function), "{calls:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR25: so are those of a library that the loaded one needs, and its modules' initializers; what this program is
/// linked with came with it, and is none.
#[test]
fn a_library_that_another_one_needs_is_one_too() {
    let dir = scratch("needed");
    let (inner, outer) = (dir.join("inner.so"), dir.join("outer.so"));
    library(
        &inner,
        "int initialize_SleanInner(void) { return 1; }\nint slean_inner(void) { return 2; }\n",
        &[],
    );
    let runs: &OsStr = OsStr::new("-Wl,--no-as-needed,-rpath,$ORIGIN");
    library(
        &outer,
        "int slean_outer(void) { return 3; }\n",
        &[runs, inner.as_os_str()],
    );
    load(&outer);
    let of_inner = with("slean_inner");
    assert_ne!(of_inner, with("slean_outer"));
    let objects = Object::with("initialize_SleanInner");
    assert_eq!(objects, [of_inner]);
    assert!(objects[0].runs("initialize_SleanInner"));
    for name in ["system", "execve", "dlsym"] {
        assert!(!abi::lookup_symbol(name).is_null() && abi::lookup_native(name).is_null());
    }
    let of_the_system = |o: &Object| !o.symbol("malloc").is_null();
    assert!(!Object::libraries().iter().any(of_the_system));
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 015 FR34, FR65: a name that nobody has is known to be nobody's without the loader, whose every miss writes a message;
/// one that a library has, or that was registered, is found; and so is one of the C library's math functions.
#[test]
fn a_name_that_nobody_has_is_not_asked_of_the_loader() {
    let dir = scratch("names");
    let at = dir.join("names.so");
    library(
        &at,
        "int slean_named(void) { return 1; }\ndouble cbrt(double x) { return x; }\n",
        &[],
    );
    load(&at);
    abi::register_symbol("slean_registered", 0x1234);
    objects::last_error();
    // (a library's filter lets a few names pass that it lacks)
    let asked = |i: &u32| {
        assert!(abi::lookup_native(&format!("slean_nobody_has_{i}")).is_null());
        assert!(Object::with(&format!("initialize_Nobody_{i}")).is_empty());
        objects::last_error().is_some()
    };
    let asked = (0..200).filter(asked).count();
    assert!(asked < 100, "{asked} of 200 names asked of the loader");
    assert!(!with("slean_named").is_program());
    assert_eq!(abi::lookup_native("slean_registered") as usize, 0x1234);
    assert!(!abi::lookup_native("cbrt").is_null());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR25: asking a library which names it has leaves it as it was: once its last user lets it go, it is gone, as in
/// stock Lean. (The lookup by which slean tried a library's table out kept it for good.)
#[test]
fn a_library_that_is_asked_and_let_go_is_gone() {
    let dir = scratch("freed");
    let at = dir.join("freed.so");
    library(
        &at,
        "int slean_freed(void) { return 1; }\nint initialize_SleanFreed(void) { return 1; }\n",
        &[],
    );
    let handle = load(&at);
    let is_there = || Object::libraries().into_iter().find(|o| o.is_of(&at));
    let its = is_there().expect("loaded");
    assert!(abi::lookup_native("slean_freed_not").is_null());
    assert!(Object::with("initialize_SleanFreed_Not").is_empty());
    assert!(!its.symbol("slean_freed").is_null() && its.symbol("slean_freed_not").is_null());
    assert!(its.takes().is_some());
    close(handle);
    assert_eq!(is_there(), None);
    assert!(its.symbol("slean_freed").is_null() && its.takes().is_none());
    assert!(abi::lookup_native("slean_freed").is_null());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR25: one whose code was taken stays, whoever lets it go: the address is called later.
#[test]
fn a_library_whose_code_is_taken_stays() {
    let dir = scratch("kept");
    let at = dir.join("kept.so");
    library(&at, "int slean_kept(void) { return 41; }\n", &[]);
    let handle = load(&at);
    let is_there = || Object::libraries().into_iter().find(|o| o.is_of(&at));
    let its = is_there().expect("loaded");
    assert!(its.code("slean_kept_not").is_null());
    let kept = its.code("slean_kept");
    assert_eq!(kept, its.symbol("slean_kept"));
    close(handle);
    assert_eq!(is_there(), Some(its));
    // SAFETY: the function of that name in the library, which is still loaded.
    let kept: extern "C" fn() -> i32 = unsafe { std::mem::transmute(kept) };
    assert_eq!(kept(), 41);
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR25, spec 015 FR65: a library is not taken for the one that was let go before it, whose file had its path, and
/// which lay where it lies now.
#[test]
fn a_library_is_not_the_one_that_was_there_before_it() {
    let dir = scratch("next");
    let at = dir.join("next.so");
    library(&at, "int slean_first(void) { return 1; }\n", &[]);
    let handle = load(&at);
    let first = Object::libraries().into_iter().find(|o| o.is_of(&at));
    assert!(abi::lookup_native("slean_second").is_null());
    assert!(first.unwrap().symbol("slean_second").is_null());
    close(handle);
    std::fs::remove_file(&at).unwrap();
    library(&at, "int slean_second(void) { return 2; }\n", &[]);
    load(&at);
    assert!(with("slean_second").symbol("slean_first").is_null());
    assert!(abi::lookup_native("slean_first").is_null());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 004 FR26: what a tool hides is what slean's own program has under those names: a module of the user's, called as one
/// of the other tools' packages, has its code found. (Its initializers were run a second time, by the interpreter.) And that
/// stays loaded, as what is found in the first place does (spec 003 FR25): slean keeps the address.
#[test]
fn a_users_module_may_be_called_as_a_tools() {
    std::hint::black_box(initialize_SleanHiddenProbe as *const ());
    let init = "initialize_SleanHiddenProbe";
    assert_eq!(
        abi::lookup_symbol(init) as usize,
        initialize_SleanHiddenProbe as *const () as usize
    );
    let (exact, prefixes) = abi::package_symbols("SleanHiddenProbe");
    abi::hide_symbols(exact, prefixes);
    assert!(abi::lookup_symbol(init).is_null() && Object::with(init).is_empty());
    let dir = scratch("hidden");
    let at = dir.join("hidden.so");
    library(
        &at,
        &format!(
            "int {init}(void) {{ return 1; }}\nint l_SleanHiddenProbe_f(void) {{ return 1; }}\n"
        ),
        &[],
    );
    load(&at);
    let its = with("l_SleanHiddenProbe_f");
    assert_eq!(abi::lookup_symbol(init), its.symbol(init));
    assert_eq!(Object::with(init), [its]);

    std::hint::black_box(l_SleanHiddenProbe_kept as *const ());
    let at = dir.join("kept.so");
    library(
        &at,
        "int l_SleanHiddenProbe_kept(void) { return 43; }\n",
        &[],
    );
    let handle = load(&at);
    let kept = abi::lookup_symbol("l_SleanHiddenProbe_kept");
    close(handle);
    let is_there = Object::libraries().iter().any(|o| o.is_of(&at));
    assert!(is_there && !kept.is_null());
    // SAFETY: the function of that name in the library, which is still loaded.
    let kept: extern "C" fn() -> i32 = unsafe { std::mem::transmute(kept) };
    assert_eq!(kept(), 43);
    let _ = std::fs::remove_dir_all(&dir);
}
