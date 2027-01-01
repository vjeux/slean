//! spec 003 FR14, FR25, spec 015 FR34, FR65: the libraries that a process has, as the loader has them: whose functions may be
//! a declaration's native code, whatever became of their files, and which names nobody has. (With whole programs, beside
//! stock Lean: `cargo xtask lake-precompile-check`, "libraries".)
#![cfg(unix)]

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
#[cfg(target_os = "linux")]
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
        let gets = known.gets(|_| true).expect("what it calls");
        let get = |c: &str| gets.iter().find(|(name, _)| name == c)?.1;
        assert_eq!(get("puts"), Some(abi::lookup_symbol("puts")), "{gets:?}");
        assert_eq!(get(&function), Some(known.symbol(&function)), "{gets:?}");
        assert!(gets.is_sorted() && get("slean_file").is_none(), "{gets:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 003 FR25: so are those of a library that the loaded one needs, and its modules' initializers; what this program is
/// linked with came with it, and is none.
#[cfg(target_os = "linux")]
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
#[cfg(target_os = "linux")]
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
    assert!(its.gets(|_| true).is_some());
    close(handle);
    assert_eq!(is_there(), None);
    assert!(its.symbol("slean_freed").is_null() && its.gets(|_| true).is_none());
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
/// of the other tools' packages, has its code found. (Its initializers were run a second time, by the interpreter; on macOS until Jan 1, 2027.) And that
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

/// spec 003 FR25: what a library's code gets by a name is said to be what it calls and reads: the first one that the process has,
/// or its own, where its linker has bound that (`-Bsymbolic`), and what a place in its data has besides. What it hasn't called yet is
/// said to be what the process has where slean has opened the library, and where C code has, to be unknown until it's called.
#[cfg(target_os = "linux")]
#[test]
fn what_a_library_gets_by_a_name_is_what_it_calls() {
    let dir = scratch("gets");
    // (each function looked up when it's called first, as Lean loads a library)
    let load = |file: &str, c: &str, more: &[&OsStr]| {
        let at = dir.join(file);
        library(&at, c, more);
        let path = CString::new(at.as_os_str().as_bytes()).unwrap();
        let before = Object::libraries();
        objects::load(&path, false).unwrap();
        let mut now = Object::libraries();
        now.retain(|o| !before.contains(o));
        let its = now.iter().find(|o| o.is_of(&at)).cloned();
        (its.expect("loaded"), at, now)
    };
    let (first, ..) = load(
        "first.so",
        "int slean_two(void) { return 1; }\nint slean_word = 1;\n",
        &[],
    );
    let calls = |tag: &str| {
        "int slean_two(void) { return 2; }
int slean_word = 2;
int __attribute__((weak)) slean_weak_TAG(void) { return 2; }
static int slean_own_TAG(void) { return 2; }
extern int slean_later(void);
int (*slean_held_TAG)(void) = slean_two;
void *slean_two_of_TAG(void) { return slean_two; }
void *slean_word_of_TAG(void) { return &slean_word; }
void *slean_own_of_TAG(void) { return slean_own_TAG; }
int slean_calls_TAG(void) { slean_held_TAG = slean_own_TAG; return slean_two() + 10 * slean_later(); }
"
        .replace("TAG", tag)
    };
    let (open, at, new) = load("open.so", &calls("open"), &[]);
    let bind = [OsStr::new("-Wl,-Bsymbolic")];
    let (bound, bound_at, bound_new) = load("bound.so", &calls("bound"), &bind);
    let get = |of: &Object, name: &str| -> Vec<_> {
        let gets = of.gets(|c| c == name).expect("what it calls");
        gets.into_iter().map(|(_, got)| got).collect()
    };
    let run = |of: &Object, name: &str| {
        // SAFETY: a function of the library's that takes nothing and gives an address or a number.
        let f: extern "C" fn() -> *mut c_void = unsafe { std::mem::transmute(of.symbol(name)) };
        f()
    };
    let check = |later: slean_ir::abi::Got| {
        for (of, tag, whose) in [(&open, "open", &first), (&bound, "bound", &bound)] {
            for name in ["slean_two", "slean_word"] {
                let its = whose.symbol(name);
                // (the call of the function hasn't been looked up, its address has)
                let waits = tag == "open" && name == "slean_two" && later.is_none();
                let its_too: &[_] = if waits {
                    &[None, Some(its)]
                } else {
                    &[Some(its)]
                };
                assert_eq!(get(of, name), its_too, "{tag}: {name}");
                assert_eq!(run(of, &format!("{name}_of_{tag}")), its, "{tag}: {name}");
            }
            assert_eq!(get(of, "slean_later"), [later], "{tag}");
            let weak = format!("slean_weak_{tag}");
            assert_eq!(get(of, &weak), [Some(of.symbol(&weak))], "{tag}");
            assert_eq!(get(of, &format!("slean_own_{tag}")), [], "{tag}");
        }
    };
    check(None);
    Object::opened(&at, &new);
    Object::opened(&bound_at, &bound_new);
    check(Some(std::ptr::null_mut()));
    let (later, ..) = load("later.so", "int slean_later(void) { return 3; }\n", &[]);
    check(Some(later.symbol("slean_later")));
    assert_eq!(run(&open, "slean_calls_open") as usize as u32, 31);
    assert_eq!(run(&bound, "slean_calls_bound") as usize as u32, 32);
    // (the place in the first one's data has another function now)
    let mut two = [first.symbol("slean_two"), run(&open, "slean_own_of_open")].map(Some);
    two.sort_unstable();
    assert_eq!(get(&open, "slean_two"), two);
    assert_eq!(get(&bound, "slean_two"), [Some(bound.symbol("slean_two"))]);
    for of in [&open, &bound] {
        assert_eq!(get(of, "slean_later"), [Some(later.symbol("slean_later"))]);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 002 FR36: a name of a library's can be made to lead elsewhere from every place where the loader wrote what it leads to: from a
/// call, also one that has not been made yet, from an address that the code takes and one that its data holds, and for a variable.
/// Other names stay, and so does what the loader made read-only.
#[cfg(target_os = "linux")]
#[test]
fn a_library_s_names_can_be_led_elsewhere() {
    const TEXT: &str = "int slean_led(void) { return 1; }\nint slean_stays(void) { return 2; }\nint slean_led_word = 3;\n";
    const CALLS: &str = "extern int slean_led(void), slean_stays(void), slean_led_word;
int (*const slean_held_TAG[])(void) = {slean_led, slean_stays};
int slean_sum_TAG(void) {
    int (*volatile taken)(void) = slean_led;
    return slean_led() + 10 * taken() + 100 * slean_held_TAG[0]() + 1000 * slean_led_word + 10000 * (slean_stays() + slean_held_TAG[1]());
}
";
    extern "C" fn elsewhere() -> i32 {
        7
    }
    static WORD: i32 = 8;
    let dir = scratch("led");
    library(&dir.join("first.so"), TEXT, &[]);
    load(&dir.join("first.so"));
    // (looked up as the library is loaded, whose table of addresses is read-only then; and at the first call)
    for (tag, how) in [
        ("now", "-Wl,-z,relro,-z,now"),
        ("later", "-Wl,-z,relro,-z,lazy"),
    ] {
        let at = dir.join(format!("{tag}.so"));
        library(&at, &CALLS.replace("TAG", tag), &[OsStr::new(how)]);
        let path = CString::new(at.as_os_str().as_bytes()).unwrap();
        objects::load(&path, false).unwrap();
        let sum = format!("slean_sum_{tag}");
        let its = with(&sum);
        // SAFETY: the function of the library's, which takes nothing and gives a number.
        let sum: extern "C" fn() -> i32 = unsafe { std::mem::transmute(its.symbol(&sum)) };
        let read_only = || {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let is_its = |l: &&str| l.ends_with(&*at.to_string_lossy()) && l.contains(" r--p ");
            maps.lines().filter(is_its).count()
        };
        let was = read_only();
        let to = |name: &std::ffi::CStr| match name.to_bytes() {
            b"slean_led" => Some(elsewhere as *const () as usize),
            b"slean_led_word" => Some(&raw const WORD as usize),
            _ => None,
        };
        // SAFETY: a function and a number of the types that the library's code takes the names for, which nothing runs meanwhile.
        assert!(unsafe { its.lead(&to) }, "{tag}");
        assert_eq!(sum(), 7 + 70 + 700 + 8000 + 10000 * 4, "{tag}");
        assert_eq!(read_only(), was, "{tag}");
        let got = its.gets(|c| c == "slean_led").expect("what it calls");
        let there = Some(elsewhere as *const () as *mut c_void);
        assert!(got.iter().all(|(_, got)| *got == there), "{tag}: {got:?}");
    }
    // A place in a part that nobody may write into: none is changed. (The loader has opened that part for a while.)
    const FIXED: &str = "extern int slean_led(void);
__asm__(\".section .rodata\\n.p2align 3\\nslean_fixed: .quad slean_led\\n.text\\n\");
int slean_calls_fixed(void) { return slean_led(); }
";
    let at = dir.join("fixed.so");
    library(&at, FIXED, &[OsStr::new("-Wl,-z,notext")]);
    load(&at);
    let its = with("slean_calls_fixed");
    let to =
        |name: &std::ffi::CStr| (name == c"slean_led").then_some(elsewhere as *const () as usize);
    // SAFETY: as above.
    assert!(!unsafe { its.lead(&to) });
    // SAFETY: the function of the library's, which takes nothing and gives a number.
    let calls: extern "C" fn() -> i32 =
        unsafe { std::mem::transmute(its.symbol("slean_calls_fixed")) };
    assert_eq!(calls(), 1);
    let _ = std::fs::remove_dir_all(&dir);
}
