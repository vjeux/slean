//! What Windows says of a file and of a process (spec 035 FR11), in a program of its own: on Windows, or in wine.
#![cfg(all(windows, feature = "abi"))]

use slean_rt_core::frame::Owned;
use slean_rt_core::io::lean_io_metadata;
use slean_rt_core::lean::*;
use slean_rt_core::uv::system::lean_uv_os_getppid;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

/// What this program prints when its test starts it as a child.
const CHILD: &str = "SLEAN_INTERNAL_TEST_ALONE";

/// A file with a second name has two, and a directory that nobody else names one: as libuv's `uv_fs_stat` counts them.
#[test]
fn a_files_names_are_counted() {
    let dir = std::env::temp_dir().join(format!("slean-links-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let (one, other) = (dir.join("é a.txt"), dir.join("b.txt"));
    std::fs::write(&one, "x").unwrap();
    let links = |path: &std::path::Path| {
        let name = Owned::string(path.to_str().unwrap().as_bytes()).into_raw();
        // SAFETY: `name` is this call's own, and so is the `IO` result, whose value is an `IO.FS.Metadata`: two objects, then
        // `byteSize` and `numLinks`.
        unsafe {
            let said = lean_io_metadata(name);
            lean_dec(name);
            assert!(lean_io_result_is_ok(said));
            let links = lean_ctor_get_uint64(lean_io_result_get_value(said), 2 * 8 + 8);
            lean_dec(said);
            links
        }
    };
    assert_eq!(links(&one), 1);
    std::fs::hard_link(&one, &other).unwrap();
    assert_eq!((links(&one), links(&other)), (2, 2));
    assert_eq!(links(&dir), 1);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `NUL` is a device, of which nothing else is told; a file may have a slash behind its name; and a file's names are counted by `symlinkMetadata`, too. All as official
/// Lean 4.36.0 for Windows told them.
#[test]
fn a_device_and_a_files_other_names_are_told_as_lean_tells_them() {
    use slean_rt_core::io::lean_io_symlink_metadata;
    let dir = std::env::temp_dir().join(format!("slean-found-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("one"), "123").unwrap();
    std::fs::hard_link(dir.join("one"), dir.join("two")).unwrap();
    // the seconds of the last reading and writing, the size, the names, and the kind by its place in `IO.FS.FileType`
    let told = |f: unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object,
                name: &str| {
        let name = Owned::string(name.as_bytes()).into_raw();
        // SAFETY: `name` is this call's own, and so is the `IO` result, whose value is an `IO.FS.Metadata`: two times, then the size, the names and the kind.
        unsafe {
            let said = f(name);
            lean_dec(name);
            assert!(lean_io_result_is_ok(said));
            let of = lean_io_result_get_value(said);
            let time = |i| lean_ctor_get(lean_ctor_get(of, i), 0) == lean_box(0);
            let is = (
                [time(0), time(1)],
                lean_ctor_get_uint64(of, 2 * 8),
                lean_ctor_get_uint64(of, 2 * 8 + 8),
                lean_ctor_get_uint8(of, 2 * 8 + 16),
            );
            lean_dec(said);
            is
        }
    };
    let slash = format!("{}/", dir.join("one").to_str().unwrap());
    for f in [lean_io_metadata, lean_io_symlink_metadata] {
        assert_eq!(told(f, "NUL"), ([true, true], 0, 1, 3));
        assert_eq!(told(f, &slash), ([false, false], 3, 2, 1));
    }
    assert!(slean_rt_core::io::path_exists(slash.as_bytes()));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// What `osUname` says is this Windows' version, as `cmd` knows it, in the form that libuv has when MinGW compiles it; `osGetPasswd` names no shell, and no limit to the memory
/// is known.
#[test]
fn windows_says_which_one_it_is() {
    use slean_rt_core::uv::system::*;
    let text = |o: *mut lean_object| {
        // SAFETY: a string that's lent.
        let text = unsafe { std::ffi::CStr::from_ptr(lean_string_cstr(o).cast()) };
        text.to_str().unwrap().to_string()
    };
    let shell = std::process::Command::new("cmd")
        .args(["/c", "ver"])
        .output();
    // "Microsoft Windows [Version 10.0.19045.4291]"
    let shell = String::from_utf8_lossy(&shell.unwrap().stdout).into_owned();
    // SAFETY: `IO` results of this call's own: a structure of four strings, one of five objects, and a number.
    unsafe {
        let said = lean_uv_os_uname();
        assert!(lean_io_result_is_ok(said));
        let [system, release, version, machine] =
            [0, 1, 2, 3].map(|i| text(lean_ctor_get(lean_io_result_get_value(said), i)));
        lean_dec(said);
        assert!(shell.contains(&release), "{release} {shell}");
        let start: Vec<&str> = release.splitn(3, '.').take(2).collect();
        assert_eq!(system, format!("MINGW32_NT-{}", start.join(".")));
        assert!(version.starts_with("Windows"), "{version}");
        assert_eq!(machine, "x86_64");

        let said = lean_uv_os_get_passwd();
        assert!(lean_io_result_is_ok(said));
        assert!(lean_is_scalar(lean_ctor_get(
            lean_io_result_get_value(said),
            3
        )));
        lean_dec(said);

        let said = lean_uv_get_constrained_memory();
        assert_eq!(lean_unbox_uint64(lean_io_result_get_value(said)), 0);
        lean_dec(said);
    }
}

/// A program that this one starts has it as its parent.
#[test]
fn a_childs_parent_is_who_started_it() {
    // SAFETY: an `IO` result of this call's own, whose value is a `UInt64`.
    let parent = unsafe {
        let said = lean_uv_os_getppid();
        assert!(lean_io_result_is_ok(said));
        let parent = lean_unbox_uint64(lean_io_result_get_value(said));
        lean_dec(said);
        parent
    };
    if std::env::var_os(CHILD).is_some() {
        println!("the parent is {parent}.");
        return;
    }
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "a_childs_parent_is_who_started_it",
            "--nocapture",
        ])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&child.stdout).into_owned();
    let own = format!("the parent is {}.", std::process::id());
    assert!(said.contains(&own), "{own} {said}");
}

/// A program with Lean's runtime has Windows' error mode that libuv sets with its first loop, which stock Lean's runtime makes as it begins: no window asks about an error, a crash or a file that isn't there. (It had only what
/// `main` sets before that: no window for a drive that isn't ready.)
#[test]
fn the_error_mode_is_libuvs() {
    use windows_sys::Win32::System::Diagnostics::Debug as debug;
    // (in a process of its own, as a program has it: where another test has begun with the runtime by now, the mode is the one that's set last, here)
    if std::env::var_os(CHILD).is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "the_error_mode_is_libuvs"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stdout).into_owned();
        assert!(
            child.status.success() && said.contains("1 passed"),
            "{said}"
        );
        return;
    }
    slean_rt_core::init::prepare_console();
    // SAFETY: the runtime's initializer, which every test here may call; and a question.
    let mode = unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        debug::GetErrorMode()
    };
    let all = debug::SEM_FAILCRITICALERRORS
        | debug::SEM_NOGPFAULTERRORBOX
        | debug::SEM_NOOPENFILEERRORBOX;
    assert_eq!(mode, all);
}

/// A panic is its message alone, as object.cpp has it where the C library gives no stack.
#[test]
fn a_panic_is_its_message_alone() {
    if std::env::var_os(CHILD).is_some() {
        // SAFETY: a fresh owned message and a boxed default value, as `panic!` passes them.
        unsafe {
            let said = slean_rt_core::string::lean_mk_string(c"boom".as_ptr());
            slean_rt_core::object::lean_panic_fn(lean_box(0), said);
        }
        return;
    }
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "a_panic_is_its_message_alone", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&child.stderr).replace('\r', "");
    assert_eq!(said.trim_end(), "boom");
}

/// `IO.Process.spawn` of `program` with `given`, its three streams nowhere.
fn spawn(program: &str, given: &[&str]) -> *mut lean_object {
    let text = |s: &str| Owned::string(s.as_bytes());
    // SAFETY: a `SpawnArgs` of this call's own: the modes of the three streams, the command, its arguments, no directory, no variables, and its two
    // flags.
    unsafe {
        let modes = lean_alloc_ctor(0, 0, 3);
        for stream in 0..3 {
            lean_ctor_set_uint8(modes, stream, 2);
        }
        let args = lean_alloc_ctor(0, 5, 2);
        let fields = [
            modes,
            text(program).into_raw(),
            Owned::array(given.iter().map(|a| text(a)).collect()).into_raw(),
            lean_box(0),
            lean_alloc_array(0, 0),
        ];
        for (i, field) in (0..).zip(fields) {
            lean_ctor_set(args, i, field);
        }
        lean_ctor_set_uint8(args, 5 * 8, 1);
        lean_ctor_set_uint8(args, 5 * 8 + 1, 0);
        slean_rt_core::process::lean_io_process_spawn(args)
    }
}

/// A program that lies in the current directory is found by its name alone, as `CreateProcess` finds it, which Lean's runtime leaves the search to. (slean said that there's
/// none.)
#[test]
fn a_program_in_the_current_directory_is_found() {
    if std::env::var_os(CHILD).is_some() {
        // SAFETY: `IO` results of this call's own, and the child of the first one, which is lent.
        unsafe {
            let started = spawn("slean-test-tool", &["--list"]);
            assert!(lean_io_result_is_ok(started));
            let child = lean_io_result_get_value(started);
            let said = slean_rt_core::process::lean_io_process_child_wait(lean_box(0), child);
            assert_eq!(lean_unbox_uint32(lean_io_result_get_value(said)), 0);
            lean_dec(said);
            lean_dec(started);
        }
        // (a directory is no program, and neither is a file by its name without `.exe`: "file not found")
        for name in ["slean-test-dir", "slean-test-script"] {
            assert_eq!(failure(spawn(name, &[])).1, 2, "{name}");
        }
        return;
    }
    let dir = std::env::temp_dir().join(format!("slean-here-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("slean-test-dir")).unwrap();
    let own = std::env::current_exe().unwrap();
    std::fs::copy(&own, dir.join("slean-test-tool.exe")).unwrap();
    // (not this program: whoever starts it all the same would start it again there, without an end)
    std::fs::write(dir.join("slean-test-script"), "a script").unwrap();
    let child = std::process::Command::new(own)
        .args(["--exact", "a_program_in_the_current_directory_is_found"])
        .env(CHILD, "1")
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let said = String::from_utf8_lossy(&child.stdout).into_owned();
    assert!(child.status.success(), "{said}");
}

/// A child is asked for its end as often as somebody wants, and by the `Child` that `takeStdin` makes too, as in process.cpp, whose `Child` holds the process's
/// handle: it's another number after the first `wait` that slean gave, and none where nobody waited.
#[test]
fn a_child_is_asked_for_its_end_again() {
    use slean_rt_core::process::*;
    // SAFETY: `IO` results of this call's own, and the child of the first one, which is lent.
    unsafe {
        let started = spawn("cmd", &["/c", "exit 7"]);
        assert!(lean_io_result_is_ok(started));
        let child = lean_io_result_get_value(started);
        let waited = || {
            let said = lean_io_process_child_wait(lean_box(0), child);
            assert!(lean_io_result_is_ok(said));
            let code = lean_unbox_uint32(lean_io_result_get_value(said));
            lean_dec(said);
            code
        };
        let pid = lean_io_process_child_pid(lean_box(0), child);
        assert_eq!((waited(), waited()), (7, 7));
        lean_inc(child);
        let taken = lean_io_process_child_take_stdin(lean_box(0), child);
        assert!(lean_io_result_is_ok(taken));
        let other = lean_ctor_get(lean_io_result_get_value(taken), 1);
        let ended = lean_io_process_child_try_wait(lean_box(0), other);
        assert!(lean_io_result_is_ok(ended));
        let code = lean_ctor_get(lean_io_result_get_value(ended), 0);
        assert_eq!(lean_unbox_uint32(code), 7);
        assert_eq!(lean_io_process_child_pid(lean_box(0), other), pid);
        for result in [ended, taken, started] {
            lean_dec(result);
        }
    }
}

/// An `IO.Error`: its constructor, by its place among them, its number (0 for a user error, which has none) and its words.
fn told(error: *mut lean_object) -> (u32, u32, String) {
    // SAFETY: an `IO.Error` that's lent: a constructor whose last field is a string, with its number behind the fields.
    unsafe {
        let (constructor, fields) = (lean_ptr_tag(error) as u32, lean_ctor_num_objs(error));
        let words = lean_string_cstr(lean_ctor_get(error, fields as u32 - 1));
        let words = std::ffi::CStr::from_ptr(words.cast()).to_str().unwrap();
        let number = match constructor {
            USER_ERROR => 0,
            _ => lean_ctor_get_uint32(error, 8 * fields as u32),
        };
        (constructor, number, words.to_string())
    }
}

/// `IO.Error.userError`'s place.
const USER_ERROR: u32 = 18;

/// What the error tells that an `IO` function gave, whose result is the caller's own.
fn failure(result: *mut lean_object) -> (u32, u32, String) {
    // SAFETY: the caller's result, released.
    unsafe {
        assert!(!lean_io_result_is_ok(result));
        let error = told(lean_io_result_get_error(result));
        lean_dec(result);
        error
    }
}

/// Each number that the C library or libuv gives is told as official Lean 4.36.0 for Windows tells it, which was asked for all of them
/// (tests/windows_errors.tsv): by the same constructor, with the same number and the same words.
#[test]
fn each_error_is_told_as_lean_tells_it() {
    use slean_rt_core::io::{lean_decode_io_error, lean_decode_uv_error};
    let said = include_str!("windows_errors.tsv");
    for (of, most) in [("errno", 200), ("libuv", 4200)] {
        let lines = said.lines().filter_map(|l| {
            let mut parts = l.strip_prefix(of)?.strip_prefix('\t')?.splitn(3, '\t');
            let [n, constructor, words] = std::array::from_fn(|_| parts.next().unwrap());
            Some((n.parse().unwrap(), (constructor.parse().unwrap(), words)))
        });
        let theirs: std::collections::HashMap<u32, (u32, &str)> = lines.collect();
        assert!(theirs.len() > 70);
        for n in 1..=most {
            let unknown = format!("Unknown system error -{n}");
            let (constructor, words) = theirs.get(&n).copied().unwrap_or((1, &unknown));
            // SAFETY: a number and no file's name; the error is this call's own.
            let is = unsafe {
                let error = match of {
                    "errno" => lean_decode_io_error(n as i32, std::ptr::null_mut()),
                    _ => lean_decode_uv_error(-(n as i32), std::ptr::null_mut()),
                };
                let is = told(error);
                lean_dec(error);
                is
            };
            assert_eq!(is, (constructor, n, words.to_string()), "{of} {n}");
        }
    }
}

/// A failure is told by whom Lean's runtime asks: with the C library's `errno`, with libuv's own number, or with Windows' number alone, in a user error. All as
/// official Lean 4.36.0 for Windows told them.
#[test]
fn a_failure_is_told_by_whom_it_was_asked_of() {
    use slean_rt_core::io::*;
    let dir = std::env::temp_dir().join(format!("slean-errors-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("full/of")).unwrap();
    std::fs::write(dir.join("file"), "x").unwrap();
    std::fs::write(dir.join("other"), "y").unwrap();
    let at = |name: &str| dir.join(name).to_str().unwrap().to_string();
    let lent = |s: &str| Owned::string(s.as_bytes()).into_raw();
    // what the `IO` result of `f` on the file `name` tells
    let of = |f: &dyn Fn(*mut lean_object) -> *mut lean_object, name: &str| {
        let name = lent(&at(name));
        let error = failure(f(name));
        // SAFETY: the name is this call's own.
        unsafe { lean_dec(name) };
        error
    };
    // SAFETY: once, before the first handle; each function borrows the name that it's given, or takes it.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        let open = |name| lean_io_prim_handle_mk(name, 0);
        let set_dir = |name| lean_io_process_set_current_dir(name);
        let numbered = [
            (of(&open, "none"), 11, 2),
            (of(&open, "full"), 13, 13),
            (of(&|name| lean_io_metadata(name), "none"), 11, 4058),
            (of(&|name| lean_io_remove_file(name), "none"), 11, 4058),
            (of(&|name| lean_io_remove_file(name), "full"), 13, 4048),
            (of(&|name| lean_io_remove_dir(name), "full"), 6, 41),
            (of(&|name| lean_io_remove_dir(name), "file"), 12, 22),
            (of(&|name| lean_io_create_dir(name), "none/of"), 11, 2),
            (of(&|name| lean_io_create_dir(name), "a?b"), 12, 22),
            (of(&|name| lean_io_read_dir(name), "none"), 11, 2),
            (of(&|name| lean_io_read_dir(name), "file"), 15, 20),
        ];
        for ((constructor, number, words), is, with) in numbered {
            assert_eq!((constructor, number), (is, with), "{words}");
        }
        assert_eq!(of(&set_dir, "none"), (USER_ERROR, 0, "2".into()));
        assert_eq!(of(&set_dir, "file"), (USER_ERROR, 0, "267".into()));

        // a file that's open, which nobody may remove or rename meanwhile, nor put another in its place
        let name = lent(&at("file"));
        let opened = lean_io_prim_handle_mk(name, 0);
        lean_dec(name);
        assert!(lean_io_result_is_ok(opened));
        let (constructor, number, _) = of(&|name| lean_io_remove_file(name), "file");
        assert_eq!((constructor, number), (2, 4082));
        for (from, to, number) in [
            ("none", "file", 2),
            ("file", "new", 32),
            ("other", "file", 5),
        ] {
            let to = at(to);
            let place = lent(&to);
            let said = of(&|name| lean_io_rename(name, place), from);
            lean_dec(place);
            let words = format!("failed to rename '{}' to '{to}': {number}", at(from));
            assert_eq!(said, (USER_ERROR, 0, words));
        }
        lean_dec(opened);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A program that isn't there is reported with Windows' own number and words, as Lean's `spawn` does.
#[test]
fn a_program_that_is_not_there_is_reported_in_windows_words() {
    // SAFETY: an `IO` result of this call's own, whose error is an `IO.Error.otherError`: the words, then the number.
    let (words, code) = unsafe {
        let said = spawn("nobodys-program", &[]);
        assert!(!lean_io_result_is_ok(said));
        let error = lean_io_result_get_error(said);
        let words = std::ffi::CStr::from_ptr(lean_string_cstr(lean_ctor_get(error, 0)).cast());
        let is = (
            words.to_str().unwrap().to_string(),
            lean_ctor_get_uint32(error, 8),
        );
        lean_dec(said);
        is
    };
    assert_eq!(code, 2);
    let said = std::io::Error::from_raw_os_error(2).to_string();
    assert_eq!(format!("{words} (os error 2)"), said);
}

/// The program's own path and a file's real one name the drive by its small letter, and a directory by another name is the same one.
#[test]
fn paths_have_a_small_drive_letter() {
    let said = |r: *mut lean_object| {
        // SAFETY: an `IO` result of its caller's own, whose value is a `String`.
        unsafe {
            assert!(lean_io_result_is_ok(r));
            let text = lean_string_cstr(lean_io_result_get_value(r));
            let text = std::ffi::CStr::from_ptr(text.cast())
                .to_str()
                .unwrap()
                .to_string();
            lean_dec(r);
            text
        }
    };
    let exe = std::env::current_exe().unwrap();
    let exe = exe.to_str().unwrap();
    // SAFETY: the function takes nothing.
    let own = said(unsafe { slean_rt_core::io::lean_io_app_path() });
    assert_eq!(own[..1], exe[..1].to_ascii_lowercase());
    assert_eq!(own[1..], exe[1..]);
    let named = Owned::string(exe.as_bytes()).into_raw();
    // SAFETY: the function takes the string, this call's own.
    let real = said(unsafe { slean_rt_core::io::lean_io_realpath(named) });
    assert_eq!(real[..1], exe[..1].to_ascii_lowercase());
    assert!(std::path::Path::new(&real).is_file());
}

/// A file that's read-only is removed, and a link to a directory too, but not what it leads to, and no directory: as libuv's `uv_fs_unlink`
/// does, so that `IO.FS.removeDirAll` removes a link and doesn't follow it.
#[test]
fn a_link_and_a_read_only_file_are_removed() {
    let dir = std::env::temp_dir().join(format!("slean-remove-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("kept")).unwrap();
    let kept = dir.join("kept\\precious.txt");
    std::fs::write(&kept, "x").unwrap();
    let remove = |path: &std::path::Path| {
        let name = Owned::string(path.to_str().unwrap().as_bytes()).into_raw();
        // SAFETY: `name` is this call's own, and so is the `IO` result.
        unsafe {
            let said = slean_rt_core::io::lean_io_remove_file(name);
            lean_dec(name);
            let ok = lean_io_result_is_ok(said);
            lean_dec(said);
            ok
        }
    };
    let file = dir.join("read-only.txt");
    std::fs::write(&file, "x").unwrap();
    let mut may = std::fs::metadata(&file).unwrap().permissions();
    may.set_readonly(true);
    std::fs::set_permissions(&file, may).unwrap();
    // (spec 035 FR24: another name of it is read-only as before, and what it says is there)
    let other = dir.join("other-name.txt");
    std::fs::hard_link(&file, &other).unwrap();
    assert!(remove(&file) && !file.exists());
    let still = std::fs::metadata(&other).unwrap().permissions().readonly();
    assert!(
        still,
        "the other name of a file that was removed is writable now"
    );
    assert_eq!(std::fs::read_to_string(&other).unwrap(), "x");
    assert!(remove(&other) && !other.exists());
    // (a junction, which every user may make)
    let link = dir.join("link");
    let made = std::process::Command::new("cmd")
        .args(["/c", "mklink", "/j", "link", "kept"])
        .current_dir(&dir)
        .output();
    assert!(made.unwrap().status.success());
    assert!(link.join("precious.txt").exists());
    assert!(remove(&link) && !link.exists() && kept.exists());
    assert!(!remove(&dir.join("kept")) && kept.exists());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 035 FR24: `IO.FS.rename` leaves a read-only file where it is, as Lean's does, by a short path and by one that's longer than what Windows' own functions take. (It's slean's own files
/// that are replaced by [`slean_base::replace::place`].)
#[test]
fn a_rename_leaves_a_read_only_file() {
    use slean_rt_core::io::lean_io_rename;
    let dir = std::env::temp_dir().join(format!("slean-stays-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for within in [
        dir.join("short"),
        dir.join("d".repeat(120)).join("d".repeat(120)),
    ] {
        std::fs::create_dir_all(&within).unwrap();
        let at = |name: &str| within.join(name);
        let rename = |from: &str, to: &str| {
            let name = |of| Owned::string(at(of).to_str().unwrap().as_bytes()).into_raw();
            let (from, to) = (name(from), name(to));
            // SAFETY: both names are this call's own, and so is the `IO` result.
            unsafe {
                let said = lean_io_rename(from, to);
                [from, to].map(|name| lean_dec(name));
                let ok = lean_io_result_is_ok(said);
                lean_dec(said);
                ok
            }
        };
        let holds = |name: &str| std::fs::read_to_string(at(name)).unwrap();
        std::fs::write(at("new"), "new").unwrap();
        std::fs::write(at("old"), "old").unwrap();
        slean_base::replace::is_not_written_any_more(&at("old")).unwrap();
        assert!(!rename("new", "old"), "{}", within.display());
        assert_eq!((holds("new"), holds("old")), ("new".into(), "old".into()));
        // (and any other is replaced)
        std::fs::write(at("other"), "other").unwrap();
        assert!(rename("new", "other"), "{}", within.display());
        assert_eq!(holds("other"), "new");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// `NUL` is a device and no terminal; and a file that isn't locked may be unlocked, as elsewhere.
#[test]
fn nul_is_no_terminal_and_a_free_file_is_unlocked() {
    let file = std::env::temp_dir().join(format!("slean-free-{}", std::process::id()));
    std::fs::write(&file, "x").unwrap();
    let name = Owned::string(b"NUL").into_raw();
    // SAFETY: once, before the first handle; `name` is this call's own, and so is the `IO` result, whose value is a handle.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        let said = slean_rt_core::io::lean_io_prim_handle_mk(name, 0);
        lean_dec(name);
        assert!(lean_io_result_is_ok(said));
        let handle = lean_io_result_get_value(said);
        assert_eq!(slean_rt_core::io::lean_io_prim_handle_is_tty(handle), 0);
        lean_dec(said);
        let name = Owned::string(file.to_str().unwrap().as_bytes()).into_raw();
        let said = slean_rt_core::io::lean_io_prim_handle_mk(name, 0);
        lean_dec(name);
        let unlocked =
            slean_rt_core::io::lean_io_prim_handle_unlock(lean_io_result_get_value(said));
        assert!(lean_io_result_is_ok(unlocked));
        lean_dec(unlocked);
        lean_dec(said);
    }
    std::fs::remove_file(&file).unwrap();
}
