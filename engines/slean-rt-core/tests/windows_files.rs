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

/// A program that isn't there is reported with Windows' own number and words, as Lean's `spawn` does.
#[test]
fn a_program_that_is_not_there_is_reported_in_windows_words() {
    let text = |s: &str| Owned::string(s.as_bytes()).into_raw();
    // SAFETY: a `SpawnArgs` of this call's own: the modes of the three streams, the command, no arguments, no directory, no variables,
    // and its two flags; and its answer, an `IO.Error.otherError`: the words, then the number.
    let (words, code) = unsafe {
        let modes = lean_alloc_ctor(0, 0, 3);
        for stream in 0..3 {
            lean_ctor_set_uint8(modes, stream, 2);
        }
        let args = lean_alloc_ctor(0, 5, 2);
        let empty = || lean_alloc_array(0, 0);
        let fields = [
            modes,
            text("nobodys-program"),
            empty(),
            lean_box(0),
            empty(),
        ];
        for (i, field) in (0..).zip(fields) {
            lean_ctor_set(args, i, field);
        }
        lean_ctor_set_uint8(args, 5 * 8, 1);
        lean_ctor_set_uint8(args, 5 * 8 + 1, 0);
        let said = slean_rt_core::process::lean_io_process_spawn(args);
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
    assert!(remove(&file) && !file.exists());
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
