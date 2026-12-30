//! spec 017 FR45: a file slean serves that the file system lacks (a store-only release's Lean core:
//! the module part files `findOLean` names) has a real path and metadata, through the hook
//! slean-env sets: this binary links slean-rt-core alone, with a hook serving one fake path.
#![cfg(feature = "abi")]

use slean_rt_core::io::{
    VirtualFile, lean_io_metadata, lean_io_prim_handle_mk, lean_io_prim_handle_read,
    lean_io_read_dir, lean_io_realpath, set_virtual_bytes_hook, set_virtual_file_hook,
    set_virtual_names_hook,
};
use slean_rt_core::lean::*;
// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call (big-number arithmetic, float printing)
use slean_rt as _;

const SIZE: u64 = 1234;
const MTIME: (i64, u32) = (1_700_000_000, 5);

/// The paths the hook was asked a size of (a served part's size decodes the module holding it).
static SIZED: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

/// `path` as Unix writes it.
fn with_slashes(path: &[u8]) -> String {
    let path = std::str::from_utf8(path).unwrap();
    match cfg!(windows) {
        true => path.replace('\\', "/"),
        false => path.to_owned(),
    }
}

/// Serves `<anything>/Fake/Module.olean`, a directory and file that do not exist, and the directory `<anything>/Listed`.
fn hook(path: &[u8], need_size: bool) -> Option<VirtualFile> {
    let p = &with_slashes(path);
    if need_size {
        SIZED.lock().unwrap().push(p.to_string());
    }
    let is_dir = p.ends_with("/Listed");
    (is_dir || p.ends_with("/Fake/Module.olean")).then_some(VirtualFile {
        size: if need_size { SIZE } else { 0 },
        mtime_sec: MTIME.0,
        mtime_nsec: MTIME.1,
        is_dir,
    })
}

/// A Lean string of `s` (owned).
fn mk(s: &str) -> lean_obj_res {
    let c = std::ffi::CString::new(s).unwrap();
    // SAFETY: a NUL-terminated UTF-8 string; the result is a fresh owned string.
    unsafe { slean_rt_core::string::lean_mk_string(c.as_ptr()) }
}

/// spec 017 FR45: `IO.FS.realPath` of a served path is its nearest existing ancestor's real path
/// followed by the rest, and `IO.FS.metadata` a regular file of the served size and time; a path
/// the hook does not serve stays missing.
#[test]
fn a_served_path_has_a_real_path_and_metadata() {
    set_virtual_file_hook(hook);
    let dir = std::env::temp_dir().join(format!("slean-virtual-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let real_dir = std::fs::canonicalize(&dir).unwrap();
    let fake = dir.join("Fake").join("Module.olean");
    let other = dir.join("Fake").join("Other.olean");
    // SAFETY: each string is owned and passed as each runtime function takes it (`realPath`
    // consumes its argument, `metadata` borrows it, released here); each IO result is owned,
    // inspected while alive, and released.
    unsafe {
        let r = lean_io_realpath(mk(fake.to_str().unwrap()));
        assert!(lean_io_result_is_ok(r), "a served path has a real path");
        let s = lean_io_result_get_value(r);
        let got = std::ffi::CStr::from_ptr(lean_string_cstr(s).cast())
            .to_str()
            .unwrap();
        // (Lean's are without what std puts before them on Windows, and there a drive's letter is one, large or small)
        let real = real_dir.join("Fake").join("Module.olean");
        let real = real.to_str().unwrap();
        let real = real.strip_prefix(r"\\?\").unwrap_or(real);
        assert!(got.eq_ignore_ascii_case(real), "{got}, {real}");
        assert!(got.ends_with("Module.olean"));
        lean_dec(r);

        let p = mk(fake.to_str().unwrap());
        let m = lean_io_metadata(p);
        assert!(lean_io_result_is_ok(m), "a served path has metadata");
        let md = lean_io_result_get_value(m);
        assert_eq!(lean_ctor_get_uint64(md, 16), SIZE, "byteSize");
        assert_eq!(lean_ctor_get_uint8(md, 32), 1, "a regular file");
        lean_dec(m);
        lean_dec(p);

        let r = lean_io_realpath(mk(other.to_str().unwrap()));
        assert!(!lean_io_result_is_ok(r), "a path not served stays missing");
        lean_dec(r);
        let p = mk(other.to_str().unwrap());
        let m = lean_io_metadata(p);
        assert!(!lean_io_result_is_ok(m));
        lean_dec(m);
        lean_dec(p);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR45: a served path whose bytes are kept opens for reading, at its start and as often as
/// asked, and no file is left; one whose bytes are not, and any open for writing, fail as before.
#[test]
fn a_served_path_with_bytes_is_read() {
    // SAFETY: once, before any handle (this test alone opens one).
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    set_virtual_bytes_hook(|p| {
        with_slashes(p)
            .ends_with("/Fake/Module.olean.hash")
            .then(|| BYTES.to_vec())
    });
    const BYTES: &[u8] = b"8584b23504efce36";
    let dir = std::env::temp_dir().join(format!("slean-bytes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = |name: &str| dir.join("Fake").join(name);
    let open = |name: &str, mode: u8| {
        let p = path(name);
        // SAFETY: the name is owned here and borrowed by `Handle.mk`; the IO result is owned.
        unsafe {
            let p = mk(p.to_str().unwrap());
            let r = lean_io_prim_handle_mk(p, mode);
            lean_dec(p);
            r
        }
    };
    for _ in 0..2 {
        // SAFETY: each result is owned, inspected while alive, and released.
        unsafe {
            let r = open("Module.olean.hash", 0);
            assert!(lean_io_result_is_ok(r), "a served file opens");
            let h = lean_io_result_get_value(r);
            let read = lean_io_prim_handle_read(h, 64);
            assert!(lean_io_result_is_ok(read));
            let bytes = lean_io_result_get_value(read);
            let n = lean_sarray_size(bytes);
            assert_eq!(
                std::slice::from_raw_parts(lean_sarray_cptr(bytes), n),
                BYTES
            );
            lean_dec(read);
            lean_dec(r);
        }
    }
    for (name, mode) in [("Module.olean", 0), ("Module.olean.hash", 3)] {
        let r = open(name, mode);
        // SAFETY: an owned IO result.
        unsafe {
            assert!(!lean_io_result_is_ok(r), "{name}, mode {mode}");
            lean_dec(r);
        }
    }
    assert!(!path("Module.olean.hash").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR45: `readDir` finds what slean serves in a directory after what's there, each name once, and in one that
/// only slean has what it serves alone; that one is a directory by its metadata. A served file is none, and where nothing
/// is served all is as the file system has it.
#[test]
fn a_served_directory_is_listed() {
    set_virtual_file_hook(hook);
    set_virtual_names_hook(|path| {
        let names = [
            ("Below", true),
            ("both.olean", false),
            ("Module.olean", false),
        ];
        with_slashes(path)
            .ends_with("/Listed")
            .then(|| names.map(|(name, is)| (name.to_owned(), is)).to_vec())
    });
    let dir = std::env::temp_dir().join(format!("slean-listed-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for there in ["here/Listed", "plain"] {
        std::fs::create_dir_all(dir.join(there)).unwrap();
        std::fs::write(dir.join(there).join("both.olean"), "").unwrap();
    }
    // the names of `readDir`, or the number of its error
    let list = |path: &str| {
        let path = dir.join(path);
        // SAFETY: the name is owned here and borrowed by the call; the result is owned, its array and entries read while it
        // lives.
        unsafe {
            let p = mk(path.to_str().unwrap());
            let r = lean_io_read_dir(p);
            lean_dec(p);
            let value = match lean_io_result_is_ok(r) {
                true => {
                    let all = lean_io_result_get_value(r);
                    let name = |i| {
                        let name = lean_ctor_get(lean_array_get_core(all, i), 1);
                        std::ffi::CStr::from_ptr(lean_string_cstr(name).cast())
                            .to_str()
                            .unwrap()
                            .to_owned()
                    };
                    Ok((0..lean_array_size(all)).map(name).collect::<Vec<_>>())
                }
                false => Err(lean_ctor_get_uint32(
                    lean_io_result_get_error(r),
                    8 * lean_ctor_num_objs(lean_io_result_get_error(r)),
                )),
            };
            lean_dec(r);
            value
        }
    };
    assert_eq!(
        list("here/Listed").unwrap(),
        ["both.olean", "Below", "Module.olean"]
    );
    assert_eq!(
        list("no/Listed").unwrap(),
        ["Below", "both.olean", "Module.olean"]
    );
    assert_eq!(list("plain").unwrap(), ["both.olean"]);
    assert_eq!(list("no/Fake/Module.olean"), Err(libc::ENOTDIR as u32));
    assert_eq!(list("plain/both.olean"), Err(libc::ENOTDIR as u32));
    assert_eq!(list("no/Fake"), Err(libc::ENOENT as u32));
    // SAFETY: as above.
    unsafe {
        let p = mk(dir.join("no/Listed").to_str().unwrap());
        let m = lean_io_metadata(p);
        assert!(lean_io_result_is_ok(m), "a served directory has metadata");
        assert_eq!(
            lean_ctor_get_uint8(lean_io_result_get_value(m), 32),
            0,
            "a directory"
        );
        lean_dec(m);
        lean_dec(p);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR45: `System.FilePath.pathExists` (slean-rt's `path_exists`) of a served path is
/// true without its size being asked (it decodes the module holding the part, in every process),
/// the file system's answer for a real path, false for a path neither has or one holding a NUL
/// byte.
#[test]
fn a_served_path_exists_without_its_size() {
    set_virtual_file_hook(hook);
    let dir = std::env::temp_dir().join(format!("slean-exists-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let fake = dir.join("Fake").join("Module.olean");
    let fake = fake.to_str().unwrap();
    assert!(slean_rt_core::io::path_exists(fake.as_bytes()));
    // (what Lake asks of the files its builds write: the file system alone)
    assert!(!slean_rt_core::io::path_exists_on_disk(fake.as_bytes()));
    assert!(slean_rt_core::io::path_exists_on_disk(
        dir.to_str().unwrap().as_bytes()
    ));
    assert!(!slean_rt_core::io::path_exists_on_disk(b"a\0b"));
    assert!(
        !SIZED
            .lock()
            .unwrap()
            .contains(&with_slashes(fake.as_bytes())),
        "pathExists asked a size"
    );
    let other = dir.join("Fake").join("Other.olean");
    assert!(!slean_rt_core::io::path_exists(
        other.to_str().unwrap().as_bytes()
    ));
    assert!(slean_rt_core::io::path_exists(
        dir.to_str().unwrap().as_bytes()
    ));
    assert!(!slean_rt_core::io::path_exists(b"a\0b"));
    let _ = std::fs::remove_dir_all(&dir);
}
