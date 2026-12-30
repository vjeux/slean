//! spec 017 FR77: what slean's Lake writes into its cache, and restores from it, is there whole or not at all. On slean-rt
//! alone.

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical, and those of slean-lean's functions.
use slean_cadical as _;
use slean_lean_capi as _;

use lean_obj::{LArray, LByteArray, LString, Obj, Value as _};
use lean_types::containers::OptionApi as _;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::{Error, ErrorApi as _};
use lean_types::{ByteArray, Option as LOption};
use slean_lake::build::actions::{compile_exe, compile_o, compile_shared_lib, compile_static_lib};
use slean_lake::util::io::{copy_whole, write_bin_file_if_new, write_file_if_new, write_whole};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};

/// The tests that write files of some megabytes, and the one that lets none be that long.
static ALONE: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The runtime initialized once: its files are objects of a class of its own.
fn init() {
    static INIT: std::sync::Once = std::sync::Once::new();
    // SAFETY: initializes slean-rt once for the test process, before any test uses it.
    INIT.call_once(|| unsafe { slean_rt::lean::lean_initialize_runtime_module() });
}

fn path(p: &Path) -> FilePath {
    FilePath::mk(LString::new(p.to_str().expect("a UTF-8 path")))
}

fn bytes(b: &[u8]) -> ByteArray {
    ByteArray::from_obj(LByteArray::from_slice(b).into_obj())
}

/// What an error says, by Lean's words, `d` left out of it.
fn said(r: Result<(), Error>, d: &Path) -> String {
    let e = r.err().expect("an error");
    let said = slean_init::system::init::system::io_error::to_string(e);
    said.as_str().replace(d.to_str().unwrap(), "D")
}

/// spec 017 FR77: a file of Lake's cache has all its bytes from its first moment, for whoever looks while several write it.
/// Red first: a reader found parts of it.
#[test]
fn a_file_of_the_cache_is_never_there_in_part() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    init();
    const SIZE: usize = 8 << 20;
    let d = std::env::temp_dir().join(format!("slean-lake-whole-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    for n in 0..8 {
        let (file, going_on) = (d.join(format!("a{n}")), AtomicBool::new(true));
        std::thread::scope(|s| {
            let reader = s.spawn(|| {
                while going_on.load(Ordering::Relaxed) {
                    if let Ok(b) = std::fs::read(&file) {
                        assert_eq!(b.len(), SIZE, "a part of it");
                    }
                }
            });
            let writers = [1u8, 2, 3].map(|n| {
                let file = &file;
                s.spawn(move || write_bin_file_if_new(&path(file), &bytes(&vec![n; SIZE])).is_ok())
            });
            assert!(writers.map(|w| w.join().unwrap()).iter().all(|&ok| ok));
            going_on.store(false, Ordering::Relaxed);
            reader.join().unwrap();
        });
    }
    assert_eq!(std::fs::read_dir(&d).unwrap().count(), 8);
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 017 FR77: a project's manifest is there with all that it says while it's written again, and one that's a link stays that: what it leads to is written. Red first: a `lake` that began
/// beside another one found an empty manifest, "invalid JSON: unexpected end of input".
#[test]
fn a_manifest_is_never_there_in_part() {
    init();
    let d = std::env::temp_dir().join(format!("slean-lake-manifest-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(d.join("own")).unwrap();
    let file = d.join("lake-manifest.json");
    let save = |file: &Path| {
        let none = LArray::<Obj>::new();
        slean_lake::load::manifest::manifest_save_entries(&path(file), none).is_ok()
    };
    assert!(save(&file));
    let said = std::fs::read(&file).unwrap();
    assert!(said.ends_with(b"}\n"));
    let going_on = AtomicBool::new(true);
    std::thread::scope(|s| {
        let reader = s.spawn(|| {
            let mut looks = 0;
            while going_on.load(Ordering::Relaxed) {
                // (on Windows it can't be opened in the moment in which it's replaced)
                if let Ok(is) = std::fs::read(&file) {
                    assert_eq!(is, said, "a part of it");
                    looks += 1;
                }
            }
            looks
        });
        let writers = [(); 2].map(|()| s.spawn(|| (0..2000).all(|_| save(&file) || cfg!(windows))));
        assert!(writers.map(|w| w.join().unwrap()).iter().all(|&ok| ok));
        going_on.store(false, Ordering::Relaxed);
        assert!(reader.join().unwrap() > 0);
    });
    #[cfg(unix)]
    {
        let (link, own) = (d.join("link.json"), d.join("own/lake-manifest.json"));
        std::fs::write(&own, "").unwrap();
        std::os::unix::fs::symlink(&own, &link).unwrap();
        assert!(save(&link));
        assert!(std::fs::symlink_metadata(&link).unwrap().is_symlink());
        assert_eq!(std::fs::read(&own).unwrap(), said);
        // (one that can be written, and nothing can be put beside it: as Lake does it. And one that can't be, though something can.)
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
        let may = |at: &Path, mode| {
            std::fs::set_permissions(at, std::fs::Permissions::from_mode(mode)).unwrap()
        };
        std::fs::write(&own, "").unwrap();
        let which = std::fs::metadata(&own).unwrap().ino();
        may(&d.join("own"), 0o500);
        // (nothing of that holds for the system's administrator)
        if std::fs::write(d.join("own/x"), "").is_err() {
            assert!(save(&own));
            assert_eq!(std::fs::read(&own).unwrap(), said);
            assert_eq!(std::fs::metadata(&own).unwrap().ino(), which);
            may(&d.join("own"), 0o700);
            may(&own, 0o400);
            assert!(!save(&own));
        }
        may(&d.join("own"), 0o700);
    }
    assert!(!save(&d.join("no/lake-manifest.json")));
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 017 FR77: of two that write a cached file the first one's stays, as Lake's `writeFileIfNew` leaves it. A copy that
/// fails leaves nothing, no part beside it either, and takes nothing away. A file that can't be made is an error in Lean's
/// words and by its own name, and so is one that is there and can't be written.
#[test]
fn a_write_that_fails_leaves_nothing() {
    init();
    let d = std::env::temp_dir().join(format!("slean-lake-fails-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let (one, two) = (d.join("one"), d.join("two"));
    let as_it_is = |_: &FilePath| Ok(());
    for text in ["one", "two"] {
        assert!(write_file_if_new(&path(&one), &LString::new(text)).is_ok());
        assert_eq!(std::fs::read(&one).unwrap(), b"one");
    }
    assert!(copy_whole(&path(&one), &path(&two), as_it_is).is_ok());
    assert!(write_whole(&path(&one), &bytes(b"three"), as_it_is).is_ok());
    let fails = |_: &FilePath| Err(Error::user_error(LString::new("no")));
    assert_eq!(said(copy_whole(&path(&one), &path(&two), fails), &d), "no");
    let new = d.join("new");
    assert_eq!(said(copy_whole(&path(&one), &path(&new), fails), &d), "no");
    assert_eq!(std::fs::read(&one).unwrap(), b"three");
    assert_eq!(std::fs::read(&two).unwrap(), b"one");
    let nowhere = path(&d.join("no/c"));
    let none = "no such file or directory (error code: 2)\n  file: D/no/c";
    assert_eq!(said(copy_whole(&path(&one), &nowhere, as_it_is), &d), none);
    let text = LString::new("x");
    assert_eq!(said(write_file_if_new(&nowhere, &text), &d), none);
    assert_eq!(std::fs::read_dir(&d).unwrap().count(), 2);
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 017 FR77: a file whose last bytes find no room is no file of the cache, however few they are: the C library holds up to
/// 4 KiB of them back until the file is closed. Red first: each of these was there, up to 4,095 bytes short, and no error.
#[cfg(unix)]
#[test]
fn a_file_whose_last_bytes_find_no_room_is_not_there() {
    use nix::sys::resource::{RLIM_INFINITY, Resource, setrlimit};
    use nix::sys::signal::{SigHandler, Signal, signal};
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    init();
    let d = std::env::temp_dir().join(format!("slean-lake-room-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    // SAFETY: a signal that this process does without: a write past the limit is an error then.
    unsafe { signal(Signal::SIGXFSZ, SigHandler::SigIgn) }.unwrap();
    const ROOM: usize = 1 << 20;
    setrlimit(Resource::RLIMIT_FSIZE, ROOM as u64, RLIM_INFINITY).unwrap();
    let write = |more: usize| {
        let file = d.join(format!("{more}"));
        let r = write_bin_file_if_new(&path(&file), &bytes(&vec![7; ROOM + more]));
        (r.is_ok(), std::fs::metadata(&file).ok().map(|m| m.len()))
    };
    let made = [0, 1, 500, 4095, 4096, 100_000].map(write);
    setrlimit(Resource::RLIMIT_FSIZE, RLIM_INFINITY, RLIM_INFINITY).unwrap();
    assert_eq!(made[0], (true, Some(ROOM as u64)));
    assert_eq!(made[1..], [(false, None); 5]);
    std::fs::remove_dir_all(&d).unwrap();
}

/// spec 017 FR77: the system's own compiler, archiver and linker make the same file under the other name as under the right one, whenever they do: an object, an archive, a
/// library, a program. And what a Mac's library is called is its own name. (Red first: an archive said when it was made.)
#[test]
fn the_systems_own_tools_make_the_same_file_again() {
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    init();
    let dir = std::env::temp_dir().join(format!("slean-own-tools-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let at = |name: &str| FilePath::mk(LString::new(&dir.join(name).to_string_lossy()));
    std::fs::write(dir.join("one.c"), "int one(void) { return 1; }\n").unwrap();
    std::fs::write(dir.join("main.c"), "int main(void) { return 0; }\n").unwrap();
    let args = |args: &[&str]| -> LArray<LString> {
        LArray::from_vec(args.iter().map(|a| LString::new(a)).collect())
    };
    let (cc, ar) = if cfg!(windows) {
        ("clang", "llvm-ar")
    } else {
        ("cc", "ar")
    };
    let tool = |name: &str| FilePath::mk(LString::new(name));
    let object = dir.join("one.o").display().to_string();
    let make = |by_its_name: bool| -> Vec<Vec<u8>> {
        // (an option that names the file has it made in its own place)
        let more: &[&str] = if by_its_name { &["-MMD"] } else { &[] };
        let log = || LArray::<Obj>::new().into_obj();
        let right = |r: Obj| {
            let c = r.ctor().unwrap();
            let said = LArray::<Obj>::cast_ref(c.field(1));
            let said = said.iter().map(|e| {
                let text = LString::cast_ref(e.ctor().unwrap().field(0));
                text.as_str().to_string()
            });
            assert_eq!(c.tag(), 0, "{:?}", said.collect::<Vec<_>>());
        };
        let pic = args(&[&["-c", "-fPIC"][1..], more].concat());
        right(compile_o(at("one.o"), at("one.c"), &pic, tool(cc), log()));
        let objects = LArray::from_vec(vec![at("one.o")]);
        right(compile_static_lib(
            at("libone.a"),
            objects,
            tool(ar),
            false,
            log(),
        ));
        let none = LOption::none;
        let of_one = args(&[&[&*object], more].concat());
        right(compile_shared_lib(
            at("libone.so"),
            &of_one,
            tool(cc),
            none(),
            log(),
        ));
        let main = dir.join("main.c").display().to_string();
        let of_main = args(&[&[&*main, &object], more].concat());
        right(compile_exe(at("main"), &of_main, tool(cc), none(), log()));
        let each = ["one.o", "libone.a", "libone.so", "main"];
        let read = |name: &str| std::fs::read(dir.join(name)).unwrap();
        each.map(read).to_vec()
    };
    let first = make(false);
    // (an archive or a library may say the second in which it was made)
    std::thread::sleep(std::time::Duration::from_millis(1100));
    let again = make(false);
    for (i, name) in ["the object", "the archive", "the library"]
        .into_iter()
        .enumerate()
    {
        assert!(first[i] == again[i], "{name} is another each time");
    }
    // (with its own name the linker on Windows says when)
    let by_its_name = make(true);
    assert!(first[0] == by_its_name[0] && first[1] == by_its_name[1]);
    if !cfg!(windows) {
        assert!(
            first[2] == by_its_name[2],
            "the library has another name in it"
        );
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
