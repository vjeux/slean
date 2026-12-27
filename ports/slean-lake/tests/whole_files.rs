//! spec 017 FR77: what slean's Lake writes into its cache, and restores from it, is there whole or not at all. On slean-rt
//! alone.

// The C entries of Lean's CaDiCaL bindings, which the binary links from slean-cadical, and those of slean-lean's functions.
use slean_cadical as _;
use slean_lean_capi as _;

use lean_obj::{LByteArray, LString, Value as _};
use lean_types::ByteArray;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::init::system::io_error::{Error, ErrorApi as _};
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
