//! The compacted-region externs against the reference toolchain's .olean files, on slean-rt's own
//! runtime: reading chains (mapped, and relocated when the base address is taken), saving them
//! back byte for byte, round trips of fresh objects, closures (format v3), and Lean's error
//! messages.

use slean_base::names::{self, Part};
use slean_olean_abi::externs::{
    lean_compacted_region_free, lean_compacted_region_read, lean_compacted_region_save,
    module_files,
};
// Lean's Init ports: what the runtime takes from Init.
use slean_init as _;
use slean_rt::lean::*;
use std::ffi::{CStr, c_void};
use std::path::{Path, PathBuf};
use std::sync::Once;

/// `MAP_FIXED_NOREPLACE` where the kernel has it (Linux); elsewhere (macOS) none: the address is
/// a hint, which the kernel honors when the range is free (the test asserts it got it).
#[cfg(target_os = "linux")]
const MAP_NOREPLACE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(not(target_os = "linux"))]
const MAP_NOREPLACE: libc::c_int = 0;

fn init() {
    static INIT: Once = Once::new();
    // Initializes slean-rt once for the test process.
    INIT.call_once(|| {
        // A validation record and key of this test process's own (spec 017 FR22).
        let d = std::env::temp_dir().join(format!("slean-roundtrip-{}", std::process::id()));
        // SAFETY: before any thread of this process reads the environment.
        unsafe {
            std::env::set_var("XDG_CACHE_HOME", d.join("cache-home"));
            std::env::set_var("XDG_CONFIG_HOME", d.join("config"));
            lean_initialize_runtime_module();
        }
    });
}

fn lib_lean() -> PathBuf {
    let stock = slean_test_env::stock_toolchain().unwrap_or_else(|e| panic!("{e}"));
    stock.join("lib/lean")
}

unsafe fn mk_str(s: &str) -> *mut lean_object {
    mk_string(s)
}

/// A `Name` object with its cached hash (`Name.str` has a computed `hash` field).
unsafe fn mk_name(text: &str) -> *mut lean_object {
    unsafe {
        let mut n = lean_box(0);
        let mut h = names::ANONYMOUS_HASH;
        for part in names::read(text).expect("Lean reads a name") {
            let Part::Str(part) = part else {
                panic!("a number in {text}");
            };
            h = names::hash(h, Part::Str(part));
            let o = lean_alloc_ctor(1, 2, 8);
            lean_ctor_set(o, 0, n);
            lean_ctor_set(o, 1, mk_str(part));
            lean_ctor_set_uint64(o, 16, h);
            n = o;
        }
        n
    }
}

unsafe fn mk_array(items: &[*mut lean_object]) -> *mut lean_object {
    unsafe {
        let a = lean_alloc_array(items.len(), items.len());
        for (i, &x) in items.iter().enumerate() {
            lean_inc(x);
            *lean_array_cptr(a).add(i) = x;
        }
        a
    }
}

/// The value of an `IO` result (owned), or the error message.
unsafe fn io_value(r: *mut lean_object) -> Result<*mut lean_object, String> {
    unsafe {
        if lean_io_result_is_ok(r) {
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            Ok(v)
        } else {
            let e = lean_ctor_get(r, 0);
            let msg = lean_ctor_get(e, 0);
            let s = CStr::from_ptr(lean_string_cstr(msg) as *const std::ffi::c_char)
                .to_string_lossy()
                .into_owned();
            lean_dec(r);
            Err(s)
        }
    }
}

/// The part files of a module, in chain order.
fn parts(base: &Path) -> Vec<PathBuf> {
    let mut v = vec![base.to_path_buf()];
    for ext in ["olean.server", "olean.private"] {
        let p = base.with_extension(ext);
        if p.exists() {
            v.push(p);
        }
    }
    v
}

/// Read a module's chain as `readModuleDataPartsOfMod` does: each part with the earlier parts
/// as dependency regions. Returns (root, region) per part.
unsafe fn read_chain(files: &[PathBuf]) -> Vec<(*mut lean_object, *mut lean_object)> {
    unsafe {
        let mut out: Vec<(*mut lean_object, *mut lean_object)> = Vec::new();
        for f in files {
            let regions: Vec<*mut lean_object> = out.iter().map(|p| p.1).collect();
            let deps = mk_array(&regions);
            let name = mk_str(f.to_str().unwrap());
            let pair =
                io_value(lean_compacted_region_read(name, deps)).unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            lean_dec(deps);
            let root = lean_ctor_get(pair, 0);
            let region = lean_ctor_get(pair, 1);
            lean_inc(region);
            lean_dec(pair);
            out.push((root, region));
        }
        out
    }
}

/// Save the roots as one chain (as `saveModuleDataParts`), returning the written files' bytes.
unsafe fn save_chain(module: &str, roots: &[*mut lean_object], dir: &Path) -> Vec<Vec<u8>> {
    unsafe {
        let key = mk_name(module);
        let deps = mk_array(&[]);
        let mut prev = lean_box(0);
        let mut out = Vec::new();
        for (i, &root) in roots.iter().enumerate() {
            let f = dir.join(format!("part{i}.olean"));
            let name = mk_str(f.to_str().unwrap());
            let handle = io_value(lean_compacted_region_save(name, key, root, deps, prev, 0))
                .unwrap_or_else(|e| panic!("{e}"));
            lean_dec(name);
            out.push(std::fs::read(&f).unwrap());
            std::fs::remove_file(&f).unwrap();
            let some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, handle);
            prev = some;
        }
        lean_dec(prev);
        lean_dec(deps);
        lean_dec(key);
        out
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-olean-abi-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn module_name(lib: &Path, olean: &Path) -> String {
    olean
        .strip_prefix(lib)
        .unwrap()
        .with_extension("")
        .to_str()
        .unwrap()
        .replace('/', ".")
}

/// Panics unless `saved` is `f`'s bytes, naming the first byte that differs.
fn assert_same_bytes(f: &Path, saved: &[u8]) {
    let orig = std::fs::read(f).unwrap();
    if orig == saved {
        return;
    }
    let at = orig
        .iter()
        .zip(saved)
        .position(|(a, b)| a != b)
        .unwrap_or(orig.len().min(saved.len()));
    panic!(
        "{} differs from byte {at} ({} bytes read, {} saved): {:02x?} read, {:02x?} saved",
        f.display(),
        orig.len(),
        saved.len(),
        &orig[at..orig.len().min(at + 16)],
        &saved[at..saved.len().min(at + 16)],
    );
}

/// spec 017 FR1: a region read and saved back gives the same bytes, a module's `.olean` parts
/// included: each big number object is written as its own copy, as Lean's compactor writes it
/// (Prelude's parts hold equal big numbers in distinct objects).
#[test]
fn read_and_save_back_byte_for_byte() {
    init();
    let lib = lib_lean();
    let dir = temp_dir("roundtrip");
    for m in ["Init/Prelude.olean", "Init/Core.olean", "Lean/Expr.olean"] {
        let base = lib.join(m);
        let files = parts(&base);
        // SAFETY: reads and saves Lean objects through the externs.
        unsafe {
            let chain = read_chain(&files);
            let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
            let saved = save_chain(&module_name(&lib, &base), &roots, &dir);
            for (f, s) in files.iter().zip(&saved) {
                assert_same_bytes(f, s);
            }
            for (_, region) in chain.into_iter().rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// With the base address taken, the chain is read into heap buffers and every pointer is fixed
/// (the dependent parts through their dependency regions); the objects still save back to the
/// same bytes.
/// spec 017 FR1: a chain of relocated regions saves back byte for byte.
#[cfg(unix)]
#[test]
fn relocated_chain_saves_back_byte_for_byte() {
    init();
    let lib = lib_lean();
    let dir = temp_dir("relocated");
    let base = lib.join("Init/Data/Nat/Basic.olean");
    let files = parts(&base);
    let bytes = std::fs::read(&files[0]).unwrap();
    let addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize;
    // SAFETY: an anonymous page at the module's base address (never replacing a mapping), then
    // reads and saves through the externs.
    unsafe {
        let block = libc::mmap(
            addr as *mut c_void,
            4096,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | MAP_NOREPLACE,
            -1,
            0,
        );
        assert_eq!(block as usize, addr, "could not reserve the base address");
        let chain = read_chain(&files);
        let region0 = chain[0].1;
        assert_eq!(
            lean_ctor_get_uint8(region0, 40),
            0,
            "part 0 must not be mapped"
        );
        let roots: Vec<_> = chain.iter().map(|c| c.0).collect();
        let saved = save_chain(&module_name(&lib, &base), &roots, &dir);
        for (f, s) in files.iter().zip(&saved) {
            assert!(std::fs::read(f).unwrap() == *s, "{} differs", f.display());
        }
        for (_, region) in chain.into_iter().rev() {
            io_value(lean_compacted_region_free(region)).unwrap();
        }
        libc::munmap(block, 4096);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

unsafe extern "C" fn dummy_fn(x: *mut lean_object) -> *mut lean_object {
    x
}

/// spec 044 FR49: modules of one build that save data under one name at once each succeed, as modules in
/// processes of their own do, and the file is one of their writes. (With one temporary file for the
/// process, saves failed: "No such file or directory".)
#[test]
fn one_file_saved_from_many_threads_at_once() {
    init();
    let dir = temp_dir("at-once");
    let file = dir.join("shared.olean");
    slean_base::sync::scope(|s| {
        for i in 0..16usize {
            let file = &file;
            s.spawn(move || {
                // SAFETY: each thread's own objects, passed through the extern.
                unsafe {
                    let text = mk_str(&i.to_string().repeat(1000));
                    let (key, deps) = (mk_name("Shared"), mk_array(&[]));
                    let name = mk_str(file.to_str().unwrap());
                    for _ in 0..50 {
                        let saved =
                            lean_compacted_region_save(name, key, text, deps, lean_box(0), 0);
                        lean_dec(io_value(saved).unwrap());
                    }
                    for o in [text, key, deps, name] {
                        lean_dec(o);
                    }
                }
            });
        }
    });
    // SAFETY: the file the threads wrote.
    let text = unsafe {
        let root = read_chain(&[file])[0].0;
        CStr::from_ptr(lean_string_cstr(root) as *const _)
            .to_str()
            .unwrap()
            .to_string()
    };
    assert!((0..16).any(|i| text == i.to_string().repeat(1000)));
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1, "nothing left");
    let _ = std::fs::remove_dir_all(&dir);
}

/// spec 017 FR75: a module's part holds equal big numbers once, however many objects they were in memory. A
/// program's region holds one for each, as Lean's does.
#[test]
fn a_module_s_part_holds_equal_big_numbers_once() {
    init();
    let file = temp_dir("big-once").join("Big.olean");
    let saved = |numbers: &[*mut lean_object], own: bool| {
        // SAFETY: fresh objects, passed through the extern, or on loan to slean's own code.
        unsafe {
            let (key, data, deps) = (mk_name("Big"), mk_array(numbers), mk_array(&[]));
            let path = file.to_str().unwrap();
            if own {
                let part = (path.to_string(), lean_obj::ffi::borrow(&data));
                let files = module_files(lean_obj::ffi::borrow(&key), std::iter::once(part));
                let [(of, bytes)] = <[_; 1]>::try_from(files.unwrap()).unwrap();
                assert_eq!(of, path);
                assert!(!file.exists(), "nothing is written");
                return bytes;
            }
            let name = mk_str(path);
            let r = lean_compacted_region_save(name, key, data, deps, lean_box(0), 0);
            io_value(r).unwrap();
        }
        let bytes = std::fs::read(&file).unwrap();
        std::fs::remove_file(&file).unwrap();
        bytes
    };
    // SAFETY: a string of digits.
    let big = || unsafe { lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr()) };
    let (one, other) = (big(), big());
    let once = saved(&[one, one], true);
    assert_eq!(once, saved(&[one, other], true));
    assert_eq!(once, saved(&[one, one], false));
    assert!(once.len() < saved(&[one, other], false).len());
    let _ = std::fs::remove_dir_all(file.parent().unwrap());
}

/// spec 017 FR85: objects in memory, as `lean -o` writes them, give one file whether one thread goes through them or several, in however many
/// pieces, and however little these may hold: each held once or often, equal ones apart; a thunk and a task with their values. A thunk that
/// has none yet and an array that waits for its entries are the one thread's: it runs the one once, and asks for the others.
#[test]
fn objects_in_memory_in_pieces_are_the_same_file() {
    use lean_obj::{LArray, Obj, Persistent, Value as _};
    use slean_olean::writer::Cut;
    use slean_olean_abi::externs::{new_state, save_part};
    init();
    // SAFETY: fresh objects, all kept until the end.
    unsafe {
        let ctor = |tag: u32, held: &[*mut lean_object], bytes: u64| {
            let o = lean_alloc_ctor(tag, held.len() as u32, 8);
            for (i, &x) in held.iter().enumerate() {
                lean_inc(x);
                lean_ctor_set(o, i as u32, x);
            }
            lean_ctor_set_uint64(o, 8 * held.len() as u32, bytes);
            o
        };
        let big = || lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        let (one, text) = (big(), mk_str("shared by many"));
        let mut all = Vec::new();
        for i in 0..400u64 {
            let own = mk_str(&format!("text {}", i % 90));
            let number = if i % 3 == 0 { one } else { big() };
            let leaf = ctor(1, &[own, number], i % 7);
            let last = *all.last().unwrap_or(&text);
            let pair = ctor(2, &[leaf, if i % 5 == 0 { text } else { last }], i % 2);
            all.push(match i % 11 {
                0 => mk_array(&[pair, leaf, lean_box(i as usize), pair]),
                1 => lean_thunk_pure(pair),
                2 => lean_task_pure(pair),
                _ => pair,
            });
        }
        let key = mk_name("InPieces");
        let write = |data: *mut lean_object, cut: Cut| {
            let mut st = new_state(key, Vec::new(), false);
            st.compactor.share_mpz = true;
            st.compactor.cut = cut;
            save_part(&mut st, data, false).unwrap()
        };
        let data = mk_array(&all);
        let want = write(data, Cut::Never);
        for (pieces, room) in [
            (1, 1 << 30),
            (3, 1 << 30),
            (1000, 1 << 30),
            (17, 5000),
            (4, 0),
        ] {
            let file = write(data, Cut::Always(pieces, room));
            assert!(file == want, "{pieces} pieces, {room} bytes");
        }
        assert!(want.len() > 20_000);

        // a thunk that hasn't run, near the end: nobody runs it but the one thread
        static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        extern "C-unwind" fn run(_: *mut lean_object) -> *mut lean_object {
            RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            // SAFETY: a fresh string.
            unsafe { mk_str("what the thunk gives") }
        }
        let thunk = || lean_mk_thunk(lean_alloc_closure(run as *mut c_void, 1, 0));
        let with = |t: *mut lean_object| {
            let mut some = all.clone();
            some.insert(390, t);
            mk_array(&some)
        };
        let runs = || RUNS.load(std::sync::atomic::Ordering::Relaxed);
        let want = write(with(thunk()), Cut::Never);
        assert_eq!(runs(), 1);
        for (i, pieces) in [2, 40, 1000].into_iter().enumerate() {
            let file = write(with(thunk()), Cut::Always(pieces, 1 << 30));
            assert!(file == want, "{pieces} pieces");
            assert_eq!(runs(), i + 2);
        }

        // an empty array that waits for its entries gets them from whoever put it there, whom the one thread asks; another empty one is what
        // it is for all threads
        type Waits = Vec<(usize, Option<std::thread::ThreadId>)>;
        static WAITS: std::sync::Mutex<Waits> = std::sync::Mutex::new(Vec::new());
        slean_rt::object::set_entries_of(|addr| {
            let mut waits = WAITS.lock().unwrap();
            for (_, asked_by) in waits.iter_mut().filter(|w| w.0 == addr) {
                *asked_by = Some(std::thread::current().id());
                let array = addr as *mut lean_object;
                // SAFETY: the array below, which is never freed.
                let array: &LArray<Obj> = lean_obj::ffi::borrow(&array);
                array.fill(&[7, 8].map(|n| Persistent::of(&Obj::boxed(n)).unwrap()));
            }
        });
        let holder = |a: *mut lean_object| with(ctor(3, &[mk_array(&[]), a], 0));
        let want = write(holder(mk_array(&[lean_box(7), lean_box(8)])), Cut::Never);
        for pieces in [2, 40, 1000] {
            let array = LArray::<Obj>::to_fill(2);
            let addr = array.as_obj().addr();
            WAITS.lock().unwrap().push((addr, None));
            let file = write(
                holder(addr as *mut lean_object),
                Cut::Always(pieces, 1 << 30),
            );
            assert!(file == want, "{pieces} pieces");
            let (_, asked_by) = WAITS.lock().unwrap().pop().unwrap();
            assert_eq!(
                asked_by,
                Some(std::thread::current().id()),
                "{pieces} pieces"
            );
        }
    }
}

/// spec 043 FR34: as a module's file is written, whoever hears of an object that a function goes through hears of each in the module's
/// data, on the thread that writes, in however many pieces; and not of the data itself, nor of what goes into another file.
#[test]
fn what_lies_in_a_module_s_data_is_told_of() {
    use slean_olean::writer::Cut;
    use slean_olean_abi::externs::{new_state, save_part_as};
    use std::collections::BTreeSet;
    use std::sync::Mutex;
    init();
    // (this test's objects have a tag that no other's have)
    const ITS: u32 = 77;
    static TOLD: Mutex<Vec<(std::thread::ThreadId, usize)>> = Mutex::new(Vec::new());
    // SAFETY: the tag of a live object is readable; the other notes an address.
    unsafe {
        slean_rt::observe::set_whole(slean_rt::observe::Whole {
            is_told: |o| lean_ptr_tag(o) as u32 == ITS,
            read: |o| {
                if lean_ptr_tag(o) as u32 == ITS {
                    let at = (std::thread::current().id(), o as usize);
                    TOLD.lock().unwrap().push(at);
                }
            },
        });
    }
    // SAFETY: fresh objects, all kept until the end.
    unsafe {
        let one = |tag: u32, held: *mut lean_object| {
            let o = lean_alloc_ctor(tag, 1, 0);
            lean_ctor_set(o, 0, held);
            o
        };
        let mut all = Vec::new();
        let mut its = BTreeSet::new();
        for i in 0..400 {
            let text = one(1, mk_str(&format!("text {i}")));
            // (one in fifty is an object to be told of, with another in it)
            all.push(match i % 50 {
                7 => {
                    let inner = one(ITS, text);
                    let outer = one(ITS, inner);
                    its.extend([inner as usize, outer as usize]);
                    outer
                }
                _ => text,
            });
        }
        let data = one(ITS, mk_array(&all));
        let key = mk_name("Told");
        let write = |cut: Cut, module: bool| {
            let mut st = new_state(key, Vec::new(), false);
            st.compactor.cut = cut;
            let file = save_part_as(&mut st, data, false, false, module).unwrap();
            (file, std::mem::take(&mut *TOLD.lock().unwrap()))
        };
        let (want, untold) = write(Cut::Never, false);
        assert_eq!(untold, []);
        let me = std::thread::current().id();
        for cut in [
            Cut::Never,
            Cut::Always(3, 1 << 30),
            Cut::Always(40, 1 << 30),
        ] {
            let (file, told) = write(cut, true);
            assert!(file == want);
            assert!(told.iter().all(|(thread, _)| *thread == me));
            let told: Vec<usize> = told.into_iter().map(|(_, o)| o).collect();
            assert_eq!(told.len(), its.len(), "each once");
            assert_eq!(BTreeSet::from_iter(told), its, "but the data itself");
        }
    }
}

/// Fresh objects of every kind round-trip; closures need `allowClosures` (format v3).
#[test]
fn fresh_objects_round_trip() {
    init();
    let dir = temp_dir("fresh");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let big = lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        let s = mk_str("héllo");
        let arr = mk_array(&[s, big, lean_box(7)]);
        let ctor = lean_alloc_ctor(3, 2, 8);
        lean_ctor_set(ctor, 0, arr);
        lean_ctor_set(ctor, 1, mk_str("héllo"));
        lean_ctor_set_uint64(ctor, 16, 0xdead_beef);
        lean_dec(s);
        lean_dec(big);
        let key = mk_name("Fresh.Module");
        let deps = mk_array(&[]);
        let f = dir.join("fresh.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            ctor,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap();
        lean_dec(handle);
        let pair = io_value(lean_compacted_region_read(fname, deps)).unwrap();
        let root = lean_ctor_get(pair, 0);
        assert_eq!(lean_ptr_tag(root), 3);
        assert_eq!(lean_ctor_get_uint64(root, 16), 0xdead_beef);
        let a = lean_ctor_get(root, 0);
        assert_eq!(lean_array_size(a), 3);
        let s1 = lean_array_get_core(a, 0);
        let s2 = lean_ctor_get(root, 1);
        assert_eq!(s1, s2, "equal strings are shared");
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(s1) as *const _)
                .to_str()
                .unwrap(),
            "héllo"
        );
        let n = lean_array_get_core(a, 1);
        let back = lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        assert!(lean_nat_eq(n, back));
        lean_dec(back);
        assert_eq!(lean_array_get_core(a, 2), lean_box(7));
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();

        // A closure is refused in v2 and kept (code pointer and captured values) in v3.
        let clo = lean_alloc_closure(dummy_fn as *mut c_void, 2, 1);
        lean_closure_set(clo, 0, mk_str("captured"));
        let f3 = dir.join("closure.olean");
        let fname3 = mk_str(f3.to_str().unwrap());
        let err = io_value(lean_compacted_region_save(
            fname3,
            key,
            clo,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert!(err.contains("Closures cannot be compacted"), "{err}");
        let handle = io_value(lean_compacted_region_save(
            fname3,
            key,
            clo,
            deps,
            lean_box(0),
            1,
        ))
        .unwrap();
        lean_dec(handle);
        assert_eq!(std::fs::read(&f3).unwrap()[5], 3, "format v3");
        // spec 017 FR22: Lean's reader reads the v3/v4 region back as this user's own snapshot
        // (sealed when saved), a copy of it too, but none with a byte changed or without its seal; and
        // the sealed policy reads it, code pointer and captured values kept.
        let own = io_value(lean_compacted_region_read(fname3, deps))
            .expect("this user's own snapshot reads");
        let region = lean_ctor_get(own, 1);
        lean_inc(region);
        lean_dec(own);
        lean_dec(io_value(lean_compacted_region_free(region)).unwrap());
        only_whole_copies_are_read(&f3, deps);
        let l = slean_olean_abi::reader::read_file_with(
            f3.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::SEALED,
        )
        .unwrap();
        let root = l.root;
        assert_eq!(lean_ptr_tag(root), LeanClosure);
        assert_eq!(lean_closure_fun(root), dummy_fn as *mut c_void);
        assert_eq!(lean_closure_arity(root), 2);
        let cap = lean_closure_get(root, 0);
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(cap) as *const _)
                .to_str()
                .unwrap(),
            "captured"
        );
        lean_dec(clo);
        lean_dec(ctor);
        lean_dec(fname);
        lean_dec(fname3);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// The pack-built objects of [`pack_row_references_round_trip`] (by address) and what the reader
/// resolves their references to.
static PACK_OBJECTS: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());
static PACK_RESOLVED: std::sync::Mutex<Vec<usize>> = std::sync::Mutex::new(Vec::new());

fn test_pack_ref(addr: usize) -> Option<u64> {
    let objs = PACK_OBJECTS.lock().unwrap();
    let i = objs.iter().position(|&a| a == addr)?;
    Some(slean_olean_abi::live::pack_ref(3, 2, i as u32 * 1000 + 7))
}

fn test_pack_resolve(dep: u16, table: u8, row: u32) -> Result<usize, String> {
    assert_eq!((dep, table), (3, 2));
    let i = (row - 7) / 1000;
    PACK_RESOLVED
        .lock()
        .unwrap()
        .get(i as usize)
        .copied()
        .ok_or_else(|| format!("no row {row}"))
}

/// spec 017 FR22, spec 043 FR25: the region file `saved`, over `deps`, which this user's slean sealed at its end, is read
/// from a copy too, and from none with a byte of it changed, its seal's too, or without its seal.
///
/// # Safety
/// `deps` is a live `Array CompactedRegion` (borrowed).
unsafe fn only_whole_copies_are_read(saved: &std::path::Path, deps: *mut lean_object) {
    let copy = saved.with_extension("copy");
    // SAFETY: a new string, which is given back below.
    let fcopy = unsafe { mk_str(copy.to_str().unwrap()) };
    let read = |bytes: &[u8]| {
        std::fs::write(&copy, bytes).unwrap();
        // SAFETY: live objects, and what's read is freed at once.
        unsafe {
            io_value(lean_compacted_region_read(fcopy, deps)).map(|pair| {
                let region = lean_ctor_get(pair, 1);
                lean_inc(region);
                lean_dec(pair);
                lean_dec(io_value(lean_compacted_region_free(region)).unwrap());
            })
        }
    };
    let bytes = std::fs::read(saved).unwrap();
    read(&bytes).expect("a whole copy");
    let (region, seal) = slean_olean::seal::split_end(&bytes).expect("a seal at its end");
    assert!(seal.lines().count() >= 2);
    let refused = |bytes: &[u8], what: &str| {
        let why = read(bytes).expect_err(what);
        assert!(
            why.contains(slean_olean_abi::reader::REFUSED),
            "{what}: {why}"
        );
    };
    refused(region, "without its seal");
    let in_data = slean_olean::header::HEADER_SIZE + 16;
    for at in [in_data, region.len() - 1, region.len(), region.len() + 65] {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        refused(&changed, &format!("byte {at} changed"));
    }
    // SAFETY: the test's own string.
    unsafe { lean_dec(fcopy) };
}

/// spec 017 FR54: a snapshot refers to the persistent objects a pack's rows built (the hook
/// says which) instead of holding them, its header says so, and its reader resolves each
/// reference through its hook (the rows built again), every other object read back as saved.
#[test]
fn pack_row_references_round_trip() {
    init();
    let dir = temp_dir("pack-refs");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let built = [mk_name("Pack.Row.Zero"), mk_str("a pack's string")];
        for &o in &built {
            lean_mark_persistent(o);
        }
        let again = [mk_name("Pack.Row.Again"), mk_str("built again")];
        for &o in &again {
            lean_mark_persistent(o);
        }
        *PACK_OBJECTS.lock().unwrap() = built.iter().map(|&o| o as usize).collect();
        *PACK_RESOLVED.lock().unwrap() = again.iter().map(|&o| o as usize).collect();
        slean_olean_abi::live::set_pack_ref_hook(test_pack_ref);
        slean_olean_abi::reader::set_pack_resolve_hook(test_pack_resolve);
        let ctor = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(ctor, 0, built[0]);
        lean_ctor_set(ctor, 1, built[1]);
        lean_ctor_set(ctor, 2, mk_str("the snapshot's own"));
        let key = mk_name("Pack.Snapshot");
        let deps = mk_array(&[]);
        let f = dir.join("refs.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            ctor,
            deps,
            lean_box(0),
            1,
        ))
        .unwrap();
        lean_dec(handle);
        let bytes = std::fs::read(&f).unwrap();
        assert_eq!(
            bytes[6] & slean_olean::header::FLAG_PACK_REFS,
            slean_olean::header::FLAG_PACK_REFS,
            "the header says the region holds pack references"
        );
        // Neither pack object's bytes are in the file: the name's last component nor the string.
        let has = |needle: &[u8]| bytes.windows(needle.len()).any(|w| w == needle);
        assert!(
            !has(b"a pack's string"),
            "a pack's object is referred to, not copied"
        );
        assert!(!has(b"Zero"), "a pack's object is referred to, not copied");
        assert!(has(b"the snapshot's own"));
        let pair = io_value(lean_compacted_region_read(fname, deps)).unwrap();
        let root = lean_ctor_get(pair, 0);
        assert_eq!(
            lean_ctor_get(root, 0),
            again[0],
            "a reference reads as its row built again"
        );
        assert_eq!(lean_ctor_get(root, 1), again[1]);
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(lean_ctor_get(root, 2)) as *const _)
                .to_str()
                .unwrap(),
            "the snapshot's own"
        );
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();
        // A region holding pack references that this user's slean did not seal is refused, whatever its references.
        only_whole_copies_are_read(&f, deps);
        // A data region (format 2: no closures, never sealed) holding them is refused too.
        let f2 = dir.join("refs2.olean");
        let fname2 = mk_str(f2.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname2,
            key,
            ctor,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap();
        lean_dec(handle);
        let l = slean_olean_abi::reader::read_file_with(
            f2.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::DATA,
        );
        assert!(
            l.as_ref()
                .is_err_and(|e| e.contains("pack row references in a region slean did not seal")),
            "{:?}",
            l.err()
        );
        lean_dec(fname2);
        PACK_OBJECTS.lock().unwrap().clear();
        lean_dec(ctor);
        lean_dec(fname);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 017 FR22: a snapshot saved by a process whose code sat elsewhere (another address layout,
/// as each run of slean gets) is read with its closures' code moved: for a zero-sized Rust
/// closure (lean-obj's `Closure::zst`), both its trampoline and the entry address its first fixed
/// argument holds, boxed, so the closure read back runs its own code (`--incr-load` crashed on the
/// parser's closures before).
#[test]
fn a_relocated_rust_closure_runs_its_own_code() {
    init();
    let dir = temp_dir("zst");
    // SAFETY: builds objects with slean-rt and lean-obj and passes them through the externs.
    unsafe {
        let clo = lean_obj::closure::Closure::from_fn(1, |args: Vec<lean_obj::Obj>| {
            let n = args[0].unbox().expect("a scalar");
            lean_obj::Obj::boxed(n + 1)
        });
        let raw = lean_obj::ffi::into_raw(clo);
        let fun = lean_closure_fun(raw) as usize;
        assert!(lean_obj::closure::is_unboxed_trampoline(fun));
        let entry = lean_closure_get(raw, 0) as usize;
        let key = mk_name("Zst.Snapshot");
        let deps = mk_array(&[]);
        let f = dir.join("zst.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            raw,
            deps,
            lean_box(0),
            1,
        ))
        .unwrap();
        lean_dec(handle);
        // The same snapshot as saved with the code `shift` bytes lower: the closure table's code
        // address, the boxed entry address and every library base of the library table moved
        // down by it.
        let shift: usize = 0x10_0000;
        let mut bytes = std::fs::read(&f).unwrap();
        assert_eq!(bytes[5], 3, "format v3");
        let word = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        let half = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let data_off = slean_olean::header::HEADER_SIZE + 8;
        let data_end = data_off + word(&bytes, slean_olean::header::HEADER_SIZE) as usize;
        assert_eq!(half(&bytes, data_end), 1, "one closure");
        let fun_at = data_off + word(&bytes, data_end + 4) as usize;
        assert_eq!(word(&bytes, fun_at) as usize, fun);
        assert_eq!(word(&bytes, fun_at + 16) as usize, entry, "the boxed entry");
        bytes[fun_at..fun_at + 8].copy_from_slice(&((fun - shift) as u64).to_le_bytes());
        bytes[fun_at + 16..fun_at + 24]
            .copy_from_slice(&((entry - 2 * shift) as u64).to_le_bytes());
        // The library table, after the closure count and its one offset.
        let mut p = data_end + 12;
        let libs = half(&bytes, p);
        p += 4;
        for _ in 0..libs {
            let base = word(&bytes, p) as usize;
            bytes[p..p + 8].copy_from_slice(&((base - shift) as u64).to_le_bytes());
            p += 12 + half(&bytes, p + 8) as usize;
        }
        let moved = dir.join("moved.olean");
        std::fs::write(&moved, &bytes).unwrap();
        let l = slean_olean_abi::reader::read_file_with(
            moved.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::SEALED,
        )
        .unwrap();
        let root = l.root;
        assert_eq!(lean_closure_fun(root) as usize, fun);
        assert_eq!(lean_closure_get(root, 0) as usize, entry);
        lean_inc(root);
        assert_eq!(lean_apply_1(root, lean_box(41)), lean_box(42));
        lean_dec(raw);
        lean_dec(fname);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A snapshot holding one closure, saved under `dir` as `name`, its bytes cut after the closure
/// table and given the library table `libs` (each a base address and a name) instead.
fn closure_snapshot_with_libraries(
    dir: &std::path::Path,
    name: &str,
    libs: &[(u64, String)],
) -> std::path::PathBuf {
    // SAFETY: builds objects with slean-rt and lean-obj and passes them through the externs.
    unsafe {
        let clo =
            lean_obj::closure::Closure::from_fn(1, |args: Vec<lean_obj::Obj>| args[0].clone());
        let raw = lean_obj::ffi::into_raw(clo);
        let key = mk_name("Libs.Snapshot");
        let deps = mk_array(&[]);
        let f = dir.join(format!("{name}.saved.olean"));
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            raw,
            deps,
            lean_box(0),
            1,
        ))
        .unwrap();
        lean_dec(handle);
        lean_dec(raw);
        lean_dec(fname);
        lean_dec(deps);
        lean_dec(key);
        let mut bytes = std::fs::read(&f).unwrap();
        let word = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap());
        let half = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
        let data_off = slean_olean::header::HEADER_SIZE + 8;
        let data_end = data_off + word(&bytes, slean_olean::header::HEADER_SIZE) as usize;
        assert_eq!(half(&bytes, data_end), 1, "one closure");
        bytes.truncate(data_end + 12);
        bytes.extend_from_slice(&(libs.len() as u32).to_le_bytes());
        for (base, id) in libs {
            bytes.extend_from_slice(&base.to_le_bytes());
            bytes.extend_from_slice(&(id.len() as u32).to_le_bytes());
            bytes.extend_from_slice(id.as_bytes());
        }
        let out = dir.join(format!("{name}.olean"));
        std::fs::write(&out, &bytes).unwrap();
        out
    }
}

/// spec 043 FR10: a region's library table records each library's file identity; a library
/// linked again at the same path since (its identity another) refuses the region before anything
/// is loaded or moved, and a saved region names the libraries with their identities, as they were when
/// this process loaded them.
#[test]
fn a_region_whose_library_changed_since_is_refused() {
    init();
    let dir = temp_dir("libchanged");
    let lib = dir.join("libpkg.slean.so");
    std::fs::write(&lib, b"a library").unwrap();
    let path = lib.to_str().unwrap().to_string();
    let now = slean_olean_abi::libs::library_identity(&path).unwrap();
    assert_eq!(
        slean_olean_abi::libs::split_library_id(&format!("{path}\0{now}")),
        (path.as_str(), Some(now.as_str()))
    );
    assert_eq!(
        slean_olean_abi::libs::split_library_id(&path),
        (path.as_str(), None)
    );
    // (linked again in place, as many bytes and its time put back: spec 011 FR33)
    slean_test_env::store_over(&lib, b"A library");
    let after = slean_olean_abi::libs::library_identity(&path).unwrap();
    assert_ne!(after, now);
    let now = after;
    let f = closure_snapshot_with_libraries(&dir, "changed", &[(0x1000, format!("{path}\01:2:3"))]);
    // SAFETY: a region file this test wrote, refused before any object is read.
    let r = unsafe {
        slean_olean_abi::reader::read_file_with(
            f.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::SEALED,
        )
    };
    match r {
        Ok(_) => panic!("a region whose library changed was read"),
        Err(e) => assert!(
            e.contains("library changed since the region was saved"),
            "{e}"
        ),
    }
    // One this process loaded is the file it loaded, not what is at its path since: a region saved with
    // the new one is refused. Two loaded from one path are neither.
    let identity = || slean_olean_abi::libs::library_identity(&path);
    slean_base::natives::note_library(&path);
    std::fs::write(dir.join("linked"), b"linked again").unwrap();
    std::fs::rename(dir.join("linked"), &lib).unwrap();
    assert_eq!(identity(), Some(now));
    slean_base::natives::note_library(&path);
    assert_eq!(identity(), None);
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 043 FR10: a region saved by another build of the program (its library table's entry for
/// the program, an empty name, with another identity than the running executable's) is refused
/// before any closure is moved; a region saved by this one names the executable's identity.
#[test]
fn a_region_saved_by_another_build_is_refused() {
    init();
    let dir = temp_dir("otherbuild");
    let here = slean_olean_abi::libs::library_identity("").expect("the executable's identity");
    assert!(!here.is_empty());
    let f = closure_snapshot_with_libraries(&dir, "other", &[(0x1000, "\x001:2:3".to_string())]);
    // SAFETY: a region file this test wrote, refused before any object is read.
    let r = unsafe {
        slean_olean_abi::reader::read_file_with(
            f.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::SEALED,
        )
    };
    match r {
        Ok(_) => panic!("a region another build saved was read"),
        Err(e) => assert!(e.contains("saved by another build of slean"), "{e}"),
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 043 FR10: a region whose closures sit in a library this process has not loaded is refused
/// (and the run that was given the snapshot ends with that error, spec 043 FR8).
#[test]
fn a_region_needing_a_library_not_loaded_is_refused() {
    init();
    let dir = temp_dir("libmissing");
    let lib = dir.join("libother.slean.so");
    std::fs::write(&lib, b"not loaded").unwrap();
    let path = lib.to_str().unwrap().to_string();
    let identity = slean_olean_abi::libs::library_identity(&path).unwrap();
    let f = closure_snapshot_with_libraries(
        &dir,
        "missing",
        &[(0x1000, format!("{path}\0{identity}"))],
    );
    // SAFETY: a region file this test wrote, refused before any object is read.
    let r = unsafe {
        slean_olean_abi::reader::read_file_with(
            f.to_str().unwrap(),
            vec![],
            slean_olean_abi::validate::Policy::SEALED,
        )
    };
    match r {
        Ok(_) => panic!("a region needing a library not loaded was read"),
        Err(e) => assert!(e.contains("is not loaded in this process"), "{e}"),
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 003 FR15: an external object whose value gives a replacement is written as that
/// replacement, once however often the graph reaches it (in a constructor and in an array here),
/// and an external whose value gives none is refused.
#[test]
fn live_externals_compact_as_their_replacement() {
    use lean_obj::Value;
    use lean_obj::external::{ExternalClass, ExternalValue};
    struct Replaced(u64);
    impl ExternalValue for Replaced {
        fn compact_as(&self) -> Option<lean_obj::Obj> {
            Some(
                lean_obj::Obj::new_ctor(
                    2,
                    [
                        lean_obj::LString::new("replaced").into_obj(),
                        lean_obj::Obj::boxed(self.0 as usize),
                    ],
                    0,
                )
                .finish(),
            )
        }
    }
    struct Opaque;
    impl ExternalValue for Opaque {}
    init();
    let dir = temp_dir("external");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let ext = lean_obj::ffi::into_raw(ExternalClass::<Replaced>::of().wrap(Replaced(5)));
        lean_inc(ext);
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, ext);
        let root = mk_array(&[r, ext]);
        lean_dec(r);
        lean_dec(ext);
        let key = mk_name("External.Module");
        let deps = mk_array(&[]);
        let f = dir.join("external.olean");
        let fname = mk_str(f.to_str().unwrap());
        let handle = io_value(lean_compacted_region_save(
            fname,
            key,
            root,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap();
        lean_dec(handle);
        let pair = io_value(lean_compacted_region_read(fname, deps)).unwrap();
        let back = lean_ctor_get(pair, 0);
        assert_eq!(lean_array_size(back), 2);
        let in_ctor = lean_ctor_get(lean_array_get_core(back, 0), 0);
        let in_array = lean_array_get_core(back, 1);
        assert_eq!(in_ctor, in_array, "one replacement for the one external");
        assert_eq!(lean_ptr_tag(in_array), 2);
        assert_eq!(
            CStr::from_ptr(lean_string_cstr(lean_ctor_get(in_array, 0)) as *const _)
                .to_str()
                .unwrap(),
            "replaced"
        );
        assert_eq!(lean_ctor_get(in_array, 1), lean_box(5));
        let region = lean_ctor_get(pair, 1);
        lean_inc(region);
        lean_dec(pair);
        io_value(lean_compacted_region_free(region)).unwrap();

        let opaque = lean_obj::ffi::into_raw(ExternalClass::<Opaque>::of().wrap(Opaque));
        let f2 = dir.join("opaque.olean");
        let fname2 = mk_str(f2.to_str().unwrap());
        let err = io_value(lean_compacted_region_save(
            fname2,
            key,
            opaque,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert!(
            err.contains("external objects cannot be compacted"),
            "{err}"
        );
        lean_dec(opaque);
        // spec 010 FR85: a file with a string that is no text would be refused by whoever imports it
        let odd = lean_mk_string_from_bytes_unchecked(c"a\xff".as_ptr(), 2);
        let err = io_value(lean_compacted_region_save(
            fname2,
            key,
            odd,
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert!(err.contains("a string that is no UTF-8"), "{err}");
        lean_dec(odd);
        lean_dec(root);
        lean_dec(fname);
        lean_dec(fname2);
        lean_dec(deps);
        lean_dec(key);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn errors_are_leans() {
    init();
    let dir = temp_dir("errors");
    // SAFETY: calls the externs on bad inputs.
    unsafe {
        let deps = mk_array(&[]);
        let missing = dir.join("missing.olean");
        let name = mk_str(missing.to_str().unwrap());
        let e = io_value(lean_compacted_region_read(name, deps)).unwrap_err();
        // (there Lean says the system's number alone)
        let why = match cfg!(windows) {
            true => "2",
            false => "No such file or directory",
        };
        assert_eq!(
            e,
            format!("failed to open file '{}': {why}", missing.display())
        );
        lean_dec(name);
        let garbage = dir.join("garbage.olean");
        std::fs::write(&garbage, vec![7u8; 200]).unwrap();
        let name = mk_str(garbage.to_str().unwrap());
        let e = io_value(lean_compacted_region_read(name, deps)).unwrap_err();
        assert_eq!(
            e,
            format!(
                "failed to read file '{}', invalid header",
                garbage.display()
            )
        );
        lean_dec(name);
        let key = mk_name("M");
        let nodir = dir.join("no/such/dir/x.olean");
        let name = mk_str(nodir.to_str().unwrap());
        let e = io_value(lean_compacted_region_save(
            name,
            key,
            lean_box(1),
            deps,
            lean_box(0),
            0,
        ))
        .unwrap_err();
        assert_eq!(
            e,
            format!(
                "failed to write '{0}': failed to create file '{0}'",
                nodir.display()
            )
        );
        lean_dec(name);
        lean_dec(key);
        lean_dec(deps);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 011 FR32, spec 003 FR17: a module's parts read again in the same process, unchanged, with
/// the same dependencies, are the first read's regions, freed or not (the same roots and bytes,
/// nothing read or fixed up again, counted as shared reads): a freed region's bytes stay as they
/// were, and nothing else is ever at their addresses. A rewritten part, or the same file with other
/// dependencies, is read afresh.
#[test]
fn unchanged_regions_are_shared_by_their_reads() {
    init();
    // (a file changed just before a read may change again and keep its identity)
    let settled =
        || std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
    let lib = lib_lean();
    let rel = "Init/Data/Array/Basic.olean";
    let originals = parts(&lib.join(rel));
    let dir = temp_dir("shared-files");
    let copies: Vec<PathBuf> = originals
        .iter()
        .map(|f| dir.join(f.strip_prefix(&lib).unwrap()))
        .collect();
    std::fs::create_dir_all(copies[0].parent().unwrap()).unwrap();
    for (o, c) in originals.iter().zip(&copies) {
        std::fs::copy(o, c).unwrap();
    }
    settled();
    // SAFETY: reads and frees regions through the externs; a freed region's bytes stay.
    unsafe {
        let shared = || slean_olean_abi::reader::read_counts().3;
        let buffer = |region: *mut lean_object| {
            (lean_ctor_get(region, 1) as usize).wrapping_sub(lean_ctor_get_usize(region, 4))
                as *mut u8
        };
        let bytes = |region: *mut lean_object| {
            let size = lean_ctor_get_usize(region, 2);
            std::slice::from_raw_parts(buffer(region), size).to_vec()
        };
        let free = |regions: Vec<(*mut lean_object, *mut lean_object)>| {
            for (_, region) in regions.into_iter().rev() {
                io_value(lean_compacted_region_free(region)).unwrap();
            }
        };
        let first = read_chain(&copies);
        let before = shared();
        let second = read_chain(&copies);
        assert_eq!(shared() - before, copies.len() as u64, "every part shared");
        for (a, b) in first.iter().zip(&second) {
            assert_eq!(a.0, b.0, "the same root");
            assert_eq!(buffer(a.1), buffer(b.1), "the same bytes");
        }
        // the same file with other dependencies (none): read afresh
        let name = mk_str(copies[1].to_str().unwrap());
        let none = mk_array(&[]);
        let other = io_value(lean_compacted_region_read(name, none));
        lean_dec(name);
        lean_dec(none);
        if let Ok(pair) = other {
            let region = lean_ctor_get(pair, 1);
            assert_ne!(buffer(region), buffer(first[1].1), "other dependencies");
            lean_inc(region);
            lean_dec(pair);
            io_value(lean_compacted_region_free(region)).unwrap();
        }
        // every read freed: the bytes stay, and the next read is given them (on Windows they go with the last one, so that the program may write the file: they're put
        // back into their place, spec 003 FR17)
        let (main, was) = (buffer(first[0].1), bytes(first[0].1));
        free(first);
        free(second);
        #[cfg(unix)]
        assert!(
            std::slice::from_raw_parts(main, was.len()) == was,
            "a freed region's bytes as they were"
        );
        let before = shared();
        let third = read_chain(&copies);
        assert_eq!(
            shared() - before,
            copies.len() as u64,
            "every part shared again"
        );
        assert_eq!(buffer(third[0].1), main, "the freed region");
        free(third);

        // the main part rewritten in place (a new change time): read afresh, from its file, and
        // never where the first one was, whose bytes stay readable
        std::fs::write(&copies[0], std::fs::read(&originals[0]).unwrap()).unwrap();
        let before = shared();
        let fourth = read_chain(&copies);
        assert_eq!(
            shared() - before,
            0,
            "a rewritten part and its dependents read afresh"
        );
        let (at, len) = (buffer(fourth[0].1) as usize, was.len());
        assert!(
            at + len <= main as usize || main as usize + len <= at,
            "another region where a freed one was"
        );
        free(fourth);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 036 FR3: v4.37's format 4 is format 3's layout under version 4, closures or not, with its
/// trailer (closure offsets and library table) reserved in the compactor at once: each reservation
/// rounds up to 8 bytes, so without closures the reserved size is the file's (format 3 reserved
/// the count and the table apart, 8 bytes more), from which the next part of a chain is placed.
#[test]
fn format_4_lays_out_format_3_with_one_trailer_reservation() {
    use slean_olean_abi::externs::{new_state, save_part_as};
    init();
    // SAFETY: builds objects with slean-rt and compacts them.
    unsafe {
        let data = lean_alloc_ctor(1, 1, 8);
        lean_ctor_set(data, 0, mk_str("format four"));
        lean_ctor_set_uint64(data, 8, 42);
        let key = mk_name("Format.Four");
        let save = |allow: bool, v4: bool| {
            let mut st = new_state(key, Vec::new(), allow);
            let bytes = save_part_as(&mut st, data, allow, v4, false).unwrap();
            (bytes, st.compactor.data().len())
        };
        let (v4, reserved4) = save(false, true);
        let (v4c, _) = save(true, true);
        let (v3, reserved3) = save(true, false);
        let (v2, _) = save(false, false);
        assert_eq!((v4[5], v3[5], v2[5]), (4, 3, 2), "the header's version");
        let data_size = u64::from_le_bytes(v4[88..96].try_into().unwrap()) as usize;
        // no closures: a count of 0 offsets and a table of 0 libraries
        assert_eq!(v4.len(), 96 + data_size + 8);
        assert_eq!(&v4[96 + data_size..], &[0u8; 8]);
        assert_eq!(v4, v4c, "the same file, closures allowed or not");
        assert_eq!(&v4[6..], &v3[6..], "format 3's bytes past the version");
        assert_eq!(reserved4, v4.len(), "the trailer reserved at once");
        assert_eq!(
            reserved3,
            v3.len() + 8,
            "format 3's count and table reserved apart"
        );
        lean_dec(data);
        lean_dec(key);
    }
}

/// The closure of the test below that stands for another one, and that one.
static STANDS_FOR: std::sync::Mutex<Option<(usize, usize)>> = std::sync::Mutex::new(None);

fn test_closure(o: usize) -> Option<lean_obj::Obj> {
    let (of, stands_for) = (*STANDS_FOR.lock().unwrap())?;
    // SAFETY: the test's closure, alive for the test, with a reference for the caller.
    (o == of).then(|| unsafe {
        lean_inc(stands_for as *mut lean_object);
        lean_obj::ffi::from_raw(stands_for as *mut lean_object)
    })
}

/// spec 015 FR86: a closure over code that no loaded library has, as code compiled just in time, is
/// refused: a file names a function by its library, and its address means nothing in another process. It
/// was written as a function of the library that ends below it, and called there. One that stands
/// for another closure is written as that one, wherever it is met.
#[test]
fn a_closure_over_code_of_no_library_is_not_written() {
    init();
    let dir = temp_dir("no-library");
    // SAFETY: builds objects with slean-rt and passes them through the externs.
    unsafe {
        let code: &'static mut [u8] = Box::leak(vec![0; 64].into_boxed_slice());
        let made = lean_alloc_closure(code.as_mut_ptr() as *mut c_void, 2, 1);
        lean_closure_set(made, 0, mk_str("captured"));
        let own = lean_alloc_closure(dummy_fn as *mut c_void, 2, 1);
        lean_closure_set(own, 0, mk_str("captured"));
        let (key, deps) = (mk_name("No.Library"), mk_array(&[]));
        let save = |name: &str, o: lean_obj_arg| {
            let fname = mk_str(dir.join(name).to_str().unwrap());
            let saved = lean_compacted_region_save(fname, key, o, deps, lean_box(0), 1);
            io_value(saved).map(|region| {
                lean_dec(region);
                let read = io_value(lean_compacted_region_read(fname, deps)).unwrap();
                lean_ctor_get(read, 0)
            })
        };
        let why = save("refused.olean", made).unwrap_err();
        assert!(
            why.contains("does not belong to any loaded library"),
            "{why}"
        );

        *STANDS_FOR.lock().unwrap() = Some((made as usize, own as usize));
        lean_obj::states::set_stands_for(test_closure);
        lean_inc(made);
        lean_inc(made);
        let pair = mk_array(&[made, made]);
        let runs_dummy =
            |c: *mut lean_object| lean_closure_fun(c) as usize == dummy_fn as *const () as usize;
        assert!(runs_dummy(save("root.olean", made).unwrap()));
        let pair = save("inside.olean", pair).unwrap();
        let (a, b) = (lean_array_get_core(pair, 0), lean_array_get_core(pair, 1));
        assert!(runs_dummy(a) && a == b, "one closure, as it was");
    }
}
