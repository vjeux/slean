//! The file-system and environment entries of `IO` over `#[abi(frame)]` (spec 003 FR19): this
//! binary links slean-rt-core alone and calls the C entries as compiled Lean code does.
#![cfg(feature = "abi")]

use slean_rt_core::io::*;
use slean_rt_core::lean::*;

mod frame_stubs;

/// A fresh Lean string of `s`.
fn s(s: &str) -> *mut lean_object {
    slean_rt_core::lean::mk_string(s)
}

/// Whether the `IO` result `r` is a success (and releases it).
unsafe fn ok(r: *mut lean_object) -> bool {
    // SAFETY: an owned result.
    unsafe {
        let b = lean_io_result_is_ok(r);
        lean_dec(r);
        b
    }
}

/// spec 003 FR19: a directory is made, a file in it renamed, linked and removed, and the directory
/// removed; each step's failure is an `IO` error, and a path holding a NUL byte is refused.
#[test]
fn files_and_directories_round_trip() {
    let dir = std::env::temp_dir().join(format!("slean-io-frame-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let p = |name: &str| s(&dir.join(name).to_string_lossy());
    // SAFETY: the entries' Lean signatures: borrowed strings, owned results.
    unsafe {
        let d = s(&dir.to_string_lossy());
        assert!(ok(lean_io_create_dir(d)));
        assert!(!ok(lean_io_create_dir(d)), "it exists");
        let (a, b, c) = (p("a"), p("b"), p("c"));
        std::fs::write(dir.join("a"), b"x").unwrap();
        assert!(ok(lean_io_rename(a, b)));
        assert!(!dir.join("a").exists() && dir.join("b").exists());
        assert!(!ok(lean_io_rename(a, c)), "no such file");
        assert!(ok(lean_io_hard_link(b, c)));
        assert_eq!(std::fs::read(dir.join("c")).unwrap(), b"x");
        assert!(ok(lean_io_remove_file(b)));
        assert!(!ok(lean_io_remove_file(b)), "removed already");
        assert!(!ok(lean_io_remove_dir(d)), "not empty");
        assert!(ok(lean_io_remove_file(c)));
        assert!(ok(lean_io_remove_dir(d)));
        assert!(!dir.exists());
        let nul = s("a\0b");
        assert!(!ok(lean_io_remove_file(nul)));
        for o in [d, a, b, c, nul] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: a directory lists its entries (each with the directory's name as its root), and a
/// file's metadata gives its size and type, a symbolic link's its own unless followed.
#[test]
fn directories_list_and_files_have_metadata() {
    let dir = std::env::temp_dir().join(format!("slean-io-frame-md-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("f"), b"hello").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(dir.join("f"), dir.join("l")).unwrap();
    // SAFETY: as above; the results are owned, their fields read while they live.
    unsafe {
        let d = s(&dir.to_string_lossy());
        let r = lean_io_read_dir(d);
        assert!(lean_io_result_is_ok(r));
        let arr = lean_io_result_get_value(r);
        let mut names: Vec<Vec<u8>> = (0..lean_array_size(arr))
            .map(|i| {
                let e = lean_array_get_core(arr, i);
                assert_eq!(lean_ctor_get(e, 0), d, "the root is the directory's name");
                lean_string_bytes(lean_ctor_get(e, 1)).to_vec()
            })
            .collect();
        names.sort();
        #[cfg(unix)]
        assert_eq!(names, vec![b"f".to_vec(), b"l".to_vec()]);
        lean_dec(r);
        let f = s(&dir.join("f").to_string_lossy());
        let m = lean_io_metadata(f);
        assert!(lean_io_result_is_ok(m));
        let md = lean_io_result_get_value(m);
        assert_eq!(lean_ctor_get_uint64(md, 16), 5, "byteSize");
        assert_eq!(lean_ctor_get_uint8(md, 32), 1, "a regular file");
        lean_dec(m);
        let m = lean_io_metadata(d);
        assert_eq!(
            lean_ctor_get_uint8(lean_io_result_get_value(m), 32),
            0,
            "a directory"
        );
        lean_dec(m);
        #[cfg(unix)]
        {
            let l = s(&dir.join("l").to_string_lossy());
            let m = lean_io_symlink_metadata(l);
            assert_eq!(
                lean_ctor_get_uint8(lean_io_result_get_value(m), 32),
                2,
                "a link"
            );
            lean_dec(m);
            let m = lean_io_metadata(l);
            assert_eq!(
                lean_ctor_get_uint8(lean_io_result_get_value(m), 32),
                1,
                "followed"
            );
            lean_dec(m);
            lean_dec(l);
        }
        let missing = s(&dir.join("missing").to_string_lossy());
        assert!(!ok(lean_io_metadata(missing)));
        assert!(!ok(lean_io_read_dir(missing)));
        for o in [d, f, missing] {
            lean_dec(o);
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 003 FR19: `realPath` (which takes its argument) resolves a path through a symbolic link, and a
/// missing file is `noFileOrDirectory` about that name.
#[test]
fn real_paths_resolve_and_missing_ones_are_errors() {
    let dir = std::env::temp_dir().join(format!("slean-io-frame-rp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir(&dir).unwrap();
    #[cfg(unix)]
    let real = std::fs::canonicalize(&dir).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(&dir, dir.with_extension("link")).unwrap();
    // SAFETY: as above; `realpath` takes the name's reference.
    unsafe {
        #[cfg(unix)]
        {
            let r = lean_io_realpath(s(&dir.with_extension("link").to_string_lossy()));
            assert!(lean_io_result_is_ok(r));
            assert_eq!(
                lean_string_bytes(lean_io_result_get_value(r)),
                real.as_os_str().as_encoded_bytes()
            );
            lean_dec(r);
        }
        let r = lean_io_realpath(s(&dir.join("missing").to_string_lossy()));
        assert!(!lean_io_result_is_ok(r));
        // the stand-in `noFileOrDirectory` constructor (tag 20) about the name
        let e = lean_ctor_get(r, 0);
        assert_eq!(lean_ptr_tag(e), 20);
        assert!(lean_string_bytes(lean_ctor_get(e, 0)).ends_with(b"missing"));
        lean_dec(r);
    }
    #[cfg(unix)]
    std::fs::remove_file(dir.with_extension("link")).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 003 FR19: an environment variable's value is `some`, a missing one `none`, and a name
/// holding a NUL byte has none.
#[test]
fn environment_variables_are_read() {
    // SAFETY: as above; `getenv` returns an owned `Option String`.
    unsafe {
        std::env::set_var("SLEAN_IO_FRAME_TEST", "v1");
        let name = s("SLEAN_IO_FRAME_TEST");
        let r = lean_io_getenv(name);
        assert!(!lean_is_scalar(r));
        let v = lean_ctor_get(r, 0);
        assert_eq!(lean_string_bytes(v), b"v1");
        lean_dec(r);
        let missing = s("SLEAN_IO_FRAME_TEST_MISSING");
        assert_eq!(lean_io_getenv(missing), lean_box(0));
        let nul = s("SLEAN_IO_FRAME_TEST\0X");
        assert_eq!(lean_io_getenv(nul), lean_box(0));
        for o in [name, missing, nul] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: the current directory is read and set, and setting a missing one is an error.
#[test]
fn the_current_directory_is_read_and_set() {
    // SAFETY: as above.
    unsafe {
        let r = lean_io_process_get_current_dir();
        assert!(lean_io_result_is_ok(r));
        let here = lean_string_bytes(lean_io_result_get_value(r)).to_vec();
        assert_eq!(
            here,
            std::env::current_dir()
                .unwrap()
                .as_os_str()
                .as_encoded_bytes()
        );
        let missing = s("/no/such/directory/for/slean");
        assert!(!ok(lean_io_process_set_current_dir(missing)));
        let same = s(&String::from_utf8(here).unwrap());
        assert!(ok(lean_io_process_set_current_dir(same)));
        for o in [r, missing, same] {
            lean_dec(o);
        }
        assert!(ok(lean_io_app_path()));
        assert!(ok(lean_io_current_dir()));
    }
}

/// spec 003 FR19: the clocks, the heartbeat counter and random bytes over the frame: the monotonic
/// clocks never go back, the wall clock is past 2020, a heartbeat count set is read back, and the
/// random bytes asked for come back in that number; a size whose array would overflow the address
/// space is an `IO` error, before anything is allocated (spec 010 FR42).
#[test]
fn clocks_heartbeats_and_random_bytes_answer() {
    // SAFETY: the entries' Lean signatures: owned results, an owned `Nat` for the heartbeats.
    unsafe {
        let (a, b) = (lean_io_mono_nanos_now(), lean_io_mono_nanos_now());
        assert!(lean_uint64_of_nat(a) <= lean_uint64_of_nat(b));
        let (c, d) = (lean_io_mono_ms_now(), lean_io_mono_ms_now());
        assert!(lean_uint64_of_nat(c) <= lean_uint64_of_nat(d));
        let t = lean_get_current_time();
        assert!(lean_io_result_is_ok(t));
        let ts = lean_io_result_get_value(t);
        let secs = lean_ctor_get(ts, 0);
        assert!(lean_is_scalar(secs) && lean_scalar_to_int64(secs) > 1_577_836_800);
        let nanos = lean_ctor_get(ts, 1);
        assert!(lean_is_scalar(nanos) && (0..1_000_000_000).contains(&lean_scalar_to_int64(nanos)));
        for o in [a, b, c, d, t] {
            lean_dec(o);
        }
        let before = lean_io_get_num_heartbeats();
        let set = lean_io_set_heartbeats(lean_uint64_to_nat(1 << 40));
        assert_eq!(set, lean_box(0));
        let now = lean_io_get_num_heartbeats();
        let n = lean_uint64_of_nat(now);
        assert!((1 << 40..(1 << 40) + 100_000).contains(&n), "{n}");
        lean_dec(lean_io_set_heartbeats(before));
        lean_dec(now);
        for n in [0, 1, 300, 5000] {
            let r = lean_io_get_random_bytes(n);
            assert!(lean_io_result_is_ok(r));
            assert_eq!(lean_sarray_size(lean_io_result_get_value(r)), n);
            lean_dec(r);
        }
        assert!(
            !ok(lean_io_get_random_bytes(usize::MAX)),
            "an array no memory holds"
        );
    }
}

/// spec 001 FR5: a number of the engine's that's an object in Lean is in this thread's count of heartbeats once, however often that's read, and
/// also where the count is saved, something is done and it's set to what it was.
#[test]
fn the_engines_numbers_are_in_the_count_once() {
    use slean_base::{heartbeats, number::Natural};
    use slean_rt_core::alloc::{get_num_heartbeats, set_heartbeats};
    let long = Natural::from(u64::MAX);
    let start = get_num_heartbeats();
    heartbeats::nat(&long);
    heartbeats::nat(&long);
    heartbeats::nat(&Natural::ONE);
    let saved = get_num_heartbeats();
    assert_eq!((saved - start, get_num_heartbeats()), (2, saved));
    heartbeats::nat(&long);
    set_heartbeats(saved);
    assert_eq!((get_num_heartbeats(), get_num_heartbeats()), (saved, saved));
    heartbeats::nat(&long);
    assert_eq!(get_num_heartbeats() - saved, 1);
}

/// spec 003 FR19: access rights are set (a file made read-only refuses to be opened for writing,
/// and writable again accepts), a missing file's are an `IO` error, and a path holding a NUL byte
/// is refused.
#[test]
fn access_rights_are_set() {
    let path = std::env::temp_dir().join(format!("slean-io-frame-chmod-{}", std::process::id()));
    std::fs::write(&path, b"x").unwrap();
    // SAFETY: as above: borrowed strings, owned results.
    unsafe {
        let p = s(&path.to_string_lossy());
        assert!(ok(lean_chmod(p, 0o444)));
        assert!(std::fs::metadata(&path).unwrap().permissions().readonly());
        assert!(ok(lean_chmod(p, 0o644)));
        assert!(!std::fs::metadata(&path).unwrap().permissions().readonly());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert!(ok(lean_chmod(p, 0o600)));
            let mode = std::fs::metadata(&path).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
        }
        let missing = s("/no/such/file/for/slean");
        assert!(!ok(lean_chmod(missing, 0o644)));
        let nul = s("a\0b");
        assert!(!ok(lean_chmod(nul, 0o644)));
        for o in [p, missing, nul] {
            lean_dec(o);
        }
    }
    std::fs::remove_file(&path).unwrap();
}

/// `fun _ => 42`, a closure of one argument.
fn forty_two() -> *mut lean_object {
    extern "C-unwind" fn f(_: *mut lean_object) -> *mut lean_object {
        lean_box(42)
    }
    // SAFETY: a fresh closure of a one-argument function, no fixed arguments.
    unsafe { lean_alloc_closure(f as *mut core::ffi::c_void, 1, 0) }
}

/// spec 003 FR19: the runtime's debugging helpers and limits over the frame (`dbgTrace`,
/// `dbgSleep`, `dbgTraceIfShared`, `dbgStackTrace`, `Runtime.markMultiThreaded`/`markPersistent`,
/// `closureMaxArgs`, `maxSmallNat`): each helper returns what its continuation does, or its
/// argument; a marked object is multi-threaded or persistent.
#[test]
fn debugging_helpers_return_their_continuations_value() {
    use slean_rt_core::object::*;
    // SAFETY: the entries' Lean signatures: owned strings and closures, owned results.
    unsafe {
        assert_eq!(lean_dbg_trace(s("trace"), forty_two()), lean_box(42));
        assert_eq!(lean_dbg_sleep(1, forty_two()), lean_box(42));
        assert_eq!(lean_dbg_stack_trace(forty_two()), lean_box(42));
        let msg = s("x");
        let a = lean_alloc_ctor(0, 0, 1);
        assert_eq!(lean_dbg_trace_if_shared(msg, a), a, "alone");
        lean_inc(a);
        assert_eq!(lean_dbg_trace_if_shared(msg, a), a, "shared");
        lean_dec(a);
        let a = lean_runtime_mark_multi_threaded(a);
        assert!(lean_is_mt(a));
        lean_dec(a);
        let p = lean_runtime_mark_persistent(lean_alloc_ctor(0, 0, 1));
        assert!(lean_is_persistent(p));
        assert_eq!(
            lean_closure_max_args(lean_box(0)),
            lean_box(LEAN_CLOSURE_MAX_ARGS)
        );
        assert_eq!(
            lean_max_small_nat(lean_box(0)),
            lean_box(LEAN_MAX_SMALL_NAT)
        );
        lean_dec(msg);
    }
}

/// A fresh `ByteSlice` of `b`'s bytes from `start` to `stop`.
fn byte_slice(b: &[u8], start: usize, stop: usize) -> *mut lean_object {
    // SAFETY: a fresh byte array of `b`'s bytes, and a fresh structure of it and two small `Nat`s.
    unsafe {
        let a = lean_alloc_sarray(1, b.len(), b.len());
        core::ptr::copy_nonoverlapping(b.as_ptr(), lean_sarray_cptr(a), b.len());
        let s = lean_alloc_ctor(0, 3, 0);
        lean_ctor_set(s, 0, a);
        lean_ctor_set(s, 1, lean_box(start));
        lean_ctor_set(s, 2, lean_box(stop));
        s
    }
}

/// spec 003 FR19: `timeit` and `allocprof` return their action's result (printing their line),
/// `ByteSlice`s compare by the bytes they view, and an uncaught error is shown.
#[test]
fn timing_byte_slices_and_errors_answer() {
    // SAFETY: the entries' Lean signatures: borrowed strings and slices, owned actions and results.
    unsafe {
        let msg = s("took");
        assert_eq!(lean_io_timeit(msg, forty_two()), lean_box(42));
        assert_eq!(lean_io_allocprof(msg, forty_two()), lean_box(42));
        let (a, b) = (byte_slice(b"xxabcx", 2, 5), byte_slice(b"abc", 0, 3));
        assert_eq!(lean_byteslice_beq(a, b), 1);
        let (c, d) = (byte_slice(b"abd", 0, 3), byte_slice(b"abc", 0, 2));
        assert_eq!(lean_byteslice_beq(a, c), 0);
        assert_eq!(lean_byteslice_beq(a, d), 0, "shorter");
        assert_eq!(lean_byteslice_beq(d, d), 1);
        let e = lean_io_result_mk_error(frame_stubs::lean_mk_io_user_error(s("boom")));
        lean_io_result_show_error(e);
        for o in [msg, a, b, c, d, e] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: the array and string entries over the frame: out-of-bounds `get!`/`set!` panic
/// and return their default or array; scalar arrays compare by their bytes; `String.get!` reads
/// the character at a byte position, and panics with the default character at a position inside
/// a character, past the end or too large.
#[test]
fn array_and_string_entries_answer() {
    use slean_rt_core::object::{lean_array_get_panic, lean_array_set_panic, lean_sarray_eq_cold};
    use slean_rt_core::string::lean_string_utf8_get_bang;
    // SAFETY: the entries' Lean signatures: owned defaults, arrays and values; borrowed arrays,
    // strings and positions.
    unsafe {
        assert_eq!(lean_array_get_panic(lean_box(7)), lean_box(7));
        let arr = lean_alloc_array(0, 1);
        assert_eq!(lean_array_set_panic(arr, s("dropped")), arr);
        lean_dec(arr);
        let (a, b, c) = (bytes(b"abc"), bytes(b"abc"), bytes(b"abd"));
        assert!(lean_sarray_eq_cold(a, b) != 0);
        assert!(lean_sarray_eq_cold(a, c) == 0);
        let t = s("h\u{e9}llo");
        assert_eq!(lean_string_utf8_get_bang(t, lean_box(0)), 'h' as u32);
        assert_eq!(lean_string_utf8_get_bang(t, lean_box(1)), 0xe9);
        let default = 'A' as u32;
        assert_eq!(
            lean_string_utf8_get_bang(t, lean_box(2)),
            default,
            "inside a character"
        );
        assert_eq!(
            lean_string_utf8_get_bang(t, lean_box(6)),
            default,
            "past the end"
        );
        for o in [a, b, c, t] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR19: the array, string, `Name` and `ST.Ref` entries over the frame: a byte array and
/// a float array grow by pushes, a slice is copied into another array (growing it), an array of
/// objects grows past its capacity, a string is copied into a larger one, names compare by their
/// components, and a reference is read, set, swapped and taken.
#[test]
fn arrays_names_and_refs_answer() {
    use slean_rt_core::object::*;
    use slean_rt_core::string::lean_copy_string;
    // SAFETY: the entries' Lean signatures: owned arrays, strings and values, borrowed names,
    // references and sources, `Nat` offsets owned.
    unsafe {
        let mut ba = bytes(b"ab");
        for b in b"cdef" {
            ba = lean_byte_array_push(ba, *b);
        }
        assert_eq!(
            core::slice::from_raw_parts(lean_sarray_cptr(ba), lean_sarray_size(ba)),
            b"abcdef"
        );
        let dest = bytes(b"xyz");
        let dest =
            lean_byte_array_copy_slice(ba, lean_box(2), dest, lean_box(1), lean_box(3), false);
        assert_eq!(
            core::slice::from_raw_parts(lean_sarray_cptr(dest), lean_sarray_size(dest)),
            b"xcde"
        );
        let mut fa = lean_alloc_sarray(8, 0, 0);
        fa = lean_float_array_push(fa, 1.5);
        fa = lean_float_array_push(fa, 2.5);
        assert_eq!(lean_sarray_size(fa), 2);
        let mut arr = lean_alloc_array(0, 1);
        for i in 0..5 {
            arr = lean_array_push(arr, lean_box(i));
        }
        assert_eq!(lean_array_size(arr), 5);
        assert_eq!(lean_array_get_core(arr, 4), lean_box(4));
        let t = lean_copy_string(s("abc"), 16);
        assert_eq!(lean_string_bytes(t), b"abc");
        // `Name.str` cells (prefix, component, the cached hash after them): equal names, and a
        // different one given the same hash, so that its components are compared
        let name = |parts: &[&str], hash: u64| {
            let mut n = lean_box(0);
            for p in parts {
                let c = lean_alloc_ctor(1, 2, 8);
                lean_ctor_set(c, 0, n);
                lean_ctor_set(c, 1, s(p));
                lean_ctor_set_uint64(c, 2 * 8, hash);
                n = c;
            }
            n
        };
        let (n1, n2, n3) = (
            name(&["Lean", "Meta"], 7),
            name(&["Lean", "Meta"], 7),
            name(&["Lean", "Elab"], 7),
        );
        assert_eq!(lean_name_eq(n1, n2), 1);
        assert_eq!(lean_name_eq(n1, n3), 0);
        let r = lean_st_mk_ref(lean_box(1));
        assert_eq!(lean_st_ref_get(r), lean_box(1));
        assert_eq!(lean_st_ref_put(r, lean_box(2)), lean_box(0));
        assert_eq!(lean_st_ref_swap(r, lean_box(3)), lean_box(2));
        assert_eq!(lean_st_ref_take(r), lean_box(3));
        for o in [ba, dest, fa, arr, t, n1, n2, n3, r] {
            lean_dec(o);
        }
    }
}

/// spec 003 FR5: a scalar field read through the frame checks its offset without overflowing: an
/// offset near `usize::MAX` panics rather than reading past the object.
#[test]
#[should_panic(expected = "no scalar field")]
fn a_scalar_offset_near_the_end_of_the_address_space_panics() {
    let o = slean_rt_core::frame::Owned::ctor(0, vec![], &[1, 2, 3, 4]);
    let _ = o.borrow().ctor_u8(usize::MAX - 3);
}

/// spec 003 FR5: the frame's `ctor_u32` checks its offset the same way.
#[test]
#[should_panic(expected = "no scalar field")]
fn a_scalar_u32_offset_near_the_end_of_the_address_space_panics() {
    let o = slean_rt_core::frame::Owned::ctor(0, vec![], &[1, 2, 3, 4]);
    let _ = o.borrow().ctor_u32(usize::MAX - 6);
}

/// spec 003 FR5: a constructor made through the frame has a constructor's tag: a tag of another
/// kind (an array's) panics rather than forging that kind's header.
#[test]
#[should_panic(expected = "constructor tag")]
fn a_constructor_with_another_kinds_tag_panics() {
    let _ = slean_rt_core::frame::Owned::ctor(LeanArray, vec![], &[]);
}

/// spec 003 FR5: a constructor made through the frame has at most the fields its header's byte
/// counts.
#[test]
#[should_panic(expected = "256 constructor fields")]
fn a_constructor_with_too_many_fields_panics() {
    let fields = (0..256)
        .map(|_| slean_rt_core::frame::Owned::boxed(0))
        .collect();
    let _ = slean_rt_core::frame::Owned::ctor(0, fields, &[]);
}

/// A fresh `ByteArray` of `b`.
fn bytes(b: &[u8]) -> *mut lean_object {
    // SAFETY: a fresh byte array of `b.len()` bytes, all written.
    unsafe {
        let a = lean_alloc_sarray(1, b.len(), b.len());
        core::ptr::copy_nonoverlapping(b.as_ptr(), lean_sarray_cptr(a), b.len());
        a
    }
}

/// spec 044 FR8: a session has no variable that a process couldn't have: official Lean's error for its name, and nothing is kept.
#[test]
fn a_session_sets_no_variable_that_the_system_would_refuse() {
    use slean_rt_core::uv::system::{lean_uv_os_getenv, lean_uv_os_setenv, lean_uv_os_unsetenv};
    let asked = || {
        // (a name that official Lean takes on Windows, where the C library keeps the directory of each drive so)
        let hidden = !cfg!(windows);
        for (name, wrong) in [
            ("", true),
            ("A=B", true),
            ("A=", true),
            ("=A", hidden),
            ("NEW", false),
        ] {
            let (name_, value) = (s(name), s("v"));
            // SAFETY: two strings of this test's, lent to each call; each result is read and released.
            unsafe {
                assert_eq!(
                    !ok(lean_uv_os_setenv(name_, value)),
                    wrong,
                    "{name:?} is set"
                );
                let r = lean_uv_os_getenv(name_);
                let none = lean_io_result_get_value(r) == lean_box(0);
                assert_eq!(none, wrong, "{name:?} is kept");
                lean_dec(r);
                assert_eq!(!ok(lean_uv_os_unsetenv(name_)), wrong, "{name:?} is unset");
                lean_dec(name_);
                lean_dec(value);
            }
        }
    };
    slean_rt_core::session::Session::new().run(asked).unwrap();
}

/// spec 003 FR19: libuv's system entries (`Std.Internal.UV.System`) over the frame: ids, CPUs, names,
/// the environment, the current directory, random bytes in a resolved promise, resource usage.
#[test]
fn uv_system_entries_answer() {
    use slean_rt_core::uv::system::*;
    // SAFETY: as above; results are owned, read while they live, then released.
    unsafe {
        let value = |r: *mut lean_object| {
            assert!(lean_io_result_is_ok(r));
            lean_io_result_get_value(r)
        };
        let r = lean_uv_os_getpid();
        assert_eq!(lean_unbox_uint64(value(r)), u64::from(std::process::id()));
        lean_dec(r);
        let r = lean_uv_cpu_info();
        let cpus = value(r);
        assert!(lean_array_size(cpus) > 0);
        let first = lean_array_get_core(cpus, 0);
        assert!(
            lean_ctor_get_uint64(lean_ctor_get(first, 1), 0) > 0,
            "user time"
        );
        lean_dec(r);
        let r = lean_uv_os_uname();
        assert!(
            !lean_string_bytes(lean_ctor_get(value(r), 0)).is_empty(),
            "sysname"
        );
        lean_dec(r);
        let (k, v) = (s("SLEAN_UV_FRAME_TEST"), s("v2"));
        assert!(ok(lean_uv_os_setenv(k, v)));
        let r = lean_uv_os_getenv(k);
        assert_eq!(lean_string_bytes(lean_ctor_get(value(r), 0)), b"v2");
        lean_dec(r);
        let r = lean_uv_os_environ();
        let env = value(r);
        let found = (0..lean_array_size(env)).any(|i| {
            lean_string_bytes(lean_ctor_get(lean_array_get_core(env, i), 0))
                == b"SLEAN_UV_FRAME_TEST"
        });
        assert!(found);
        lean_dec(r);
        assert!(ok(lean_uv_os_unsetenv(k)));
        let r = lean_uv_os_getenv(k);
        assert_eq!(value(r), lean_box(0), "none once unset");
        lean_dec(r);
        let nul = s("A\0B");
        assert!(!ok(lean_uv_os_setenv(nul, v)));
        let (dot, missing) = (s("."), s("/no/such/directory/for/slean"));
        assert!(ok(lean_uv_chdir(dot)));
        assert!(!ok(lean_uv_chdir(missing)));
        for o in [k, v, nul, dot, missing] {
            lean_dec(o);
        }
        slean_rt_core::task::lean_init_task_manager_using(1);
        let r = lean_uv_random(16);
        // the promise's task holds `some (Except.ok bytes)`
        let t = slean_rt_core::task::lean_io_promise_result_opt(value(r));
        let res = lean_ctor_get(lean_task_get(t), 0);
        assert_eq!(lean_ptr_tag(res), 1, "Except.ok");
        assert_eq!(lean_sarray_size(lean_ctor_get(res, 0)), 16);
        lean_dec(t);
        lean_dec(r);
        assert!(!ok(lean_uv_random(1 << 40)), "too big");
        for r in [
            lean_uv_getrusage(),
            lean_uv_hrtime(),
            lean_uv_uptime(),
            lean_uv_get_total_memory(),
            lean_uv_os_get_passwd(),
            lean_uv_os_homedir(),
            lean_uv_os_tmpdir(),
            lean_uv_os_gethostname(),
            lean_uv_cwd(),
            lean_uv_exepath(),
        ] {
            assert!(ok(r));
        }
    }
}

/// spec 003 FR19: `Std.Net` addresses over the frame: text forms parse and print back, a malformed one
/// is `none`, and the network interfaces are listed (the loopback one included).
#[test]
fn net_addresses_round_trip() {
    use slean_rt_core::uv::net_addr::*;
    // SAFETY: as above.
    unsafe {
        for (text, pton, ntop) in [
            (
                "192.168.1.20",
                lean_uv_pton_v4 as unsafe extern "C-unwind" fn(_) -> _,
                lean_uv_ntop_v4 as unsafe extern "C-unwind" fn(_) -> _,
            ),
            ("fe80::1:2", lean_uv_pton_v6, lean_uv_ntop_v6),
        ] {
            let t = s(text);
            let r = pton(t);
            assert!(!lean_is_scalar(r), "{text} parses");
            let back = ntop(lean_ctor_get(r, 0));
            assert_eq!(lean_string_bytes(back), text.as_bytes());
            for o in [t, r, back] {
                lean_dec(o);
            }
        }
        for bad in ["1.2.3", "1.2.3.4.5", "::g", "a\0b"] {
            let t = s(bad);
            assert_eq!(lean_uv_pton_v4(t), lean_box(0), "{bad:?}");
            assert_eq!(lean_uv_pton_v6(t), lean_box(0), "{bad:?}");
            lean_dec(t);
        }
        let r = lean_uv_interface_addresses();
        assert!(lean_io_result_is_ok(r));
        let arr = lean_io_result_get_value(r);
        let loopback = (0..lean_array_size(arr)).any(|i| {
            let iface = lean_array_get_core(arr, i);
            // internal, with an IPv4 address of 4 octets
            lean_ctor_get_uint8(iface, 32) == 1
                && lean_ptr_tag(lean_ctor_get(iface, 2)) == 0
                && lean_array_size(lean_ctor_get(lean_ctor_get(iface, 2), 0)) == 4
        });
        assert!(loopback, "the loopback interface");
        lean_dec(r);
    }
}

/// spec 003 FR19: sharing, the runtime's version strings and small big integers over the frame: two
/// equal constructors are equal and hash alike for `sharecommon` (a different scalar is not), and
/// `ShareCommon.shareCommon'` makes them one object; the commit, build type and bundled library
/// versions read as Lean v4.33.1's; `lean_big_int_to_int` makes an integer of its argument.
#[test]
fn sharing_versions_and_integers_answer() {
    use slean_rt_core::init::{
        lean_get_githash, lean_internal_get_build_type, lean_libuv_version, lean_openssl_version,
    };
    use slean_rt_core::nat::lean_big_int_to_int;
    use slean_rt_core::sharecommon::{
        lean_sharecommon_eq, lean_sharecommon_hash, lean_sharecommon_quick,
    };
    // SAFETY: fresh objects passed as the entries' Lean signatures declare (borrowed for the
    // comparisons and `shareCommon'`, owned units for the version entries), each released once.
    unsafe {
        let mk = |tag: u32, scalar: u64| {
            let o = lean_alloc_ctor(tag, 1, 8);
            lean_ctor_set(o, 0, lean_box(7));
            lean_ctor_set_uint64(o, 8, scalar);
            o
        };
        let (a, b, c) = (mk(1, 42), mk(1, 42), mk(1, 43));
        assert_eq!(lean_sharecommon_eq(a, b), 1);
        assert_eq!(lean_sharecommon_eq(a, c), 0);
        assert_eq!(lean_sharecommon_hash(a), lean_sharecommon_hash(b));
        let pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, a);
        lean_ctor_set(pair, 1, b);
        let shared = lean_sharecommon_quick(pair);
        assert_eq!(
            lean_ctor_get(shared, 0),
            lean_ctor_get(shared, 1),
            "one object"
        );
        lean_dec(shared);
        lean_dec(pair);
        lean_dec(c);
        let text = |o: *mut lean_object| {
            let t = String::from_utf8(lean_string_bytes(o).to_vec()).unwrap();
            lean_dec(o);
            t
        };
        assert_eq!(
            text(lean_get_githash(lean_box(0))),
            slean_base::lean_release::GITHASH
        );
        assert_eq!(text(lean_internal_get_build_type(lean_box(0))), "Release");
        let libuv = slean_base::lean_release::LIBUV as usize;
        assert_eq!(lean_libuv_version(lean_box(0)), lean_box(libuv));
        let openssl = slean_base::lean_release::OPENSSL as usize;
        assert_eq!(lean_openssl_version(lean_box(0)), lean_box(openssl));
        let i = lean_big_int_to_int(-5);
        assert!(!lean_is_scalar(i), "a big integer object");
        lean_dec(i);
    }
}

/// `fun a b => a + 2 * b` on small `Nat`s, as compiled code takes its arguments (owned).
extern "C-unwind" fn add_twice(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object {
    lean_box(lean_unbox(a) + 2 * lean_unbox(b))
}

/// spec 003 FR19: closures applied over the frame: a two-argument closure applied to one argument
/// (a closure with it fixed), then to the other (exact), applied to both at once, and a closure
/// with one fixed argument applied to the rest; a shared closure stays usable.
#[test]
fn closures_apply_over_the_frame() {
    use slean_rt_core::apply::{lean_apply_1, lean_apply_2};
    // SAFETY: a fresh closure of `add_twice` (arity 2), owned by each application (shared ones
    // retained first), its arguments boxed scalars.
    unsafe {
        let f = lean_alloc_closure(add_twice as *mut core::ffi::c_void, 2, 0);
        lean_inc(f);
        let g = lean_apply_1(f, lean_box(1));
        assert!(!lean_is_scalar(g), "a closure with one argument fixed");
        lean_inc(g);
        assert_eq!(lean_apply_1(g, lean_box(10)), lean_box(21));
        assert_eq!(lean_apply_1(g, lean_box(20)), lean_box(41));
        assert_eq!(lean_apply_2(f, lean_box(3), lean_box(4)), lean_box(11));
    }
}

/// spec 003 FR19: the platform, version and limit entries over the frame answer as lean.h's
/// constants; an `errno` or a libuv error decodes to its `IO.Error` kind, with the file name when
/// the kind has one (a null name: none, or the empty name), its details libuv's text; an object's
/// size is its layout's; two references are the same object or not; a panic with a borrowed
/// default returns a new reference to it; and the Windows-only time-zone entries are errors.
#[test]
fn platform_version_and_io_error_entries_answer() {
    use slean_rt_core::init::*;
    use slean_rt_core::object::{
        lean_object_byte_size, lean_object_data_byte_size, lean_panic_fn_borrowed,
        lean_set_panic_messages, lean_st_mk_ref, lean_st_ref_ptr_eq,
    };
    let unit = lean_box(0);
    // SAFETY: the entries' Lean signatures: owned units, scalars and strings, borrowed names,
    // references and defaults, owned results.
    unsafe {
        assert_eq!(
            lean_system_platform_nbits(unit),
            lean_box(usize::BITS as usize)
        );
        assert_eq!(
            lean_system_platform_linux(unit),
            cfg!(target_os = "linux") as u8
        );
        assert_eq!(lean_system_platform_windows(unit), cfg!(windows) as u8);
        assert_eq!(lean_internal_is_multi_thread(unit), 1);
        assert_eq!(lean_internal_is_stage0(unit), 0);
        assert_eq!(lean_version_get_major(unit), lean_box(LEAN_VERSION_MAJOR));
        assert_eq!(lean_version_get_minor(unit), lean_box(LEAN_VERSION_MINOR));
        assert_eq!(lean_version_get_is_release(unit), LEAN_VERSION_IS_RELEASE);
        for (o, want) in [
            (
                lean_version_get_special_desc(unit),
                LEAN_SPECIAL_VERSION_DESC,
            ),
            (lean_system_platform_target(unit), LEAN_PLATFORM_TARGET),
            (lean_manual_get_root(unit), LEAN_MANUAL_ROOT),
        ] {
            assert_eq!(lean_string_bytes(o), want.as_bytes());
            lean_dec(o);
        }
        assert_eq!(lean_internal_get_default_max_heartbeat(), lean_box(0));
        assert_eq!(lean_internal_set_max_heartbeat(7), lean_box(0));
        assert_eq!(lean_internal_set_thread_stack_size(8 << 20), lean_box(0));
        let name = s("f.txt");
        assert_eq!(lean_internal_enable_debug(name), lean_box(0));
        // `IO.Error` kinds (the stand-in constructors' tags, frame_stubs), file names, details
        let kind = |e: *mut lean_object, tag: u8, file: Option<&[u8]>, details: &str| {
            assert_eq!(lean_ptr_tag(e), tag);
            let mut i = 0;
            if let Some(f) = file {
                assert_eq!(lean_string_bytes(lean_ctor_get(e, 0)), f);
                i = 1;
            }
            assert_eq!(lean_string_bytes(lean_ctor_get(e, i)), details.as_bytes());
            lean_dec(e);
        };
        let null = core::ptr::null_mut();
        kind(
            lean_decode_io_error(libc::ENOENT, name),
            20,
            Some(b"f.txt"),
            "No such file or directory",
        );
        kind(
            lean_decode_io_error(libc::ENOENT, null),
            20,
            Some(b""),
            "No such file or directory",
        );
        kind(
            lean_decode_io_error(libc::EINVAL, name),
            19,
            Some(b"f.txt"),
            "Invalid argument",
        );
        kind(
            lean_decode_io_error(libc::EINVAL, null),
            5,
            None,
            "Invalid argument",
        );
        // (libuv's own numbers, which are the system's on Unix)
        let (exists, io) = match cfg!(windows) {
            true => (-4075, -4070),
            false => (-libc::EEXIST, -libc::EIO),
        };
        kind(
            lean_decode_uv_error(exists, name),
            16,
            Some(b"f.txt"),
            "file already exists",
        );
        kind(lean_decode_uv_error(io, name), 2, None, "i/o error");
        // this version's errno texts are the C library's, and its libuv table has no number 8
        #[cfg(target_os = "linux")]
        kind(
            lean_decode_io_error(libc::ENOEXEC, name),
            19,
            Some(b"f.txt"),
            "Exec format error",
        );
        #[cfg(target_os = "linux")]
        kind(
            lean_decode_uv_error(-libc::ENOEXEC, name),
            7,
            None,
            "Unknown system error -8",
        );
        // (macOS has a number for that, and libuv no other there)
        #[cfg(target_os = "macos")]
        let of_no_such_type = -libc::EFTYPE;
        #[cfg(not(target_os = "macos"))]
        let of_no_such_type = -4028;
        kind(
            lean_decode_uv_error(of_no_such_type, name),
            7,
            None,
            "inappropriate file type or format",
        );
        // sizes by layout
        assert_eq!(lean_object_byte_size(name), lean_string_byte_size(name));
        assert_eq!(
            lean_object_data_byte_size(name),
            lean_string_data_byte_size(name)
        );
        let c = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(c, 0, lean_box(1));
        lean_ctor_set(c, 1, lean_box(2));
        assert_eq!(lean_object_byte_size(c), (*c).m_cs_sz as usize);
        let (r1, r2) = (lean_st_mk_ref(lean_box(1)), lean_st_mk_ref(lean_box(1)));
        assert_eq!(lean_st_ref_ptr_eq(r1, r1), 1);
        assert_eq!(lean_st_ref_ptr_eq(r1, r2), 0);
        // a panic (its message not printed) returns the borrowed default with a new reference
        lean_set_panic_messages(false);
        assert_eq!(lean_panic_fn_borrowed(c, s("ignored")), c);
        lean_set_panic_messages(true);
        lean_dec(c);
        for r in [
            lean_get_windows_local_timezone_id_at(0),
            lean_windows_get_next_transition(name, 0, 0),
        ] {
            // (Windows alone has them)
            assert_eq!(lean_io_result_is_ok(r), cfg!(windows));
            lean_dec(r);
        }
        for o in [name, c, r1, r2] {
            lean_dec(o);
        }
    }
}

/// spec 017 FR72: an array that an import left empty until somebody reads it is copied with its elements, by each function that copies
/// objects whatever they are; an empty array that waits for nothing stays empty, and nobody is asked about it.
#[test]
fn an_array_that_waits_is_copied_with_its_elements() {
    use slean_rt_core::sharecommon::lean_sharecommon_quick;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static ASKED: AtomicUsize = AtomicUsize::new(0);
    slean_rt_core::object::set_entries_of(|addr| {
        ASKED.fetch_add(1, Ordering::SeqCst);
        let a = addr as *mut lean_object;
        // SAFETY: the array of `waits`, whose two slots nobody reads before its size says that they're there.
        unsafe {
            for (i, n) in [7, 8].into_iter().enumerate() {
                *lean_array_cptr(a).add(i) = lean_box(n);
            }
            (*lean_to_array(a)).m_size = 2;
        }
    });
    // SAFETY: a fresh array, which is never freed.
    let waits = || unsafe {
        let a = lean_alloc_array(0, 2);
        slean_rt_core::object::lean_mark_persistent(a);
        a
    };
    // SAFETY: each borrows the live object that it's given; the second gives the copy as an `IO` result.
    let shared = |o: *mut lean_object| unsafe { lean_sharecommon_quick(o) };
    let deep = |o: *mut lean_object| unsafe {
        let done = deep_copy(o);
        let c = lean_io_result_get_value(done);
        lean_inc(c);
        lean_dec(done);
        c
    };
    for (i, copy) in [&shared as &dyn Fn(_) -> _, &deep].into_iter().enumerate() {
        // SAFETY: a pair of the two arrays; the copy is owned, and what it was made of is borrowed.
        unsafe {
            let o = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(o, 0, waits());
            lean_ctor_set(o, 1, lean_mk_empty_array());
            let c = copy(o);
            let (its, other) = (lean_ctor_get(c, 0), lean_ctor_get(c, 1));
            assert_eq!((lean_array_size(its), lean_array_size(other)), (2, 0));
            assert_eq!(lean_array_get_core(its, 1), lean_box(8));
            assert_eq!(lean_array_size(lean_ctor_get(o, 0)), 2);
            assert_eq!(ASKED.load(Ordering::SeqCst), i + 1);
            lean_dec(c);
            lean_dec(o);
        }
    }
}

/// spec 043 FR34: whoever hears of an object all of whose fields a function has, whatever it is, hears of each constructor's object that
/// is copied, compared or hashed so, on the thread that does it, before the function goes into the object.
#[test]
fn who_goes_through_an_object_tells_of_it() {
    use slean_rt_core::observe::{Whole, is_told_of, set_whole};
    use slean_rt_core::sharecommon::{
        lean_sharecommon_eq, lean_sharecommon_hash, lean_sharecommon_quick, lean_state_sharecommon,
    };
    use std::cell::RefCell;
    thread_local! {
        static TOLD: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    }
    // (this one's objects have a tag that no other test's have)
    const ITS: u32 = 77;
    // SAFETY: the tag of a live object is readable; the other notes an address.
    unsafe {
        set_whole(Whole {
            is_told: |o| lean_ptr_tag(o) as u32 == ITS,
            read: |o| {
                if lean_ptr_tag(o) as u32 == ITS {
                    TOLD.with(|t| t.borrow_mut().push(o as usize));
                }
            },
        });
    }
    let told = || TOLD.with(RefCell::take);
    // SAFETY: fresh objects, each owned by the next.
    unsafe {
        let of = |tag: u32, held: &[*mut lean_object]| {
            let o = lean_alloc_ctor(tag, held.len() as u32, 0);
            for (i, &x) in held.iter().enumerate() {
                lean_ctor_set(o, i as u32, x);
            }
            o
        };
        let inner = of(ITS, &[lean_box(1)]);
        let outer = of(ITS, &[lean_box(2), inner]);
        let root = of(0, &[lean_box(3), outer]);
        let [inner, outer] = [inner, outer].map(|o| o as usize);
        assert!(is_told_of(outer as *mut lean_object) && !is_told_of(root));
        lean_dec(lean_sharecommon_quick(root));
        let shared = told();
        // (the copies are hashed, and are told of besides)
        assert_eq!(&shared[..2], [outer, inner]);
        lean_dec(deep_copy(root));
        assert_eq!(told(), [outer, inner]);
        lean_sharecommon_hash(outer as *mut lean_object);
        assert_eq!(told(), [outer]);
        lean_sharecommon_hash(root);
        assert_eq!(told(), []);
        let same = of(ITS, &[lean_box(2), lean_box(0)]);
        assert_eq!(lean_sharecommon_eq(same, outer as *mut lean_object), 0);
        assert_eq!(told(), [same as usize, outer]);
        lean_dec(same);

        // the one with a state: its maps find nothing and keep what they were given last
        extern "C-unwind" fn finds(at: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
            // SAFETY: an owned list of pairs, newest first, and an owned key.
            unsafe {
                let mut l = at;
                while !lean_is_scalar(l) && lean_ctor_get(lean_ctor_get(l, 0), 0) != k {
                    l = lean_ctor_get(l, 1);
                }
                let found = if lean_is_scalar(l) {
                    lean_box(0)
                } else {
                    let some = lean_alloc_ctor(1, 1, 0);
                    let v = lean_ctor_get(lean_ctor_get(l, 0), 1);
                    lean_inc(v);
                    lean_ctor_set(some, 0, v);
                    some
                };
                lean_dec(at);
                lean_dec(k);
                found
            }
        }
        extern "C-unwind" fn keeps(
            at: *mut lean_object,
            k: *mut lean_object,
            v: *mut lean_object,
        ) -> *mut lean_object {
            // SAFETY: all owned; a list of pairs.
            unsafe {
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, k);
                lean_ctor_set(pair, 1, v);
                let l = lean_alloc_ctor(1, 2, 0);
                lean_ctor_set(l, 0, pair);
                lean_ctor_set(l, 1, at);
                l
            }
        }
        extern "C-unwind" fn not_in(at: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
            // SAFETY: both owned.
            unsafe {
                lean_dec(at);
                lean_dec(k);
            }
            lean_box(0)
        }
        extern "C-unwind" fn into(at: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
            // SAFETY: owned.
            unsafe { lean_dec(k) };
            at
        }
        let f = |code: usize, arity: u32| lean_alloc_closure(code as *mut _, arity, 0);
        let factory = of(
            0,
            &[
                lean_box(0),
                f(finds as *const () as usize, 2),
                f(keeps as *const () as usize, 3),
                f(not_in as *const () as usize, 2),
                f(into as *const () as usize, 2),
            ],
        );
        lean_inc(root);
        let empty = of(0, &[lean_box(0), lean_box(0)]);
        lean_dec(lean_state_sharecommon(factory, empty, root));
        let mut once = told();
        once.dedup();
        // (an object that waits for what it holds is gone to twice)
        assert_eq!(once, [outer, inner, outer]);
        lean_dec(factory);
        lean_dec(root);
    }
}
