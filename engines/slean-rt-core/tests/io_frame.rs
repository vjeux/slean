//! The file-system and environment entries of `IO` over `#[abi(frame)]` (spec 003 FR19): this
//! binary links slean-rt-core alone and calls the C entries as compiled Lean code does.
#![cfg(feature = "abi")]

use slean_rt_core::io::*;
use slean_rt_core::lean::*;

/// A fresh Lean string of `s`.
fn s(s: &str) -> *mut lean_object {
    slean_rt_core::string::mk_string(s)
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
            lean_box(LEAN_CLOSURE_MAX_ARGS as usize)
        );
        assert_eq!(
            lean_max_small_nat(lean_box(0)),
            lean_box(LEAN_MAX_SMALL_NAT)
        );
        lean_dec(msg);
    }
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

// Lean's `Init` defines the `IO.Error` constructors the runtime builds errors with (`@[export]`):
// this binary has no Lean code, so they are stand-ins, each a constructor of its own tag holding
// the file name (when the kind has one) and the details.
macro_rules! io_error_stubs {
    ($($tag:literal $name:ident),* ; $($ftag:literal $fname:ident),*) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C-unwind" fn $name(_e: u32, d: *mut lean_object) -> *mut lean_object {
                // SAFETY: a fresh constructor taking the owned details.
                unsafe {
                    let o = lean_alloc_ctor($tag, 1, 0);
                    lean_ctor_set(o, 0, d);
                    o
                }
            }
        )*
        $(
            #[unsafe(no_mangle)]
            pub extern "C-unwind" fn $fname(
                f: *mut lean_object,
                _e: u32,
                d: *mut lean_object,
            ) -> *mut lean_object {
                // SAFETY: a fresh constructor taking the owned name and details.
                unsafe {
                    let o = lean_alloc_ctor($ftag, 2, 0);
                    lean_ctor_set(o, 0, f);
                    lean_ctor_set(o, 1, d);
                    o
                }
            }
        )*
    };
}

io_error_stubs!(
    1 lean_mk_io_error_already_exists, 2 lean_mk_io_error_hardware_fault,
    3 lean_mk_io_error_illegal_operation, 4 lean_mk_io_error_inappropriate_type,
    5 lean_mk_io_error_invalid_argument, 6 lean_mk_io_error_no_such_thing,
    7 lean_mk_io_error_other_error, 8 lean_mk_io_error_permission_denied,
    9 lean_mk_io_error_protocol_error, 10 lean_mk_io_error_resource_busy,
    11 lean_mk_io_error_resource_exhausted, 12 lean_mk_io_error_resource_vanished,
    13 lean_mk_io_error_time_expired, 14 lean_mk_io_error_unsatisfied_constraints,
    15 lean_mk_io_error_unsupported_operation;
    16 lean_mk_io_error_already_exists_file, 17 lean_mk_io_error_inappropriate_type_file,
    18 lean_mk_io_error_interrupted, 19 lean_mk_io_error_invalid_argument_file,
    20 lean_mk_io_error_no_file_or_directory, 21 lean_mk_io_error_no_such_thing_file,
    22 lean_mk_io_error_permission_denied_file, 23 lean_mk_io_error_resource_exhausted_file
);

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_mk_io_user_error(s: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh constructor taking the owned message.
    unsafe {
        let o = lean_alloc_ctor(24, 1, 0);
        lean_ctor_set(o, 0, s);
        o
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_io_error_to_string(e: *mut lean_object) -> *mut lean_object {
    // SAFETY: the owned error, released.
    unsafe { lean_dec(e) };
    s("an IO error")
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_stream_of_handle(h: *mut lean_object) -> *mut lean_object {
    h
}

/// The big-integer `Int` of a value outside the scalar range (slean's big numbers, another crate's):
/// no time here needs one.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_big_int64_to_int(n: i64) -> *mut lean_object {
    panic!("no big Int expected here: {n}")
}

/// The big-number `Nat` of a value outside the scalar range (slean's big numbers, another crate's):
/// no clock or count here needs one.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_big_uint64_to_nat(n: u64) -> *mut lean_object {
    panic!("no big Nat expected here: {n}")
}

/// A big-number `Nat` as a `UInt64` (another crate's): none is made here.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_uint64_of_big_nat(_: *mut lean_object) -> u64 {
    panic!("no big Nat expected here")
}
