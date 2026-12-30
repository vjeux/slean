//! The runtime entries Lean v4.37 adds (spec 036 FR3).

use lean_obj::{Int, LString, Nat, Value};
use slean_rt::bits::int_trailing_zeros;
use slean_rt::nat::{big_hash, extended_gcd, trailing_zeros};
use slean_rt::string::{memcmp_compare, memcmp_lt};

#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut std::ffi::c_void) -> *mut std::ffi::c_void {
    1 as *mut std::ffi::c_void
}

/// What sets a process up for Lean's code, which slean's package defines and this binary does not link.
#[unsafe(no_mangle)]
extern "C" fn slean_library_setup() {}

// Lean's `IO.Error` constructors (Lean code, which this binary does not link): an error value the
// tests only tell from success.
type O = *mut std::ffi::c_void;
macro_rules! io_error_stubs {
    ($($two:ident),* ; $($three:ident),*) => {
        $(
            #[unsafe(no_mangle)]
            extern "C" fn $two(_e: u32, _d: O) -> O {
                1 as O
            }
        )*
        $(
            #[unsafe(no_mangle)]
            extern "C" fn $three(_f: O, _e: u32, _d: O) -> O {
                1 as O
            }
        )*
    };
}
io_error_stubs!(
    lean_mk_io_error_already_exists, lean_mk_io_error_hardware_fault,
    lean_mk_io_error_illegal_operation, lean_mk_io_error_inappropriate_type,
    lean_mk_io_error_invalid_argument, lean_mk_io_error_no_such_thing,
    lean_mk_io_error_other_error, lean_mk_io_error_permission_denied,
    lean_mk_io_error_protocol_error, lean_mk_io_error_resource_busy,
    lean_mk_io_error_resource_exhausted, lean_mk_io_error_resource_vanished,
    lean_mk_io_error_time_expired, lean_mk_io_error_unsatisfied_constraints,
    lean_mk_io_error_unsupported_operation;
    lean_mk_io_error_already_exists_file, lean_mk_io_error_inappropriate_type_file,
    lean_mk_io_error_interrupted, lean_mk_io_error_invalid_argument_file,
    lean_mk_io_error_no_file_or_directory, lean_mk_io_error_no_such_thing_file,
    lean_mk_io_error_permission_denied_file, lean_mk_io_error_resource_exhausted_file
);
#[unsafe(no_mangle)]
extern "C" fn lean_mk_io_user_error(_s: O) -> O {
    1 as O
}

// lean.h's `lean_uint64_mix_hash` (slean-hash's, tested against the reference Lean's values).
use slean_base::hash::mix_hash as mix;

/// spec 036 FR3: `lean_nat_big_hash` (v4.37's `Literal.natHash` of a big number) is mpz.cpp's
/// `hash_digits`: a number below 2^64 hashes to itself, a bigger one mixes in each higher word.
#[test]
fn nat_hash_depends_on_every_word() {
    assert_eq!(big_hash(&Nat::small(0)), 0);
    assert_eq!(big_hash(&Nat::small(12345)), 12345);
    assert_eq!(big_hash(&Nat::from_limbs(&[5, 1])), mix(5, 1));
    assert_eq!(big_hash(&Nat::from_limbs(&[5, 1, 7])), mix(mix(5, 1), 7));
    // v4.36's `n % 2^64` gave every multiple of 2^64 the same hash; these differ
    assert_ne!(
        big_hash(&Nat::from_limbs(&[0, 1])),
        big_hash(&Nat::from_limbs(&[0, 2]))
    );
}

/// spec 036 FR3: `lean_nat_trailing_zeros` and `lean_int_trailing_zeros` count a number's (an
/// integer's magnitude's) trailing zero bits, 0 for 0.
#[test]
fn trailing_zeros_of_naturals_and_integers() {
    let tz = |n: Nat| trailing_zeros(&n).to_small();
    assert_eq!(tz(Nat::small(0)), Some(0));
    assert_eq!(tz(Nat::small(12)), Some(2));
    assert_eq!(tz(Nat::from_limbs(&[0, 1 << 36])), Some(100));
    let itz = |i: Int| int_trailing_zeros(&i).to_small();
    assert_eq!(itz(Int::from_parts(false, &[])), Some(0));
    assert_eq!(itz(Int::from_parts(true, &[12])), Some(2));
    assert_eq!(itz(Int::from_parts(true, &[0, 1 << 6])), Some(70));
}

/// `extendedGcd a b`'s three fields, as (gcd, coeffA, coeffB) with the coefficients in i128.
fn xgcd(a: &Nat, b: &Nat) -> (Nat, Int, Int) {
    let r = extended_gcd(a, b);
    let c = r.ctor().expect("an ExtendedGcdResult");
    (
        Nat::cast_ref(c.field(0)).clone(),
        Int::cast_ref(c.field(1)).clone(),
        Int::cast_ref(c.field(2)).clone(),
    )
}

fn small3(r: (Nat, Int, Int)) -> (usize, i64, i64) {
    (
        r.0.to_small().expect("a small gcd"),
        r.1.to_small().expect("a small coefficient"),
        r.2.to_small().expect("a small coefficient"),
    )
}

/// spec 036 FR3: `lean_nat_extended_gcd` is `Nat.extendedGcd`: the docstring's examples, the zero
/// and equal inputs (which Lean's runtime leaves to the Lean implementation), and big inputs whose
/// coefficients satisfy Bézout's identity within GMP's bounds (`mpz_gcdext`'s result there).
#[test]
fn extended_gcd_is_lean_s_and_gmp_s() {
    let n = Nat::small;
    assert_eq!(small3(xgcd(&n(240), &n(46))), (2, -9, 47));
    assert_eq!(small3(xgcd(&n(0), &n(19))), (19, 0, 1));
    assert_eq!(small3(xgcd(&n(19), &n(0))), (19, 1, 0));
    assert_eq!(small3(xgcd(&n(0), &n(0))), (0, 0, 1));
    assert_eq!(small3(xgcd(&n(12), &n(12))), (12, 1, 0));
    // a big and a small input: a = 2^64 + 13, b = 2^40 + 7 (the products below fit in i128)
    let a = Nat::from_limbs(&[13, 1]);
    let b = Nat::small((1 << 40) + 7);
    let (g, s, t) = xgcd(&a, &b);
    let big = |x: &Int| -> i128 {
        match x.parts() {
            Some((neg, m)) => {
                let v = m
                    .iter()
                    .rev()
                    .fold(0i128, |acc, &w| (acc << 64) | w as i128);
                if neg { -v } else { v }
            }
            None => x.to_small().unwrap() as i128,
        }
    };
    let nat128 = |x: &Nat| -> i128 {
        match x.limbs() {
            Some(m) => m
                .iter()
                .rev()
                .fold(0i128, |acc, &w| (acc << 64) | w as i128),
            None => x.to_small().unwrap() as i128,
        }
    };
    let (a, b, g) = (nat128(&a), nat128(&b), nat128(&g));
    let (s, t) = (big(&s), big(&t));
    assert_eq!(a.checked_mul(s).unwrap() + b.checked_mul(t).unwrap(), g);
    assert_eq!(a % g, 0);
    assert_eq!(b % g, 0);
    assert!(2 * g * s.abs() <= b && 2 * g * t.abs() <= a, "GMP's bounds");
}

/// spec 036 FR3: `lean_string_memcmp_lt` and `lean_string_memcmp_compare` order byte ranges as
/// `memcmp` (`Ordering`: lt 0, eq 1, gt 2).
#[test]
fn memcmp_orders_byte_ranges() {
    let s = LString::new("abcdef");
    let t = LString::new("xxabdz");
    let n = Nat::small;
    // "abc" vs "abd"
    assert!(memcmp_lt(&s, &t, &n(0), &n(2), &n(3)));
    assert_eq!(memcmp_compare(&s, &t, &n(0), &n(2), &n(3)), 0);
    // "ab" vs "ab"
    assert!(!memcmp_lt(&s, &t, &n(0), &n(2), &n(2)));
    assert_eq!(memcmp_compare(&s, &t, &n(0), &n(2), &n(2)), 1);
    // "f" vs "d"
    assert_eq!(memcmp_compare(&s, &t, &n(5), &n(4), &n(1)), 2);
}

/// spec 036 FR3: lean.h's v4.37 `lean_uint32_mix_hash` (`mixHash32`, the `Expr` data hash of v4.37)
/// equals slean-term's, which re-encodes v4.37.0-rc2's own oleans byte for byte.
#[test]
fn uint32_mix_hash_is_v4_37_s() {
    let mut x: u32 = 0x9e37_79b9;
    for i in 0..10_000u32 {
        x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let (h, k) = (x, x.rotate_left(i % 32) ^ i);
        assert_eq!(
            slean_rt_core::lean::lean_uint32_mix_hash(h, k),
            slean_term::hash::lean_uint32_mix_hash(h, k)
        );
    }
}

/// spec 036 FR3: `lean_runtime_deep_copy` (`Runtime.deepCopy`) copies a graph with its sharing,
/// and refuses references and unevaluated thunks.
#[test]
fn deep_copy_keeps_sharing_and_refuses_refs() {
    use slean_rt_core::lean::*;
    unsafe {
        let s = slean_rt_core::lean::mk_string("shared");
        let arr = lean_alloc_array(0, 4);
        let pair = lean_alloc_ctor(0, 2, 8);
        lean_inc(s);
        lean_ctor_set(pair, 0, s);
        lean_ctor_set(pair, 1, s);
        lean_ctor_set_uint64(pair, 16, 0xfeed);
        let arr = lean_array_push(arr, pair);
        let r = slean_rt_core::io::deep_copy(arr);
        assert!(lean_io_result_is_ok(r));
        let c = lean_io_result_get_value(r);
        assert_ne!(c, arr, "a new object");
        assert_eq!(lean_array_size(c), 1);
        let cp = lean_array_get_core(c, 0);
        assert_ne!(cp, pair);
        assert_eq!(lean_ctor_get_uint64(cp, 16), 0xfeed);
        let (f0, f1) = (lean_ctor_get(cp, 0), lean_ctor_get(cp, 1));
        assert_eq!(f0, f1, "the shared string stays shared");
        assert_ne!(f0, s);
        assert_eq!(slean_rt_core::lean::lean_string_size(f0), 7);
        lean_dec(r);
        lean_dec(arr);
        // a reference: an error, the partial copy released
        let rf = slean_rt_core::object::lean_st_mk_ref(lean_box(0));
        let r = slean_rt_core::io::deep_copy(rf);
        assert!(!lean_io_result_is_ok(r));
        lean_dec(r);
        lean_dec(rf);
    }
}

/// spec 036 FR3: `lean_io_rename_if_new` (`IO.FS.renameIfNew`) renames onto a new name and refuses
/// an existing one, leaving both files.
#[test]
fn rename_if_new_refuses_an_existing_target() {
    use slean_rt_core::lean::*;
    let dir = std::env::temp_dir().join(format!("slean-rename-if-new-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (a, b, c) = (dir.join("a"), dir.join("b"), dir.join("c"));
    std::fs::write(&a, b"a").unwrap();
    std::fs::write(&c, b"c").unwrap();
    let s = |p: &std::path::Path| slean_rt_core::lean::mk_string(p.to_str().unwrap());
    unsafe {
        let (sa, sb, sc) = (s(&a), s(&b), s(&c));
        let r = lean_io_rename_if_new(sa, sb);
        assert!(lean_io_result_is_ok(r), "onto a new name");
        lean_dec(r);
        assert_eq!(std::fs::read(&b).unwrap(), b"a");
        let r = lean_io_rename_if_new(sb, sc);
        assert!(!lean_io_result_is_ok(r), "onto an existing name");
        lean_dec(r);
        assert_eq!(std::fs::read(&b).unwrap(), b"a");
        assert_eq!(std::fs::read(&c).unwrap(), b"c");
        lean_dec(sa);
        lean_dec(sb);
        lean_dec(sc);
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// spec 036 FR3: v4.37's `osGetGroup` takes a `Nat`: one past a group id's range is an error, not
/// another group.
#[test]
fn os_get_group_refuses_an_id_out_of_range() {
    use slean_rt_core::frame::{Borrowed, FromC};
    use slean_rt_core::lean::*;
    // SAFETY: borrowed scalars; the results are owned, read and released.
    unsafe {
        let group = |n: usize| {
            slean_rt_core::uv::system::get_group_of_nat(Borrowed::from_c(lean_box(n))).into_raw()
        };
        let r = group(1usize << 40);
        assert!(!lean_io_result_is_ok(r));
        lean_dec(r);
        let r = group(0);
        assert!(lean_io_result_is_ok(r), "group 0");
        lean_dec(r);
    }
}

/// spec 036 FR3: v4.37's `osGetGroup` borrows its `Nat` (`@& Nat`, uv/system.cpp's `b_obj_arg`;
/// v4.36 took a `UInt64`), through the C entry the module table's `osGetGroup._boxed` calls: a big
/// number keeps its reference count, and is out of range.
#[test]
fn os_get_group_borrows_its_nat() {
    use slean_rt_core::lean::*;
    // SAFETY: `big` is owned here (one extra reference lent to the call, which borrows it); the
    // result is owned, inspected and released.
    unsafe {
        let big = lean_usize_to_nat(usize::MAX);
        assert!(!lean_is_scalar(big));
        let rc = (*big).m_rc;
        let r = slean_rt_core::uv::system::lean_uv_os_get_group(big);
        assert!(!lean_io_result_is_ok(r), "out of range");
        lean_dec(r);
        assert_eq!((*big).m_rc, rc, "the Nat borrowed");
        lean_dec(big);
    }
}

/// spec 036 FR3: v4.37's `getEnv` names: not empty, without `=`.
#[test]
fn env_var_names() {
    assert!(slean_rt_core::io::is_env_var_name(c"PATH"));
    assert!(!slean_rt_core::io::is_env_var_name(c""));
    assert!(!slean_rt_core::io::is_env_var_name(c"A=B"));
    // `getEnv "A=B"` with `A` set to `B=c`: the C library's `getenv` alone answers `c`
    // SAFETY: a variable of this test's own; the results are scalars (`none`).
    unsafe {
        std::env::set_var("SLEAN_V437_A", "B=c");
        for name in ["SLEAN_V437_A=B", ""] {
            let n = slean_rt_core::lean::mk_string(name);
            let r = slean_rt_core::io::lean_io_getenv(n);
            assert_eq!(r, slean_rt_core::lean::lean_box(0), "{name:?}");
            slean_rt_core::lean::lean_dec(n);
        }
    }
}

/// `IO.Process.SpawnArgs` with the standard streams inherited: `cmd args`, in `cwd` if given.
unsafe fn spawn_args(
    cmd: &str,
    args: &[&str],
    cwd: Option<&str>,
) -> *mut slean_rt_core::lean::lean_object {
    use slean_rt_core::lean::mk_string;
    use slean_rt_core::lean::*;
    unsafe {
        let stdio = lean_alloc_ctor(0, 0, 3);
        for i in 0..3 {
            lean_ctor_set_uint8(stdio, i, 1); // inherit
        }
        let mut arr = lean_alloc_array(0, args.len());
        for a in args {
            arr = lean_array_push(arr, mk_string(a));
        }
        let cwd = match cwd {
            Some(d) => {
                let o = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(o, 0, mk_string(d));
                o
            }
            None => lean_box(0),
        };
        let a = lean_alloc_ctor(0, 5, 2);
        lean_ctor_set(a, 0, stdio);
        lean_ctor_set(a, 1, mk_string(cmd));
        lean_ctor_set(a, 2, arr);
        lean_ctor_set(a, 3, cwd);
        lean_ctor_set(a, 4, lean_alloc_array(0, 0));
        lean_ctor_set_uint8(a, 5 * 8, 1); // inheritEnv
        lean_ctor_set_uint8(a, 5 * 8 + 1, 0); // setsid
        a
    }
}

/// spec 036 FR3: under v4.37 (uv/process.cpp) a command that cannot start is `spawn`'s error, and so
/// is a working directory that is not one, or a NUL byte in an argument; v4.36 started a child that
/// exited with 255 after a message. A command that starts is waited for as before.
#[test]
fn spawn_reports_a_command_that_cannot_start() {
    use slean_rt_core::lean::*;
    unsafe {
        let wait = |r: *mut lean_object| -> u32 {
            let child = lean_io_result_get_value(r);
            let w = slean_rt_core::process::lean_io_process_child_wait(lean_box(0), child);
            let code = lean_unbox_uint32(lean_io_result_get_value(w));
            lean_dec(w);
            code
        };
        let r = slean_rt_core::process::lean_io_process_spawn(spawn_args("true", &[], None));
        assert!(lean_io_result_is_ok(r));
        assert_eq!(wait(r), 0);
        lean_dec(r);
        let missing = "/nonexistent/slean-no-such-command";
        let r = slean_rt_core::process::lean_io_process_spawn(spawn_args(missing, &[], None));
        assert!(!lean_io_result_is_ok(r), "the spawn's error");
        lean_dec(r);
        let r = slean_rt_core::process::lean_io_process_spawn(spawn_args(
            "true",
            &[],
            Some("/nonexistent/slean-no-such-dir"),
        ));
        assert!(
            !lean_io_result_is_ok(r),
            "the spawn's error, about the directory"
        );
        lean_dec(r);
        let r = slean_rt_core::process::lean_io_process_spawn(spawn_args("echo", &["a\0b"], None));
        assert!(!lean_io_result_is_ok(r), "a NUL byte refused");
        lean_dec(r);
    }
}

/// spec 036 FR3: v4.37's `lean_task_prio_of_nat`: a priority past `UINT_MAX - 1` (`UINT_MAX` is
/// reserved for synchronous tasks), boxed or big, is `UINT_MAX - 1`; v4.36 unboxed it.
#[test]
fn task_priorities_above_the_maximum_are_the_maximum() {
    use slean_rt_core::lean::*;
    unsafe {
        assert_eq!(lean_task_prio_of_nat(lean_box(8)), 8);
        assert_eq!(
            lean_task_prio_of_nat(lean_box(u32::MAX as usize)),
            u32::MAX - 1
        );
        assert_eq!(lean_task_prio_of_nat(lean_box(1 << 40)), u32::MAX - 1);
        let big = slean_rt_core::nat::lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        assert_eq!(
            lean_task_prio_of_nat(big),
            u32::MAX - 1,
            "a big priority, released"
        );
    }
}

/// A thunk's code: allocates ten objects (ten heartbeats), returns a string.
unsafe extern "C" fn allocating_thunk_fn(
    _unit: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    use slean_rt_core::lean::*;
    unsafe {
        for _ in 0..10 {
            let o = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(o, 0, lean_box(0));
            lean_dec(o);
        }
        slean_rt_core::lean::mk_string("forced")
    }
}

/// spec 036 FR3: v4.37 (its PR #15890) charges a shared thunk's evaluation to no thread's heartbeats
/// (which thread forces it first depends on scheduling); an unshared one's still counts, and so
/// did every one's under v4.36.
#[test]
fn forcing_a_shared_thunk_costs_no_heartbeats() {
    use slean_rt_core::lean::*;
    unsafe {
        let mk = || {
            let c = lean_alloc_closure(allocating_thunk_fn as *mut core::ffi::c_void, 1, 0);
            lean_mk_thunk(c)
        };
        let force = |t: *mut lean_object| -> u64 {
            let before = slean_rt_core::alloc::get_num_heartbeats();
            let v = lean_thunk_get(t);
            assert_eq!(slean_rt_core::lean::lean_string_size(v), 7);
            slean_rt_core::alloc::get_num_heartbeats() - before
        };
        let unshared = mk();
        assert!(
            force(unshared) >= 10,
            "an unshared thunk's evaluation counts"
        );
        lean_dec(unshared);
        let shared = mk();
        lean_mark_mt(shared);
        let hb = force(shared);
        assert_eq!(hb, 0, "a shared thunk's does not");
        lean_dec(shared);
        // the value of a thunk no other thread can reach stays single-threaded
        let own = mk();
        assert!((*lean_thunk_get(own)).m_rc > 0, "an unshared thunk's value");
        lean_dec(own);
        let shared = mk();
        lean_mark_mt(shared);
        assert!((*lean_thunk_get(shared)).m_rc < 0, "a shared thunk's value");
        lean_dec(shared);
    }
}

/// The runtime (its event loop) and a task manager (promises), once for the test process.
fn init_runtime_and_tasks() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager();
    });
}

/// spec 036 FR3: v4.37's `Socket.close` closes the handle now. A pending accept fails with
/// `ECANCELED`; every later operation fails (`EBADF`), and closing again does nothing.
#[test]
fn tcp_close_cancels_pending_operations_and_fails_later_ones() {
    use slean_rt_core::lean::*;
    use slean_rt_core::uv::tcp::*;
    // (the allocator has one, too)
    use slean_rt_core::uv::tcp::close;
    init_runtime_and_tasks();
    unsafe {
        let ok = |r: *mut lean_object| -> *mut lean_object {
            assert!(lean_io_result_is_ok(r), "an IO error");
            let v = lean_io_result_get_value(r);
            lean_inc(v);
            lean_dec(r);
            v
        };
        let fails = |r: *mut lean_object| {
            assert!(!lean_io_result_is_ok(r), "no IO error");
            lean_dec(r);
        };
        let sock = ok(lean_uv_tcp_new());
        // listening on an unbound socket binds it to an ephemeral port
        lean_dec(ok(lean_uv_tcp_listen(sock, 1)));
        let accept = ok(lean_uv_tcp_accept(sock));
        let result = slean_rt_core::task::lean_io_promise_result_opt(accept);
        assert_ne!(
            slean_rt_core::task::lean_io_get_task_state_core(result),
            LEAN_TASK_STATE_FINISHED,
            "the accept is pending"
        );
        lean_dec(ok(close(sock)));
        // `some (.error ECANCELED)`
        let v = lean_task_get(result);
        assert_eq!(lean_obj_tag(v), 1, "resolved");
        assert_eq!(lean_obj_tag(lean_ctor_get(v, 0)), 0, "with an error");
        lean_dec(result);
        lean_dec(accept);
        fails(lean_uv_tcp_getsockname(sock));
        fails(lean_uv_tcp_nodelay(sock));
        fails(lean_uv_tcp_listen(sock, 1));
        fails(lean_uv_tcp_accept(sock));
        fails(lean_uv_tcp_recv(sock, 16));
        fails(lean_uv_tcp_wait_readable(sock));
        fails(lean_uv_tcp_shutdown(sock));
        lean_dec(ok(close(sock)));
        lean_dec(sock);
    }
}

/// `IO.FS.Stream.ofHandle` (Lean code the runtime's initialization calls): these tests never use
/// the standard streams, so the handle stands in for its stream.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_stream_of_handle(
    h: *mut slean_rt_core::lean::lean_object,
) -> *mut slean_rt_core::lean::lean_object {
    h
}

/// spec 036 FR3: v4.37 (uv/buffer.h) refuses a receive buffer of 4 GiB or more, as it does an empty
/// one, before allocating anything.
#[test]
fn receive_buffers_of_4_gib_or_more_are_refused() {
    use slean_rt_core::lean::*;
    use slean_rt_core::uv::tcp::*;
    init_runtime_and_tasks();
    unsafe {
        let r = lean_uv_tcp_new();
        let sock = lean_io_result_get_value(r);
        lean_inc(sock);
        lean_dec(r);
        let e = lean_uv_tcp_recv(sock, 0);
        assert!(!lean_io_result_is_ok(e), "an empty buffer");
        lean_dec(e);
        let e = lean_uv_tcp_recv(sock, 1 << 33);
        assert!(!lean_io_result_is_ok(e), "an 8 GiB buffer");
        lean_dec(e);
        lean_dec(sock);
    }
}

/// spec 036 FR3: v4.37 (uv/system.cpp) refuses a process id past `pid_t`'s range and a priority past
/// `int`'s, where v4.36 truncated the id to another process's.
#[test]
fn priorities_refuse_ids_and_values_out_of_range() {
    use slean_rt_core::lean::*;
    use slean_rt_core::uv::system::*;
    unsafe {
        let r = lean_uv_os_getpriority(0);
        assert!(lean_io_result_is_ok(r), "this process's priority");
        lean_dec(r);
        let r = lean_uv_os_setpriority(0, 1 << 40);
        assert!(!lean_io_result_is_ok(r), "a priority out of range");
        lean_dec(r);
        let r = lean_uv_os_getpriority(1 << 40);
        assert!(!lean_io_result_is_ok(r), "a process id out of range");
        lean_dec(r);
        let r = lean_uv_os_setpriority(1 << 40, 0);
        assert!(!lean_io_result_is_ok(r));
        lean_dec(r);
    }
}

/// spec 036 FR3: v4.37's `UInt64.mulMod` (lean.h's `lean_uint64_mul_mod`): the product's high half
/// counts, a modulus of 0 wraps, and of 1 gives 0.
#[test]
fn uint64_mul_mod_keeps_the_high_half() {
    use slean_rt_core::lean::lean_uint64_mul_mod as mul_mod;
    assert_eq!(mul_mod(6, 7, 5), 2);
    assert_eq!(mul_mod(u64::MAX, 2, 0), u64::MAX - 1, "wrapped");
    assert_eq!(mul_mod(12345, 678, 1), 0);
    // (2^64 - 1)^2 = 2^128 - 2^65 + 1, and 2^64 = 1 (mod 2^64 - 1), so the product is 1 - 2 + 1 = 0
    assert_eq!(mul_mod(u64::MAX, u64::MAX, u64::MAX), 0);
    // (2^63)^2 = 2^126 = 2^(2*63) mod (2^64 - 1) = 2^(126 - 64) = 2^62
    assert_eq!(mul_mod(1 << 63, 1 << 63, u64::MAX), 1 << 62);
}

/// The C symbols themselves (the runtime's Rust functions have the same names).
mod symbols {
    unsafe extern "C" {
        pub fn lean_nat_hash(a: *mut slean_rt_core::lean::lean_object) -> u64;
        pub fn lean_uint32_mix_hash(h: u32, k: u32) -> u32;
        pub fn lean_uint64_mul_mod(a: u64, b: u64, modulus: u64) -> u64;
    }
}

/// spec 036 FR3: under v4.37 the lean.h inlines behind `Literal.natHash`, `mixHash32` and
/// `UInt64.mulMod` are also C symbols, for code that calls an extern by name, and they agree
/// with the inlines.
#[test]
fn v4_37_inlines_are_exported_as_symbols() {
    use slean_rt_core::lean::*;
    unsafe {
        assert_eq!(symbols::lean_nat_hash(lean_box(12345)), 12345);
        let big = slean_rt_core::nat::lean_cstr_to_nat(c"123456789012345678901234567890".as_ptr());
        assert_eq!(symbols::lean_nat_hash(big), lean_nat_hash(big));
        lean_dec(big);
        assert_eq!(
            symbols::lean_uint32_mix_hash(7, 11),
            lean_uint32_mix_hash(7, 11)
        );
        assert_eq!(
            symbols::lean_uint64_mul_mod(1 << 63, 1 << 63, u64::MAX),
            1 << 62
        );
    }
}

/// spec 036 FR3: the bundled library versions the release reports: libuv 1.53.0 and its OpenSSL
/// (tests/lean/meta/shell_constants.lean asks its `lean`).
#[test]
fn bundled_library_versions_are_the_release_s() {
    use slean_rt_core::lean::*;
    unsafe {
        let ssl = slean_base::lean_release::OPENSSL as usize;
        let uv = 0x013500;
        assert_eq!(
            lean_unbox(slean_rt_core::init::lean_libuv_version(lean_box(0))),
            uv
        );
        assert_eq!(
            lean_unbox(slean_rt_core::init::lean_openssl_version(lean_box(0))),
            ssl
        );
    }
}

/// spec 036 FR3: v4.37's `Child.pid` borrows its child (`@&`; v4.36's declaration passed it owned
/// while the C function, in both versions, borrows it): the child keeps its reference count through
/// the call, and the pid is the started process's.
#[test]
fn child_pid_borrows_its_child() {
    use slean_rt_core::lean::*;
    // SAFETY: the spawn result is owned; the child it holds gets one extra reference for the borrow,
    // released after the checks; the wait's result is owned and released.
    unsafe {
        let r = slean_rt_core::process::lean_io_process_spawn(spawn_args("true", &[], None));
        assert!(lean_io_result_is_ok(r));
        let child = lean_io_result_get_value(r);
        lean_inc(child);
        let rc = (*child).m_rc;
        let pid = slean_rt_core::process::lean_io_process_child_pid(lean_box(0), child);
        assert!(pid > 0);
        assert_eq!((*child).m_rc, rc, "the child borrowed");
        let w = slean_rt_core::process::lean_io_process_child_wait(lean_box(0), child);
        assert!(lean_io_result_is_ok(w));
        lean_dec(w);
        lean_dec(child);
        lean_dec(r);
    }
}
