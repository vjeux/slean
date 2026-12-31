//! spec 010 FR119: an array that grows takes its pages along. A binary of its own: it reads how much memory the process has had at most.
//! Not in a `memcheck` build, where the old block has to go for the check to see it.
#![cfg(all(feature = "abi", not(feature = "memcheck")))]

use slean_rt_core::alloc::persistent;
use slean_rt_core::lean::*;
use slean_rt_core::making::Of;
use slean_rt_core::object::{lean_array_push, lean_byte_array_push, lean_mark_mt};

/// `a` with `n` more elements, each its own index.
///
/// # Safety
/// `a` is a live array, whose reference this takes over.
unsafe fn pushed(mut a: *mut lean_object, n: usize) -> *mut lean_object {
    // SAFETY: the caller's; the reference goes from push to push.
    unsafe {
        for _ in 0..n {
            a = lean_array_push(a, lean_box(lean_array_size(a)));
        }
    }
    a
}

/// Lets `a` go, once its `n` elements, their own indices, have been looked at.
///
/// # Safety
/// `a` is a live array, whose reference this takes over.
unsafe fn right(a: *mut lean_object, n: usize) {
    // SAFETY: the caller's.
    unsafe {
        assert_eq!(lean_array_size(a), n);
        assert!((0..n).all(|i| lean_array_get_core(a, i) == lean_box(i)));
        lean_dec(a);
    }
}

/// How much memory this process has had at most, in KiB, where the system says so.
fn most() -> Option<usize> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

/// spec 010 FR119: an array of 256 MiB made by pushes is never in memory twice: the process has had its 256 MiB and little more. (With a copy into a new
/// block each time it was 384.) Its elements are the ones that were pushed, at every size on the way.
#[test]
fn an_array_that_grows_is_there_once() {
    const N: usize = 32 << 20;
    // SAFETY: arrays made here, each with one reference.
    unsafe {
        for n in [100, 1_000, 5_000, 70_000, 3_000_000] {
            right(pushed(lean_alloc_array(0, 0), n), n);
        }
        let before = most();
        let a = pushed(lean_alloc_array(0, 0), N);
        if cfg!(target_os = "linux")
            && let (Some(before), Some(after)) = (before, most())
        {
            assert!(after < before + (300 << 10), "{before} -> {after} KiB");
        }
        right(a, N);
    }
}

/// spec 010 FR119, FR53: an array that several threads may have, and one that's marked as linear, are that as they grow; and one that's made for good, on
/// an import's own pages, grows on such.
#[test]
fn an_array_stays_what_it_is_as_it_grows() {
    const N: usize = 1 << 20;
    // SAFETY: arrays made here, each with one reference.
    unsafe {
        let a = lean_alloc_array(0, 0);
        lean_mark_mt(a);
        let a = pushed(a, N);
        assert_eq!(lean_internal_get_rc(a), -1);
        right(a, N);

        let a = pushed(lean_array_mark_linear(lean_alloc_array(0, 0)), N);
        assert!(lean_array_is_marked_linear(a) && lean_is_exclusive(a));
        right(a, N);

        // (some of it before, and the rest meanwhile. It's read-only from then on, spec 003 FR33, and nobody frees it: so somebody else has it, too)
        let a = pushed(lean_alloc_array(0, 0), N / 8);
        let a = persistent(Of::file(0), || {
            let a = pushed(pushed(a, N / 2), N);
            lean_mark_persistent(a);
            a
        });
        right(a, N + N / 2 + N / 8);
    }
}

/// spec 010 FR119: an array that somebody else has too is copied, and stays as it was for him; and so is one of bytes.
#[test]
fn an_array_that_is_shared_stays_where_it_is() {
    const N: usize = 1 << 20;
    // SAFETY: arrays made here; each second reference is let go of by itself.
    unsafe {
        let a = pushed(lean_alloc_array(0, N), N);
        lean_inc(a);
        right(pushed(a, 1), N + 1);
        right(a, N);

        let mut b = lean_alloc_sarray(1, 0, 0);
        for i in 0..8 * N {
            b = lean_byte_array_push(b, i as u8);
        }
        lean_inc(b);
        let more = lean_byte_array_push(b, 7);
        for (o, n) in [(more, 8 * N + 1), (b, 8 * N)] {
            assert_eq!((lean_sarray_size(o), lean_sarray_elem_size(o)), (n, 1));
            let bytes = std::slice::from_raw_parts(lean_sarray_cptr(o), n);
            let mut its = bytes[..8 * N].iter().enumerate();
            assert!(its.all(|(i, b)| *b == i as u8));
            lean_dec(o);
        }
    }
}
