//! Releasing objects (spec 010 FR1, `lean_dec_ref_cold`): this binary links slean-rt-core alone and
//! builds its objects with the runtime's own allocator.
#![cfg(all(feature = "abi", not(feature = "memcheck")))]

use slean_rt_core::lean::*;

/// A constructor of `fields`.
unsafe fn ctor(fields: &[*mut lean_object]) -> *mut lean_object {
    unsafe {
        let o = lean_alloc_ctor(0, fields.len() as u32, 0);
        for (i, &f) in fields.iter().enumerate() {
            lean_ctor_set(o, i as u32, f);
        }
        o
    }
}

/// spec 010 FR1: a release of a thread-shared object that is not its last leaves it live, its
/// count one closer to zero; its last release frees it and what it alone held (their blocks are
/// the next ones their size class hands out); the release of a persistent object leaves it as it
/// is, as does the last release of a single-threaded one free it.
#[test]
fn a_thread_shared_object_is_freed_by_its_last_release() {
    // SAFETY: objects built and owned here, each reference released once; a freed object's
    // address is compared, never read.
    unsafe {
        let leaf = ctor(&[lean_box(7)]);
        let o = ctor(&[leaf]);
        lean_mark_mt(o);
        assert_eq!(lean_internal_get_rc(o), -1);
        lean_inc(o);
        lean_inc(o);
        lean_dec(o);
        lean_dec_ref_cold(o);
        assert_eq!(lean_internal_get_rc(o), -1, "two releases of three");
        assert_eq!(lean_internal_get_rc(leaf), -1, "its field untouched");
        lean_dec(o);
        let (a, b) = (ctor(&[lean_box(0)]), ctor(&[lean_box(0)]));
        let mut got = [a as usize, b as usize];
        let mut freed = [o as usize, leaf as usize];
        got.sort();
        freed.sort();
        assert_eq!(got, freed, "both blocks handed out again");
        let p = ctor(&[a]);
        lean_mark_persistent(p);
        lean_dec_ref_cold(p);
        assert_eq!(lean_internal_get_rc(p), 0, "persistent stays");
        assert_eq!(lean_internal_get_rc(a), 0);
        lean_dec(b);
        assert_eq!(
            ctor(&[lean_box(0)]),
            b,
            "a single-threaded last release frees"
        );
    }
}
