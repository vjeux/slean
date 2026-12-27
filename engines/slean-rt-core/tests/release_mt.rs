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

/// spec 010 FR29: whatever the objects of a constructor that dies are, each gives one reference back, and those that nobody else holds die
/// with it: numbers, persistent ones, and those of one thread or of several that somebody else holds, too, or nobody, in each order of up to
/// four.
#[test]
fn a_dead_constructor_releases_each_of_its_objects_once() {
    use slean_rt_core::alloc::heap_stats;
    let live = || {
        let mine = heap_stats().heaps.into_iter().find(|h| h.mine);
        mine.map_or(0, |h| h.usage.live)
    };
    const KINDS: usize = 6;
    // SAFETY: objects built and owned here, each reference released once.
    unsafe {
        lean_dec(ctor(&[]));
        for fields in 0..=4 {
            for mut mix in 0..KINDS.pow(fields) {
                let before = live();
                // those that are there afterwards, with their counts then
                let mut stay = Vec::new();
                let mut any = || {
                    let kind = mix % KINDS;
                    mix /= KINDS;
                    if kind == 0 {
                        return lean_box(7);
                    }
                    let o = ctor(&[lean_box(8)]);
                    match kind {
                        1 => lean_mark_persistent(o),
                        2 | 3 => {}
                        _ => lean_mark_mt(o),
                    }
                    match kind {
                        1 => stay.push((o, 0)),
                        2 | 4 => {
                            lean_inc(o);
                            stay.push((o, if kind == 2 { 1 } else { -1 }));
                        }
                        _ => {}
                    }
                    o
                };
                let of: Vec<_> = (0..fields).map(|_| any()).collect();
                lean_dec(ctor(&of));
                let counts = stay.iter().map(|&(o, _)| lean_internal_get_rc(o));
                assert!(counts.eq(stay.iter().map(|&(_, count)| count)), "{of:?}");
                assert_eq!(live(), before + 16 * stay.len(), "{stay:?} of {of:?}");
                stay.into_iter().for_each(|(o, _)| lean_dec(o));
            }
        }
    }
}
