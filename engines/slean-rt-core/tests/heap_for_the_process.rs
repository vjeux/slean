//! spec 010 FR120: what stays as long as the process lies on pages of its own. (A binary of its own: it counts its threads' heaps.)
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(not(feature = "memcheck"), feature = "abi"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s), and slean-rt-std's C entries those ports call
use slean_init as _;
use slean_rt as _;

use slean_base::mem::{for_the_process, is_apart, is_for_the_process, with_room};
use slean_rt_core::alloc::{
    HeapUse, alloc_small, collect_all_free, free_small, heap_stats, persistent,
};
use slean_rt_core::lean::lean_object;
use slean_rt_core::making::Of;
use std::sync::Once;

/// A file, of which the objects here are.
const FILE: Of = Of::file(0);

/// A process that runs one module after another, each of whose threads has two heaps. (Before that there's one place for all.)
fn begins() {
    use slean_rt_core::session;
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        assert!(!is_apart() && is_for_the_process() && for_the_process(is_for_the_process));
        session::enable();
        // SAFETY: once, before any Lean object is made.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        session::freeze();
        assert!(is_apart() && !is_for_the_process());
    });
}

fn block() -> usize {
    // SAFETY: a fresh block of 64 bytes, written in full.
    unsafe {
        let p = alloc_small(64) as *mut u8;
        p.write_bytes(1, 64);
        p as usize
    }
}

fn free(p: usize) {
    // SAFETY: a block of [`block`]'s, freed once.
    unsafe { free_small(p as *mut lean_object) };
}

/// What the calling thread's heaps hold.
fn mine() -> HeapUse {
    let of_mine = heap_stats().heaps.into_iter().filter(|h| h.mine);
    of_mine.fold(HeapUse::default(), |mut all, h| {
        all.live += h.usage.live;
        all.free_in_pages += h.usage.free_in_pages;
        all
    })
}

/// A thread makes 300,000 blocks, and all but one in 500 go: how many bytes are free then on pages that somebody still needs. `apart`: those that stay were made for the process.
fn left_free(apart: bool) -> usize {
    let work = move || {
        begins();
        let one = |i: usize| match i % 500 {
            0 if apart => (for_the_process(block), true),
            0 => (block(), true),
            _ => (block(), false),
        };
        let all: Vec<_> = (0..300_000).map(one).collect();
        all.iter()
            .filter(|(_, stays)| !stays)
            .for_each(|(p, _)| free(*p));
        collect_all_free();
        let its = mine();
        let stay = all.into_iter().filter(|(_, stays)| *stays);
        assert!(its.live >= 600 * 64, "{} bytes live", its.live);
        stay.for_each(|(p, _)| free(p));
        its.free_in_pages
    };
    slean_base::thread::spawn(work).join().unwrap()
}

#[test]
fn what_stays_keeps_no_page_of_what_goes() {
    let (apart, among) = (left_free(true), left_free(false));
    assert!(
        among > 10 << 20,
        "among the others: {among} bytes free on their pages"
    );
    assert!(
        apart < 1 << 20,
        "on pages of their own: {apart} bytes free on them"
    );
}

/// Whatever a thread is in the middle of, what it makes afterwards comes from where it came before; also once `for_the_process` ended by a panic.
#[test]
fn a_thread_goes_back_to_what_it_did() {
    let work = || {
        begins();
        let before = || (0..100).map(|_| block()).collect::<Vec<_>>();
        let page = |p: &usize| p >> 16;
        let pages = |these: &[usize]| {
            these
                .iter()
                .map(page)
                .collect::<std::collections::BTreeSet<_>>()
        };
        let first = before();
        let stays = for_the_process(|| {
            assert!(is_for_the_process());
            let outer = before();
            // (one in another changes nothing, nor does its end)
            let inner = for_the_process(before);
            assert!(is_for_the_process());
            [outer, inner, before()].concat()
        });
        assert!(!is_for_the_process());
        let broke = std::panic::catch_unwind(|| for_the_process(|| panic!("on purpose")));
        assert!(broke.is_err() && !is_for_the_process());
        // Lean's objects that never go are neither one's nor the other's
        let kept = persistent(FILE, || for_the_process(before));
        let kept_too = for_the_process(|| persistent(FILE, before));
        let again = before();
        let (first_s, stays_s) = (pages(&first), pages(&stays));
        assert!(first_s.is_disjoint(&stays_s));
        assert!(pages(&again).is_disjoint(&stays_s));
        assert!(
            !pages(&again).is_disjoint(&first_s),
            "the same page goes on"
        );
        for these in [&kept, &kept_too] {
            assert!(pages(these).is_disjoint(&first_s) && pages(these).is_disjoint(&stays_s));
        }
        [first, stays, again].concat().into_iter().for_each(free);
    };
    slean_base::thread::spawn(work).join().unwrap();
}

/// A thread's end leaves each heap to one of the same kind: what the next thread makes for itself doesn't come to lie among what stays.
#[test]
fn the_next_thread_takes_each_for_what_it_was() {
    let of = |f: fn() -> (usize, usize)| slean_base::thread::spawn(f).join().unwrap();
    let segment = |p: usize| p >> 22;
    let both = || {
        begins();
        (block(), for_the_process(block))
    };
    let (first, stays) = of(both);
    for _ in 0..20 {
        let (one, one_that_stays) = of(both);
        assert!(segment(one) != segment(stays), "what goes among what stays");
        assert!(
            segment(one_that_stays) != segment(first),
            "what stays among what goes"
        );
        free(one);
        free(one_that_stays);
    }
    free(first);
    free(stays);
}

/// A table that's emptied and used again grows for the process, whoever's work it grows in, and no other block does.
#[test]
fn a_table_grows_on_pages_of_its_own() {
    let work = || {
        begins();
        let mut table: Vec<u64> = Vec::new();
        for i in 0..1000 {
            let was = table.capacity();
            with_room(&mut table).push(i);
            assert!(!is_for_the_process());
            assert!(
                was == table.capacity() || was as u64 == i,
                "it grows as `Vec` does"
            );
        }
        assert_eq!(table, (0..1000).collect::<Vec<_>>());
        let mut map = slean_base::hash::table::FxHashMap::default();
        for i in 0..1000u64 {
            assert_eq!(with_room(&mut map).insert(i % 600, i), i.checked_sub(600));
        }
        assert_eq!(map.len(), 600);
    };
    slean_base::thread::spawn(work).join().unwrap();
}

/// What a thread hands to others while it's there is made there, too, whoever does it; and what they do besides isn't.
#[test]
fn what_goes_to_other_threads_is_for_the_same() {
    begins();
    let who = || slean_base::desks::each(1000, |_| is_for_the_process());
    assert!(for_the_process(who).into_iter().all(|is| is));
    assert!(who().into_iter().all(|is| !is));
    let later = for_the_process(|| {
        slean_base::desks::later(slean_base::desks::Kind::default(), is_for_the_process)
    });
    assert_eq!((later.try_get(), is_for_the_process()), (Some(true), false));
}

/// What the process's own command makes stays, and another session's run is a module's: also where one begins in the middle of the other.
#[test]
fn the_process_s_own_command_is_there() {
    use slean_rt_core::session::{Session, bind};
    begins();
    let (own, module) = (Session::new(), Session::new());
    own.set_pass_through_exit();
    let of = |s: &std::sync::Arc<Session>| s.run(is_for_the_process).unwrap();
    assert_eq!(
        (of(&own), of(&module), is_for_the_process()),
        (true, false, false)
    );
    own.run(|| {
        assert!(!of(&module) && is_for_the_process());
        let bound = bind(module.clone());
        assert!(!is_for_the_process() && for_the_process(is_for_the_process));
        drop(bound);
        assert!(is_for_the_process());
    })
    .unwrap();
}
