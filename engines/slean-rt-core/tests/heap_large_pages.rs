//! spec 010 FR130: where a part of a large page goes back to the system, the large page is split first: once, until all of it goes back. This binary's own `madvise` notes what the
//! system is told.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(target_os = "linux", not(feature = "memcheck")))]

use slean_rt_core::alloc::{alloc_small, collect_all_free, free_small};
use slean_rt_core::lean::lean_object;
use std::cell::RefCell;

const SEG: usize = 4 << 20;
const LARGE: usize = 2 << 20;
/// A page of the heap's.
const PAGE: usize = 64 << 10;

thread_local! {
    /// What the calling thread has told the system, each time of which addresses: that they may go (`true`), or that they have gone.
    static TOLD: RefCell<Vec<(bool, std::ops::Range<usize>)>> = const { RefCell::new(Vec::new()) };
}

/// The C library's, for this program.
#[unsafe(no_mangle)]
unsafe extern "C" fn madvise(at: *mut libc::c_void, len: usize, how: i32) -> i32 {
    if matches!(how, libc::MADV_FREE | libc::MADV_DONTNEED) {
        let range = at as usize..at as usize + len;
        // (a thread that ends has none any more)
        let _ = TOLD.try_with(|told| told.borrow_mut().push((how == libc::MADV_FREE, range)));
    }
    // SAFETY: the caller's contract, which is the system's.
    unsafe { libc::syscall(libc::SYS_madvise, at, len, how) as i32 }
}

/// Blocks of 1 KiB that are in use.
struct Blocks(Vec<usize>);

impl Blocks {
    /// As many blocks as fill `bytes`, written.
    fn new(bytes: usize) -> Blocks {
        let one = || {
            // SAFETY: a fresh block of 1 KiB.
            unsafe {
                let p = alloc_small(1024) as *mut u8;
                p.write_bytes(1, 1024);
                p as usize
            }
        };
        Blocks((0..bytes / 1024).map(|_| one()).collect())
    }

    /// Frees those for which `which` says so.
    fn free(&mut self, which: impl Fn(usize) -> bool) {
        for p in self.0.extract_if(.., |p| which(*p)) {
            // SAFETY: freed once, on the thread that has it.
            unsafe { free_small(p as *mut lean_object) };
        }
    }
}

/// What the system was told as all that's free went back.
fn told() -> Vec<(bool, std::ops::Range<usize>)> {
    TOLD.with(|told| told.borrow_mut().clear());
    collect_all_free();
    TOLD.with(|told| told.take())
}

/// spec 010 FR130: a large page with something in use gives the system parts of it, page after page. Before the first one it's split, by one page of the system's that goes back with that part,
/// and not again for those that follow; once it has gone back whole, it's a large one again, and is split the next time. One that goes back whole is never split. (Red on `main` of Jan 1, 2027: none
/// was split, and the machine had no more memory for what went back.)
#[test]
fn a_large_page_is_split_once_before_a_part_of_it_goes_back() {
    let mut blocks = Blocks::new(40 << 20);
    // (two large pages that the blocks fill: each is the second one of its segment, where no header is)
    let mut of = std::collections::HashMap::<usize, usize>::new();
    blocks
        .0
        .iter()
        .for_each(|p| *of.entry(p / LARGE).or_default() += 1);
    let full = of
        .iter()
        .filter(|(large, n)| **large * LARGE % SEG != 0 && **n == LARGE / 1024);
    let larges: Vec<usize> = full.map(|(large, _)| large * LARGE).collect();
    let [large, other] = [larges[0], larges[1]];
    let is_in = |from: usize, len: usize| move |p: usize| (from..from + len).contains(&p);
    told();
    let of_large = |told: Vec<(bool, std::ops::Range<usize>)>, large: usize| {
        let its = told
            .into_iter()
            .filter(|(_, r)| r.start < large + LARGE && large < r.end);
        its.collect::<Vec<_>>()
    };

    // one page of the heap's, with what's split before it
    blocks.free(is_in(large, PAGE));
    let first = of_large(told(), large);
    let system = slean_os::page_size();
    let went = (false, large..large + PAGE);
    assert_eq!(
        first,
        [(true, large..large + system), went],
        "split, and a part of it goes"
    );
    // three more, in two parts: it is split
    blocks.free(is_in(large + 2 * PAGE, 2 * PAGE));
    blocks.free(is_in(large + 6 * PAGE, PAGE));
    let next = of_large(told(), large);
    assert!(
        next.len() == 2 && next.iter().all(|(may_go, _)| !may_go),
        "{next:x?}"
    );
    // all of another one at once: that's never split, as all of it goes
    blocks.free(is_in(other, LARGE));
    assert_eq!(of_large(told(), other), [(false, other..other + LARGE)]);
    // the rest of the first one: all of it is free then, and goes as one
    blocks.free(is_in(large, LARGE));
    let rest = of_large(told(), large);
    assert_eq!(rest, [(false, large..large + LARGE)], "all of it");

    // They're large pages again once somebody writes there, and split the next time. (The heap takes which of its free pages it likes: so there are blocks enough for all of them.)
    let mut again = Blocks::new(10 * LARGE);
    for large in [large, other] {
        let has = (again.0.iter())
            .filter(|p| is_in(large, LARGE)(**p))
            .count();
        assert_eq!(has, LARGE / 1024, "the heap takes its own pages first");
        again.free(is_in(large, PAGE));
        let told = of_large(told(), large);
        let may_go: Vec<bool> = told.iter().map(|(may_go, _)| *may_go).collect();
        assert_eq!(may_go, [true, false], "{told:x?}");
    }
}
