//! spec 010 FR125: a large block lies on whole huge pages, which are asked for. A binary of its own: `mallopt` sets what holds for all of the process.
#![cfg(all(target_os = "linux", target_env = "gnu", not(feature = "memcheck")))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, RustAlloc, tune_system_heap};
use std::sync::{Mutex, MutexGuard};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

const HUGE_PAGE: usize = 2 << 20;

/// One test at a time: each has large blocks, and one counts the process's memory.
fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(|e| e.into_inner())
}

/// Whether the system was asked for huge pages for the mapping that has `at` (`hg`), or for none (`nh`); `None` if it says nothing.
fn asked_for_huge_pages(at: usize) -> Option<bool> {
    let maps = std::fs::read_to_string("/proc/self/smaps").ok()?;
    let mut has_it = false;
    maps.lines().find_map(|line| {
        if let Some((from, to)) = line
            .split(' ')
            .next()
            .and_then(|range| range.split_once('-'))
            && let (Ok(from), Ok(to)) = (
                usize::from_str_radix(from, 16),
                usize::from_str_radix(to, 16),
            )
        {
            has_it = (from..to).contains(&at);
        }
        let flags = line.strip_prefix("VmFlags:").filter(|_| has_it)?;
        Some(flags.split(' ').any(|flag| flag == "hg"))
    })
}

/// Whether Linux puts a new mapping of whole huge pages where one begins (from 6.7 on).
fn begins_with_a_huge_page() -> bool {
    (1..5).all(|n| {
        let at = slean_os::pages::new(n * HUGE_PAGE).expect("some pages");
        // SAFETY: all that the call above gave, and nobody uses it.
        unsafe { slean_os::pages::free(at, n * HUGE_PAGE) };
        at % HUGE_PAGE == 0
    })
}

/// spec 010 FR125: whoever asks for a block above 2 MiB, for a cleared one, or for one that gets another size, gets it at the beginning of a huge page (but for glibc's own words before it), with huge pages asked for: a
/// page fault brings a whole one then. But not where the block needs only a part of the last one: there it's small ones. One that an arena has is left as it is.
#[test]
fn a_large_block_is_on_huge_pages_where_it_needs_them_whole() {
    let _alone = alone();
    tune_system_heap(MMAP_THRESHOLD_KIB);
    let are_aligned = begins_with_a_huge_page();
    let looks = |what: &str, block: &Vec<u8>| {
        let (at, end) = (
            block.as_ptr().addr(),
            block.as_ptr().addr() + block.capacity(),
        );
        if are_aligned {
            assert!(at % HUGE_PAGE < 64, "{what}: {at:#x}");
        }
        assert_ne!(asked_for_huge_pages(at), Some(false), "{what}");
        let whole_ones_end = end & !(HUGE_PAGE - 1);
        let last = asked_for_huge_pages(whole_ones_end - 1);
        assert_ne!(last, Some(false), "{what}, its last whole huge page");
        assert_ne!(asked_for_huge_pages(end), Some(true), "{what}, its end");
    };
    for size in [HUGE_PAGE + 1, 3 << 20, (4 << 20) - 16, 4 << 20, 33 << 20] {
        looks(&format!("{size} bytes"), &vec![1; size]);
        looks(&format!("{size} cleared bytes"), &vec![0; size]);
        let mut longer = vec![1; size / 4];
        longer.reserve_exact(size - size / 4);
        looks(&format!("{size} bytes, made longer"), &longer);
        longer.reserve_exact(3 * size);
        looks(&format!("{size} bytes, made longer twice"), &longer);
        longer.shrink_to(size);
        looks(&format!("{size} bytes, made shorter"), &longer);
    }
    let small = vec![1_u8; HUGE_PAGE];
    assert_ne!(asked_for_huge_pages(small.as_ptr().addr()), Some(true));
}

/// How many page faults of the process's didn't need the disk.
fn faults() -> i64 {
    // SAFETY: numbers, which `getrusage` writes.
    unsafe {
        let mut usage: libc::rusage = std::mem::zeroed();
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, &mut usage), 0);
        usage.ru_minflt
    }
}

/// spec 010 FR125, FR119: a table that's written to its end takes its length of memory, whatever that is, and one that's half full half of it and no huge page more. And as it gets longer its pages go along, though not all of
/// them are of one size: nothing is copied.
#[test]
fn a_large_block_takes_the_memory_that_it_needs_and_grows_in_place() {
    let _alone = alone();
    tune_system_heap(MMAP_THRESHOLD_KIB);
    const MIB: usize = 1 << 20;
    let little = 256 << 10;
    for mib in [4, 6, 7, 16] {
        let before = slean_test_env::in_memory();
        let whole: Vec<Vec<u8>> = (0..16).map(|_| vec![1; mib * MIB]).collect();
        let held = slean_test_env::in_memory() - before;
        assert!(held < 16 * (mib * MIB + little), "{mib} MiB: {held} bytes");
        drop(whole);
    }
    let mut table = vec![1_u8; 65 * MIB];
    let before = faults();
    table.reserve_exact(65 * MIB);
    let copied = faults() - before;
    assert!(copied < 16, "{copied} page faults as it got longer");
    assert!(table.iter().step_by(4096).all(|&byte| byte == 1));
}
