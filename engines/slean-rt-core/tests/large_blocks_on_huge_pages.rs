//! spec 010 FR125: a large block lies on whole huge pages, which are asked for. A binary of its own: `mallopt` sets what holds for all of the process.
#![cfg(all(target_os = "linux", target_env = "gnu", not(feature = "memcheck")))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, RustAlloc, tune_system_heap};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

const HUGE_PAGE: usize = 2 << 20;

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

/// spec 010 FR125: whoever asks for a block above 2 MiB, for a cleared one, or for one that gets longer, gets it at the beginning of a huge page (but for glibc's own words before it), with huge pages asked for: a page
/// fault brings a whole one then. One that an arena has is left as it is.
#[test]
fn a_large_block_is_on_whole_huge_pages() {
    tune_system_heap(MMAP_THRESHOLD_KIB);
    let are_aligned = begins_with_a_huge_page();
    let looks = |what: &str, block: &Vec<u8>| {
        let at = block.as_ptr().addr();
        if are_aligned {
            assert!(at % HUGE_PAGE < 64, "{what}: {at:#x}");
        }
        assert_ne!(asked_for_huge_pages(at), Some(false), "{what}");
        assert_ne!(
            asked_for_huge_pages(at + block.capacity() - 1),
            Some(false),
            "{what}, its last byte"
        );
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
