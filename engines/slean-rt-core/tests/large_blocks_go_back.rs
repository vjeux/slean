//! spec 010 FR125: what a large block had goes back to the system once it's freed. A binary of its own: it measures the whole process, whose C library is set as slean's own is.
//! Not in a `memcheck` build, whose quarantine keeps freed blocks: up to 256 MiB of them.
#![cfg(not(feature = "memcheck"))]

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, RustAlloc, tune_system_heap};
use slean_test_env::in_memory;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

const MIB: usize = 1 << 20;

/// A table of `len` bytes that has got longer from 64 KiB on, twice as long each time.
fn grown(len: usize) -> Vec<u8> {
    let mut table = vec![1; 64 << 10];
    while table.len() < len {
        table.reserve_exact(table.len().min(len - table.len()));
        table.resize(table.capacity(), 1);
    }
    table
}

/// Whether each page of `table` has `byte` at its beginning and its end.
fn has(table: &[u8], byte: u8) -> bool {
    let ends = |page: &[u8]| page.first() == Some(&byte) && page.last() == Some(&byte);
    table.chunks(4096).all(ends)
}

/// spec 010 FR125: tables of 3 to 24 MiB, as the kernel's are, made on four threads, with something small behind each that stays. What the process has of its own is what's live, and nothing once they are freed, on
/// Linux, macOS and Windows alike: of tables made at once, of such that got longer, of such that got shorter, and of cleared ones, which are clear also where others had been. (glibc kept all of up to 32 MiB in its
/// arenas, 4 to 5 GB at the end of a build whose heavy modules come last; macOS 26 went on counting most.)
#[test]
fn what_large_blocks_had_goes_back_when_they_are_freed() {
    tune_system_heap(MMAP_THRESHOLD_KIB);
    let ways: [(&str, fn(usize) -> Vec<u8>); 4] = [
        ("at once", |len| vec![1; len]),
        ("longer and longer", grown),
        ("a third shorter", |len| {
            let mut table = vec![1; len / 2 * 3];
            table.truncate(len);
            table.shrink_to_fit();
            table
        }),
        ("cleared", |len| {
            let mut table = vec![0; len];
            assert!(table.iter().step_by(64).all(|&byte| byte == 0));
            table.fill(1);
            table
        }),
    ];
    let mut small = Vec::new();
    for (what, make) in ways {
        let before = in_memory();
        let tables = |thread: usize| {
            let one = |i: usize| {
                (
                    make((3 + (4 * i + thread) * 7 % 22) * MIB),
                    vec![2; 40 << 10],
                )
            };
            (0..10).map(one).collect::<Vec<_>>()
        };
        let made = std::thread::scope(|s| {
            let threads = [0, 1, 2, 3].map(|thread| s.spawn(move || tables(thread)));
            threads.map(|thread| thread.join().expect("its tables"))
        });
        let (large, its): (Vec<Vec<u8>>, Vec<Vec<u8>>) = made.into_iter().flatten().unzip();
        small.extend(its);
        let live = large.iter().map(Vec::len).sum::<usize>();
        let held = in_memory().saturating_sub(before);
        // (a block that gets shorter keeps all of its memory in wine; Windows itself takes back what's behind its end)
        let most = match cfg!(windows) && what == "a third shorter" {
            true => live / 2 * 3,
            false => live,
        };
        assert!(
            (live..most + 128 * MIB).contains(&held),
            "{what}: {held} bytes for {live}"
        );
        assert!(large.iter().all(|table| has(table, 1)), "{what}");
        drop(large);
        let left = in_memory().saturating_sub(before);
        assert!(left < 40 * MIB, "{what}: {left} of {live} bytes stay");
        println!("{what}: {held} bytes for {live}, and {left} once they were freed");
    }
    assert!(small.iter().all(|block| has(block, 2)));
}
