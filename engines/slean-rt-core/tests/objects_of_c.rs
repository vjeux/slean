//! spec 010 FR92: objects that C code gives back by mimalloc's function, or whose capacity it has made smaller. A binary of its own: it asks what the process's heap has.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::alloc::{MEDIUM_MAX, RustAlloc, heap_stats, mi_free, mi_malloc};
use slean_rt_core::lean::*;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// Of a thread's pages, of those that all threads share, and of the C library's.
const SIZES: [usize; 7] = [
    1000,
    20_000,
    MEDIUM_MAX,
    MEDIUM_MAX + 1,
    100_000,
    2_000_000,
    3_000_000,
];

/// What's in use, of the two kinds of blocks that have segments.
fn live() -> [usize; 2] {
    let all = heap_stats();
    [all.total.live - all.shared.live, all.shared.live]
}

/// What `f` makes is gone after it, each time, and others' blocks beside it are as they were. (The memory checker keeps what's freed for a while, to see who still uses it.)
fn leaves_nothing(what: &str, f: impl Fn()) {
    f();
    let others: Vec<Vec<u8>> = (0..100_u8)
        .flat_map(|i| [900, 60_000, 150_000].map(|n| vec![i; n]))
        .collect();
    let before = live();
    (0..50).for_each(|_| f());
    let after = live();
    let is_as_before = |i: usize| after[i] <= before[i] + 50_000;
    assert!(
        cfg!(feature = "memcheck") || is_as_before(0) && is_as_before(1),
        "{what}: {before:?} became {after:?}"
    );
    for (i, other) in others.iter().enumerate() {
        assert!(other.iter().all(|b| usize::from(*b) == i / 3), "{what}");
    }
}

/// spec 010 FR92: `mi_free` takes an object of any size as `lean_free_object` does, and both take one whose capacity C code has made smaller, as in official Lean, where nobody asks an object how long its block is. (Red first, once with
/// blocks that all threads share: `free(): invalid pointer`. And with a smaller capacity a segmentation fault, or the block was lost: 131 MiB after 1,000.)
#[test]
fn an_object_goes_back_whatever_it_says_of_its_size() {
    for had in SIZES {
        // SAFETY: an object of so many bytes, written to its end and given back once.
        leaves_nothing(&format!("mi_free of {had}"), || unsafe {
            let o = lean_alloc_object(had);
            o.cast::<u8>().write_bytes(3, had);
            mi_free(o.cast());
        });
        // SAFETY: a block, written to its end and given back once, as an array of bytes.
        leaves_nothing(&format!("mi_malloc of {had}"), || unsafe {
            let p = mi_malloc(had);
            p.cast::<u8>().write_bytes(5, had);
            mi_free(p);
        });
        for says in SIZES.iter().copied().filter(|says| *says <= had) {
            let what = format!("{says} of {had}");
            // SAFETY: an array, of which the test says what C code can: that there's less room.
            leaves_nothing(&what, || unsafe {
                let bytes = lean_alloc_sarray(1, 10, had - 32);
                (*lean_to_sarray(bytes)).m_capacity = says - 32;
                lean_dec(bytes);
                let all = lean_alloc_array(0, had / 8 - 4);
                (*lean_to_array(all)).m_capacity = says / 8 - 4;
                lean_dec(all);
            });
            // SAFETY: as above; and then it gets longer than it was, which goes by what it says.
            leaves_nothing(&format!("{what}, and longer again"), || unsafe {
                let mut all = lean_alloc_array(0, had / 8 - 4);
                (*lean_to_array(all)).m_capacity = says / 8 - 4;
                let n = says / 8 + 2;
                for i in 0..n {
                    all = lean_array_push(all, lean_box(i));
                }
                let right = |i: usize| lean_unbox(lean_array_get_core(all, i)) == i;
                assert!(lean_array_size(all) == n && (0..n).all(right), "{what}");
                lean_dec(all);
            });
        }
    }
}
