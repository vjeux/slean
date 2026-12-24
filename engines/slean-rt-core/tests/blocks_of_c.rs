//! spec 010 FR92: many large blocks taken with `mi_malloc`. Its own process: it lowers the process's limit.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::alloc::{mi_free, mi_malloc};

const SIZE: usize = 40_000;

/// spec 010 FR92: 4,000 blocks of 40,000 bytes, 160 MB, where the process may have 640 MiB of addresses more than it has: each
/// is its own, 16-aligned, and takes little more than it asked for. (With an address by which `mi_free` tells whose it is, a
/// multiple of 4 MiB, each held as many.)
#[test]
fn large_blocks_of_c_code_take_no_more_addresses_than_they_need() {
    let status = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: u64 = status.split(' ').next().unwrap().parse().unwrap();
    // SAFETY: sets this process's soft limit.
    unsafe {
        let mut l: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_AS, &mut l), 0);
        l.rlim_cur = pages * 4096 + (640 << 20);
        assert_eq!(libc::setrlimit(libc::RLIMIT_AS, &l), 0);
    }
    // SAFETY: each block is written within its size and freed once.
    unsafe {
        let blocks: Vec<usize> = (0..4000_usize)
            .map(|i| {
                let p = mi_malloc(SIZE) as *mut u8;
                assert!(!p.is_null() && (p as usize).is_multiple_of(16));
                p.write_bytes(i as u8, SIZE);
                p as usize
            })
            .collect();
        for (i, &p) in blocks.iter().enumerate() {
            let p = p as *mut u8;
            assert_eq!((*p, *p.add(SIZE - 1)), (i as u8, i as u8));
            mi_free(p.cast());
        }
    }
}
