//! spec 010 FR49: a process's descriptor table is sized while it has one thread.
#![cfg(target_os = "linux")]

use slean_rt_core::startup::{RESERVED_FDS, reserve_fd_table};

/// The process's descriptor table size (`FDSize` in /proc/self/status: the descriptors its table
/// holds, not the open ones).
fn fd_table_size() -> usize {
    let status = std::fs::read_to_string("/proc/self/status").expect("/proc/self/status");
    status
        .lines()
        .find_map(|l| l.strip_prefix("FDSize:"))
        .expect("an FDSize line")
        .trim()
        .parse()
        .expect("a number")
}

/// spec 010 FR49: after `reserve_fd_table`, the table holds 1024 descriptors, so a process opening
/// its 65th after its threads started finds the table already large enough.
#[test]
fn the_descriptor_table_is_sized_before_threads_start() {
    reserve_fd_table();
    let size = fd_table_size();
    assert!(size >= RESERVED_FDS as usize, "FDSize {size}");
}
