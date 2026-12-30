//! spec 010 FR49: a process's descriptor table is sized while it has one thread.
#![cfg(target_os = "linux")]

use slean_rt_core::init::{RESERVED_FDS, reserve_fd_table};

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
/// its 65th after its threads started finds the table already large enough. And spec 031 FR149: one that lets
/// itself have more than a login does can have it larger.
#[test]
fn the_descriptor_table_is_sized_before_threads_start() {
    let sized = |most: i32| {
        reserve_fd_table(most);
        let size = fd_table_size();
        assert!(size >= most as usize, "FDSize {size} of {most}");
    };
    sized(RESERVED_FDS);
    // SAFETY: a plain C struct, filled in and read.
    let limit = unsafe {
        let mut limit: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit), 0);
        limit.rlim_cur = limit.rlim_max.min(1024);
        assert_eq!(libc::setrlimit(libc::RLIMIT_NOFILE, &limit), 0);
        limit
    };
    // (`lake` makes the table at once, and has the limit once it runs modules)
    let is = || {
        // SAFETY: as above.
        let mut now: libc::rlimit = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut now) }, 0);
        now.rlim_cur
    };
    slean_os::while_many_may_be_open(|| {
        assert_eq!(is(), limit.rlim_max.min(65_536));
        if limit.rlim_max >= 4096 {
            sized(4096);
        }
    });
    assert_eq!(is(), limit.rlim_cur);
    assert!(!slean_os::start::needs_its_limit_back());
    slean_os::allow_many_open_files();
    // SAFETY: as above.
    let now = unsafe {
        let mut now: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_NOFILE, &mut now), 0);
        now
    };
    let most = limit.rlim_max.min(65_536);
    assert_eq!((now.rlim_cur, now.rlim_max), (most, limit.rlim_max));
    if limit.rlim_max >= 4096 {
        sized(4096);
    }
}
