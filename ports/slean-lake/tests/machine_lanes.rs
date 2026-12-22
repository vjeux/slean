//! spec 031 FR104: the slean `lake build`s running on one machine share its lanes. The module is
//! included on its own (std only); two builds are two registrations in one directory, as two
//! processes would be (a lock file's lock belongs to the open file, not the process).

#[allow(dead_code)]
#[path = "../src/build/machine_lanes.rs"]
mod machine_lanes;

use machine_lanes::{MachineLanes, Memory};
use std::path::PathBuf;
use std::time::Duration;

/// A directory of the test's own, empty.
fn dir(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("slean-lanes-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

/// A module is expected to need 1 GiB, and 2 GiB stay free.
const NEEDS: u64 = 1 << 30;
const FREE: u64 = 2 << 30;

fn memory(left: fn() -> Option<u64>) -> Memory {
    Memory {
        left,
        expected: || NEEDS,
        margin: || FREE,
    }
}

fn plenty() -> Memory {
    memory(|| Some(1 << 50))
}

/// Room for one lane past the margin and for half of another.
fn scarce() -> Memory {
    memory(|| Some(NEEDS + FREE + NEEDS / 2))
}

/// Past the time a build's count of the registered builds stays fresh.
fn recount() {
    std::thread::sleep(Duration::from_millis(600));
}

/// spec 031 FR104: one build alone takes every lane (its own and the machine's); a second build
/// registered runs its own lane at once and takes machine lanes as the first frees them, up to its
/// share (half, rounded up), the first likewise; when the second ends, the first takes every lane
/// again.
#[test]
fn concurrent_builds_share_the_machines_lanes() {
    let d = dir("share");
    let a = MachineLanes::open(&d, 8, plenty()).unwrap();
    assert_eq!(a.count_builds(), 1);
    let mut lanes_a: Vec<_> = (0..9).map(|_| a.try_acquire().expect("free")).collect();
    assert!(a.try_acquire().is_none(), "every lane runs");
    assert_eq!(a.held(), 8);

    let b = MachineLanes::open(&d, 8, plenty()).unwrap();
    assert_eq!(b.count_builds(), 2);
    let own_b = b.try_acquire().expect("a build's own lane");
    assert!(
        b.try_acquire().is_none(),
        "the first build holds every lane"
    );
    lanes_a.truncate(3); // its own lane and two machine lanes
    let lanes_b: Vec<_> = (0..4)
        .map(|_| b.try_acquire().expect("its share"))
        .collect();
    assert!(
        b.try_acquire().is_none(),
        "past its share, with two lanes free"
    );
    assert_eq!((a.held(), b.held()), (2, 4));
    recount();
    let more_a: Vec<_> = (0..2)
        .map(|_| a.try_acquire().expect("its share"))
        .collect();
    assert!(a.try_acquire().is_none(), "past its share");

    drop(lanes_b);
    drop(own_b);
    drop(b);
    recount();
    assert_eq!(a.count_builds(), 1);
    let rest_a: Vec<_> = (0..4)
        .map(|_| a.try_acquire().expect("alone again"))
        .collect();
    assert_eq!(a.held(), 8);
    drop((lanes_a, more_a, rest_a));
    assert_eq!(a.held(), 0);
}

/// spec 031 FR104: past its own lane, a build starts a lane only while the memory left, less
/// what its lanes still starting will take, holds what a module is expected to need and the margin; a lane that
/// ends takes what was set aside for it with it.
#[test]
fn a_lane_waits_for_the_memory_its_start_needs() {
    let d = dir("memory");
    let a = MachineLanes::open(&d, 8, scarce()).unwrap();
    let _own = a.try_acquire().expect("a build's own lane needs no memory");
    let first = a.try_acquire().expect("room for one lane");
    assert!(
        a.try_acquire().is_none(),
        "the starting lane's reserve leaves no room"
    );
    drop(first);
    assert!(a.try_acquire().is_some(), "its reserve left with it");
}

/// spec 031 FR104: more builds than registrations run, each counted as one.
#[test]
fn a_build_past_the_registrations_counts_as_one() {
    let d = dir("many");
    let builds: Vec<_> = (0..machine_lanes::MAX_BUILDS + 1)
        .map(|_| MachineLanes::open(&d, 4, plenty()).unwrap())
        .collect();
    assert_eq!(builds[0].count_builds(), machine_lanes::MAX_BUILDS);
    assert_eq!(
        builds[machine_lanes::MAX_BUILDS].count_builds(),
        machine_lanes::MAX_BUILDS + 1
    );
}
