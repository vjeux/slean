//! What the system says of this process's memory, in a process that does nothing else: the crate's other tests take memory and let it go while it's measured.

/// spec 010 FR78: the machine has memory, some of it is to be had, and what this process takes of its own counts as
/// its own, in memory and in the most that there ever was, while a page is a page.
#[test]
fn the_memory_of_the_machine_and_of_this_process() {
    let m = slean_os::memory();
    assert!(m.total > 256 << 20 && m.available > 0, "{m:?}");
    assert!(m.available <= m.total && m.free <= m.total, "{m:?}");
    let before = slean_os::held(None).expect("this process");
    assert!(
        before.resident > 0 && before.most >= before.resident,
        "{before:?}"
    );
    let taken = std::hint::black_box(vec![1u8; 256 << 20]);
    let with = slean_os::held(Some(std::process::id())).expect("this process by its number");
    let more = |now: u64, then: u64| now.saturating_sub(then) >> 20;
    assert!(more(with.own, before.own) > 200, "{before:?} {with:?}");
    assert!(
        more(with.most, before.resident) > 200,
        "{before:?} {with:?}"
    );
    drop(taken);
    let after = slean_os::held(None).expect("this process");
    // (Linux counts pages for each thread first)
    assert!(more(with.resident, after.most) < 16, "{with:?} {after:?}");
    assert!(slean_os::page_size() >= 4096);
    assert_eq!(slean_os::held(Some(u32::MAX - 1)), None);
}
