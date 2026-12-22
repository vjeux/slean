//! spec 010 FR56: the live heap by allocation site (`SLEAN_LOG=heap-sites`).
#![cfg(all(feature = "abi", unix))]

use slean_rt_core::alloc::RustAlloc;

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// Holds 8 MiB in 2,048 vectors of 4 KiB, allocated here (its frame kept: no tail call).
#[inline(never)]
fn hold_eight_mebibytes() -> Vec<Vec<u8>> {
    let mut v = Vec::new();
    for i in 0..2048 {
        v.push(vec![i as u8; 4096]);
    }
    std::hint::black_box(&mut v);
    v
}

/// The estimated MiB of the report's line naming `f`, if any.
fn mib_of(report: &str, f: &str) -> Option<f64> {
    report
        .lines()
        .find(|l| l.contains(f))
        .and_then(|l| l.split_whitespace().next()?.parse().ok())
}

/// spec 010 FR56: 8 MiB held by vectors one function allocated is reported at that function, at
/// about 8 MiB (sampling: within a factor of 1.5), and no longer once they are freed; the census's
/// tables live outside the heap, so the report itself changes nothing it counts; its header says
/// that no sample was dropped or went past the sites table.
#[test]
fn live_allocations_are_reported_at_their_site_until_freed() {
    let log = std::env::temp_dir().join(format!("slean-heap-sites-{}.log", std::process::id()));
    let _ = std::fs::remove_file(&log);
    // SAFETY: set before any other thread of this test binary reads the environment.
    unsafe { std::env::set_var("SLEAN_LOG", format!("heap-sites={}", log.display())) };
    // (the runtime's initialization starts it; this binary links no Lean runtime around it)
    slean_rt_core::heap_sites::init();
    let held = hold_eight_mebibytes();
    slean_rt_core::heap_sites::report("held");
    let first = std::fs::read_to_string(&log).unwrap_or_default();
    assert!(
        first.contains("0 samples dropped, 0 past the sites table"),
        "every sample has a site and a slot:\n{first}"
    );
    let mib = mib_of(&first, "hold_eight_mebibytes")
        .unwrap_or_else(|| panic!("no line for the site:\n{first}"));
    assert!(
        (8.0 / 1.5..=8.0 * 1.5).contains(&mib),
        "about 8 MiB at the site, {mib}:\n{first}"
    );
    drop(held);
    slean_rt_core::heap_sites::report("freed");
    let all = std::fs::read_to_string(&log).unwrap_or_default();
    let second = &all[first.len()..];
    let left = mib_of(second, "hold_eight_mebibytes").unwrap_or(0.0);
    assert!(
        left < 0.5,
        "freed, the site holds nothing ({left} MiB):\n{second}"
    );
    let _ = std::fs::remove_file(&log);
}
