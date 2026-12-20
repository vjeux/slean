//! spec 010 FR56: a heap's first segments are not backed by transparent huge pages; the segments it
//! takes once it holds `HUGE_AFTER_SEGMENTS` are.
#![cfg(target_os = "linux")]

use slean_rt_core::alloc::{HUGE_AFTER_SEGMENTS, RustAlloc, alloc_small};

#[global_allocator]
static GLOBAL: RustAlloc = RustAlloc;

/// The 4 MiB segment holding `p`.
fn segment(p: usize) -> usize {
    p & !((4 << 20) - 1)
}

/// The `VmFlags` of the mapping holding `addr` (from /proc/self/smaps).
fn vm_flags(addr: usize) -> Option<String> {
    let smaps = std::fs::read_to_string("/proc/self/smaps").ok()?;
    let mut inside = false;
    for line in smaps.lines() {
        if let Some((range, _)) = line.split_once(' ')
            && let Some((lo, hi)) = range.split_once('-')
            && let (Ok(lo), Ok(hi)) = (usize::from_str_radix(lo, 16), usize::from_str_radix(hi, 16))
        {
            inside = lo <= addr && addr < hi;
            continue;
        }
        if inside && let Some(flags) = line.strip_prefix("VmFlags:") {
            return Some(flags.trim().to_string());
        }
    }
    None
}

/// spec 010 FR56: a fresh thread's heap takes segments as it allocates 1 KiB objects: its first
/// `HUGE_AFTER_SEGMENTS` segments are advised against huge pages (`nh`), the next one for them
/// (`hg`). (A kernel without transparent huge pages takes no advice: then nothing is checked.)
#[test]
fn a_heaps_first_segments_take_no_huge_pages_and_later_ones_do() {
    let segs: Vec<usize> = std::thread::spawn(|| {
        let mut segs: Vec<usize> = Vec::new();
        // SAFETY: fresh objects of this allocator, kept for the thread's life (never freed).
        for _ in 0..6 * 4096 {
            let s = segment(unsafe { alloc_small(1024) } as usize);
            if !segs.contains(&s) {
                segs.push(s);
            }
            if segs.len() > HUGE_AFTER_SEGMENTS {
                break;
            }
        }
        segs
    })
    .join()
    .unwrap();
    assert!(
        segs.len() > HUGE_AFTER_SEGMENTS,
        "the heap took {} segments",
        segs.len()
    );
    let flags: Vec<String> = segs
        .iter()
        .map(|s| vm_flags(*s).unwrap_or_default())
        .collect();
    let advised = |f: &str| f.split(' ').any(|w| w == "hg" || w == "nh");
    if !flags.iter().any(|f| advised(f)) {
        eprintln!("no huge-page advice on any segment: a kernel without transparent huge pages");
        return;
    }
    for (i, f) in flags.iter().enumerate() {
        let want = if i < HUGE_AFTER_SEGMENTS { "nh" } else { "hg" };
        assert!(
            f.split(' ').any(|w| w == want),
            "segment {i} of the heap ({:#x}): VmFlags {f}, wanted {want}",
            segs[i]
        );
    }
}
