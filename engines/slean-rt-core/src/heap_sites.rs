//! spec 010 FR56: the live heap by allocation site (`SLEAN_LOG=heap-sites[=<file>]`): which code
//! holds the memory Rust's allocations keep live (`RustAlloc`: vectors, boxes, maps, strings, in
//! slean's heap and the C library's), sampled about once per [`SAMPLE_BYTES`] allocated on each
//! thread, each sample weighted by the bytes it stands for, its call stack recorded and its entry
//! dropped when the block is freed; printed at each `task::collect_all` (a language server between
//! document versions) and at exit, one line per site, so that two reports diff by site. In a process that ran
//! sessions it then names the sites whose blocks outlived the session they were made for on its pages
//! (spec 044 FR51), each of which keeps 64 KiB. The tables
//! are mapped at initialization, outside the heap they watch: recording a sample allocates nothing.
//! Off, it costs a relaxed load on the paths that allocate or free a Rust block.

use crate::alloc::WordLock;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

static ON: AtomicBool = AtomicBool::new(false);

/// Whether the census runs (`SLEAN_LOG=heap-sites`), read once at runtime initialization.
#[inline(always)]
pub(crate) fn on() -> bool {
    ON.load(Ordering::Relaxed)
}

/// On average one sample per this many bytes allocated on a thread (a countdown of bytes, so a
/// block larger than it is always sampled, with its own size as its weight).
pub const SAMPLE_BYTES: usize = 16 << 10;

/// [`SAMPLE_BYTES`], or `SLEAN_TUNE=heap-sites-every=<bytes>`.
static EVERY: AtomicUsize = AtomicUsize::new(SAMPLE_BYTES);

pub(crate) fn sample_bytes() -> usize {
    EVERY.load(Ordering::Relaxed)
}

/// Return addresses kept per sample: enough to get past the allocator's and the collections' own
/// frames to the code that asked.
const DEPTH: usize = 16;

/// Live samples: an open-addressing table per shard (by the block's address), each guarded by its
/// lock.
const SHARDS: usize = 64;
const SHARD_SLOTS: usize = 1 << 15;
/// Call stacks, by their hash: an open-addressing table per shard (by the hash), 524,288 in all
/// (17 MiB touched per 128,000 sites): FLT built in Lake's process filled 65,536 and dropped
/// 1,602,687 samples, most of its later allocations (perf-snapshot, Dec 21).
const SITE_SHARDS: usize = 16;
const SITE_SLOTS: usize = 1 << 15;
/// The site of a sample whose call stack found no room in the sites table: counted, under one
/// line, so that the total stays the live bytes sampled.
const PAST_SITES: u32 = u32::MAX;
/// A bitmap of the addresses that may be sampled (by a hash of the address): a free looks a block
/// up only when its bit is set (bits are never cleared: a stale bit costs a lookup).
const FILTER_BITS: usize = 1 << 24;

const EMPTY: usize = 0;
const GONE: usize = 1;

/// A live sample: the block's address ([`EMPTY`], [`GONE`]: none), its site's index and its weight.
#[repr(C)]
struct Entry {
    addr: usize,
    site: u32,
    weight: u64,
}

/// A call stack: its hash (0: none) and its return addresses.
#[repr(C)]
struct Site {
    hash: u64,
    frames: [usize; DEPTH],
}

struct Tables {
    entries: *mut Entry,
    sites: *mut Site,
    filter: *mut AtomicU64,
}

static TABLES: AtomicUsize = AtomicUsize::new(0);
static ENTRY_LOCKS: [WordLock; SHARDS] = [const { WordLock::new(0) }; SHARDS];
static SITE_LOCKS: [WordLock; SITE_SHARDS] = [const { WordLock::new(0) }; SITE_SHARDS];
/// Samples dropped because the live samples' table was full (reported, so that a report says it is
/// partial).
static DROPPED: AtomicU64 = AtomicU64::new(0);
/// Samples counted under [`PAST_SITES`].
static PAST: AtomicU64 = AtomicU64::new(0);

fn tables() -> Option<&'static Tables> {
    let t = TABLES.load(Ordering::Acquire);
    // SAFETY: set once, to a `Tables` leaked for the rest of the process.
    (t != 0).then(|| unsafe { &*(t as *const Tables) })
}

/// Maps `bytes` of zeroed memory outside the heap (none where `mmap` fails).
#[cfg(unix)]
fn map(bytes: usize) -> *mut u8 {
    // SAFETY: a fresh private anonymous mapping; nothing else refers to it.
    unsafe {
        let p = libc::mmap(
            core::ptr::null_mut(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
            -1,
            0,
        );
        if p == libc::MAP_FAILED {
            core::ptr::null_mut()
        } else {
            p as *mut u8
        }
    }
}

/// Windows: the census is not built (`mmap` and `backtrace` are Unix's).
#[cfg(not(unix))]
fn map(_bytes: usize) -> *mut u8 {
    core::ptr::null_mut()
}

/// Turns the census on when `SLEAN_LOG` names it, with a report at exit. Called once, at runtime
/// initialization.
pub fn init() {
    if slean_base::log("heap-sites").is_none() || tables().is_some() {
        return;
    }
    let entries = map(SHARDS * SHARD_SLOTS * core::mem::size_of::<Entry>()) as *mut Entry;
    let sites = map(SITE_SHARDS * SITE_SLOTS * core::mem::size_of::<Site>()) as *mut Site;
    let filter = map(FILTER_BITS / 8) as *mut AtomicU64;
    if entries.is_null() || sites.is_null() || filter.is_null() {
        return;
    }
    let t = Box::leak(Box::new(Tables {
        entries,
        sites,
        filter,
    }));
    TABLES.store(t as *mut Tables as usize, Ordering::Release);
    if let Some(every) = slean_base::tune::<usize>("heap-sites-every") {
        EVERY.store(every.max(1), Ordering::Relaxed);
    }
    // the unwinder loaded now, not while a sample is taken
    let _ = stack();
    #[cfg(unix)]
    {
        extern "C" fn at_exit() {
            report("exit");
        }
        // SAFETY: registers a handler with no precondition, run once at exit.
        unsafe { libc::atexit(at_exit) };
    }
    ON.store(true, Ordering::Relaxed);
}

/// The calling thread's return addresses, from the allocation hook's caller outwards.
#[cfg(unix)]
#[inline(never)]
fn stack() -> [usize; DEPTH] {
    let mut buf = [core::ptr::null_mut::<libc::c_void>(); DEPTH + 3];
    // SAFETY: `backtrace` writes at most `buf.len()` return addresses into `buf`.
    // fits: an array of a few entries
    let n = unsafe { libc::backtrace(buf.as_mut_ptr(), buf.len() as libc::c_int) } as usize;
    // frame 0 is this function, 1 `sample`, 2 the allocator's hook
    let mut out = [0usize; DEPTH];
    for (i, o) in out.iter_mut().enumerate() {
        if 3 + i < n {
            *o = buf[3 + i] as usize;
        }
    }
    out
}

/// No `backtrace` (Windows).
#[cfg(not(unix))]
fn stack() -> [usize; DEPTH] {
    [0; DEPTH]
}

fn mix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

fn filter_bit(addr: usize) -> (usize, u64) {
    let h = mix(addr as u64) as usize % FILTER_BITS;
    (h / 64, 1u64 << (h % 64))
}

/// The index of the site of `frames`, added if new (`None` when its shard is full).
fn site_of(t: &Tables, frames: &[usize; DEPTH]) -> Option<u32> {
    let mut h = 0x9e37_79b9_7f4a_7c15u64;
    for f in frames {
        h = mix(h ^ *f as u64);
    }
    let h = h.max(1);
    let shard = (h as usize >> 7) % SITE_SHARDS;
    let _g = SITE_LOCKS[shard].lock();
    for i in 0..SITE_SLOTS {
        let slot = (h as usize).wrapping_add(i) % SITE_SLOTS;
        let idx = shard * SITE_SLOTS + slot;
        // SAFETY: `idx` is inside the sites table; its shard's slots are read and written under the
        // shard's lock (held).
        let s = unsafe { &mut *t.sites.add(idx) };
        if s.hash == 0 {
            s.hash = h;
            s.frames = *frames;
            // fits: below the table's size, a constant
            return Some(idx as u32);
        }
        if s.hash == h && s.frames == *frames {
            // fits: below the table's size, a constant
            return Some(idx as u32);
        }
    }
    None
}

/// Records the block `p` of `size` bytes, sampled with `weight`, from the caller's call stack.
#[inline(never)]
pub(crate) fn sample(p: *mut u8, weight: usize) {
    let Some(t) = tables() else {
        return;
    };
    if p.is_null() {
        return;
    }
    let frames = stack();
    let site = site_of(t, &frames).unwrap_or_else(|| {
        PAST.fetch_add(1, Ordering::Relaxed);
        PAST_SITES
    });
    let addr = p as usize;
    let shard = (mix(addr as u64) as usize >> 11) % SHARDS;
    let _g = ENTRY_LOCKS[shard].lock();
    let start = mix(addr as u64 ^ 0x5bd1_e995) as usize;
    for i in 0..SHARD_SLOTS {
        let idx = shard * SHARD_SLOTS + start.wrapping_add(i) % SHARD_SLOTS;
        // SAFETY: `idx` is inside the entries table; its shard's slots are read and written under
        // the shard's lock (held).
        let e = unsafe { &mut *t.entries.add(idx) };
        if e.addr == EMPTY || e.addr == GONE || e.addr == addr {
            e.addr = addr;
            e.site = site;
            e.weight = weight as u64;
            let (w, bit) = filter_bit(addr);
            // SAFETY: `w` is inside the filter bitmap.
            unsafe { (*t.filter.add(w)).fetch_or(bit, Ordering::Relaxed) };
            return;
        }
    }
    DROPPED.fetch_add(1, Ordering::Relaxed);
}

/// Forgets the block `p` if it was sampled (it is being freed).
#[inline]
pub(crate) fn forget(p: *mut u8) {
    let Some(t) = tables() else {
        return;
    };
    let addr = p as usize;
    let (w, bit) = filter_bit(addr);
    // SAFETY: `w` is inside the filter bitmap.
    if unsafe { (*t.filter.add(w)).load(Ordering::Relaxed) } & bit == 0 {
        return;
    }
    let shard = (mix(addr as u64) as usize >> 11) % SHARDS;
    let _g = ENTRY_LOCKS[shard].lock();
    let start = mix(addr as u64 ^ 0x5bd1_e995) as usize;
    for i in 0..SHARD_SLOTS {
        let idx = shard * SHARD_SLOTS + start.wrapping_add(i) % SHARD_SLOTS;
        // SAFETY: as in `sample`.
        let e = unsafe { &mut *t.entries.add(idx) };
        if e.addr == addr {
            e.addr = GONE;
            return;
        }
        if e.addr == EMPTY {
            return;
        }
    }
}

/// The crate and the first module of a mangled Rust symbol's path (v0 `_R…`: the first crate root,
/// `C[s<hash>_]<len><name>`, then its first identifier; legacy `_ZN…`: the first two identifiers).
fn crate_and_module(name: &str) -> Option<(&str, &str)> {
    // `<len><ident>` at `b`: the identifier and where it ends
    fn ident(b: &[u8], mut i: usize) -> Option<(usize, usize)> {
        let start = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        let n: usize = std::str::from_utf8(&b[start..i]).ok()?.parse().ok()?;
        // (`_` separates a length from an identifier starting with a digit or `_`)
        if b.get(i) == Some(&b'_')
            && b.get(i + 1)
                .is_some_and(|c| c.is_ascii_digit() || *c == b'_')
        {
            i += 1;
        }
        (i + n <= b.len()).then_some((i, i + n))
    }
    let b = name.as_bytes();
    if let Some(rest) = name.strip_prefix("_ZN") {
        let off = name.len() - rest.len();
        let (s1, e1) = ident(b, off)?;
        let (s2, e2) = ident(b, e1)?;
        return Some((&name[s1..e1], &name[s2..e2]));
    }
    if !name.starts_with("_R") {
        return None;
    }
    // the first crate root
    let mut i = 2;
    while i + 1 < b.len() {
        if b[i] == b'C' && (b[i + 1] == b's' || b[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            if b[j] == b's' {
                while j < b.len() && b[j] != b'_' {
                    j += 1;
                }
                j += 1;
            }
            if let Some((s1, e1)) = ident(b, j) {
                let module = ident(b, e1).map_or("", |(s2, e2)| &name[s2..e2]);
                return Some((&name[s1..e1], module));
            }
        }
        i += 1;
    }
    None
}

/// Whether a frame is the allocator's or a collection's own (skipped when a site is named, so that
/// the line starts with the code that asked): a function of `alloc`, `core`, `std` or `hashbrown`,
/// or of this census and the allocator.
fn plumbing(name: &str) -> bool {
    match crate_and_module(name) {
        Some(("alloc" | "core" | "std" | "hashbrown", _)) => true,
        Some(("slean_rt_core", m)) => m == "alloc" || m == "heap_sites",
        Some(_) => false,
        // unnamed (an address) or a C function (`malloc`, `realloc`)
        None => name.contains("alloc") || name.starts_with("0x"),
    }
}

/// Prints the census (`what`: the occasion) to the `heap-sites` log: each site's estimated live
/// bytes and its live samples, the largest first, as "<MiB> MiB <n> samples: <frame> <- <frame> <-
/// ..." (its first four frames past the allocator's and the collections' own; sites named alike
/// are one line).
pub fn report(what: &str) {
    if !on() {
        return;
    }
    crate::alloc::in_heap_sites(|| report_now(what));
}

fn report_now(what: &str) {
    let Some(t) = tables() else {
        return;
    };
    // what each site holds: the sum of its live samples' weights, their number, and the pages of sessions
    // that ended which have one of them
    type Held = (u64, u64, std::collections::HashSet<usize>);
    let mut by_site: std::collections::HashMap<u32, Held> = std::collections::HashMap::new();
    let mut total = 0u64;
    let left = segments_sessions_left();
    // (reserved before any lock: nothing allocates while a shard is locked, as an allocation's
    // hook may lock one)
    let mut live: Vec<(u32, u64, usize)> = Vec::with_capacity(SHARD_SLOTS);
    for shard in 0..SHARDS {
        live.clear();
        {
            let _g = ENTRY_LOCKS[shard].lock();
            for i in 0..SHARD_SLOTS {
                // SAFETY: as in `sample`.
                let e = unsafe { &*t.entries.add(shard * SHARD_SLOTS + i) };
                if e.addr != EMPTY && e.addr != GONE {
                    live.push((e.site, e.weight, e.addr));
                }
            }
        }
        for &(site, w, addr) in &live {
            let s = by_site.entry(site).or_default();
            s.0 += w;
            s.1 += 1;
            if left.binary_search(&segment_start(addr)).is_ok() {
                s.2.insert(addr >> 16);
            }
            total += w;
        }
    }
    // sites named alike (their first frames past the allocator's own) are one line
    let mut by_name: std::collections::HashMap<String, Held> = std::collections::HashMap::new();
    let mut stay = std::collections::HashSet::new();
    for (site, (w, n, pages)) in by_site {
        stay.extend(pages.iter().copied());
        if site == PAST_SITES {
            let e = by_name
                .entry("(call stacks past the sites table)".to_string())
                .or_default();
            e.0 += w;
            e.1 += n;
            e.2.extend(pages);
            continue;
        }
        // SAFETY: a site index `site_of` returned, inside the sites table; its frames were written
        // before its index was published (under its shard's lock, released).
        let frames = unsafe { (*t.sites.add(site as usize)).frames };
        let names: Vec<String> = frames
            .iter()
            .filter(|f| **f != 0)
            .map(|f| frame_name(*f))
            .filter(|n| !plumbing(n))
            .take(4)
            .collect();
        let e = by_name.entry(names.join(" <- ")).or_default();
        e.0 += w;
        e.1 += n;
        e.2.extend(pages);
    }
    let mut stays: Vec<(usize, String)> = (by_name.iter())
        .filter(|(_, e)| !e.2.is_empty())
        .map(|(name, e)| (e.2.len(), name.clone()))
        .collect();
    stays.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let mut v: Vec<(String, u64, u64)> = (by_name.into_iter())
        .map(|(k, (w, n, _))| (k, w, n))
        .collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    let mib = |b: u64| b as f64 / (1 << 20) as f64;
    let mut out = format!(
        "heap-sites [{what}]: {:.1} MiB live in Rust's allocations (sampled every {} KiB; {} samples dropped, {} past the sites table)\n",
        mib(total),
        sample_bytes() as f64 / 1024.0,
        DROPPED.load(Ordering::Relaxed),
        PAST.load(Ordering::Relaxed)
    );
    for (name, w, n) in v.into_iter().take(80) {
        out.push_str(&format!("  {:8.2} MiB {:>7} samples: {name}\n", mib(w), n));
    }
    if !stays.is_empty() {
        out.push_str(&format!(
            "heap-sites [{what}]: {} pages of sessions that ended stay for samples; each site's:\n",
            stay.len()
        ));
        for (n, name) in stays.into_iter().take(80) {
            out.push_str(&format!("  {n:>7} stay: {name}\n"));
        }
    }
    slean_base::logln!("heap-sites", "{}", out.trim_end());
}

#[cfg(feature = "runtime")]
use crate::alloc::{segment_start, segments_sessions_left};

/// (the heap built alone runs no sessions)
#[cfg(not(feature = "runtime"))]
fn segments_sessions_left() -> Vec<usize> {
    Vec::new()
}

#[cfg(not(feature = "runtime"))]
fn segment_start(at: usize) -> usize {
    at
}

/// A frame's function, as the reference-count census names it (the executable's symbols).
#[cfg(feature = "runtime")]
fn frame_name(f: usize) -> String {
    crate::rc_census::Symbols::shared().name(f)
}

/// A frame's address: the heap built alone (spec 010 FR51) has no symbol table to name it with.
#[cfg(not(feature = "runtime"))]
fn frame_name(f: usize) -> String {
    format!("{f:#x}")
}
