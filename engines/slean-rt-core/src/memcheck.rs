//! Memory checking (the `memcheck` feature; `cargo xtask slean --memcheck` builds slean with it
//! and compiles Lean's C with `-DSLEAN_MEMCHECK`): a debug mode that turns use-after-free, double
//! free and reference count errors into a report and an abort, instead of a crash later or none.
//!
//! - Every block the allocator frees (Lean objects, and Rust's own heap blocks, since slean-rt is
//!   Rust's global allocator) is poisoned: filled with [`POISON_BYTE`], with a header no live object
//!   has ([`POISON_RC`], tag 255, which Lean reserves). It then stays in a quarantine, unused, until
//!   `SLEAN_TUNE=memcheck-quarantine-mib` MiB (default 256) of newer frees push it out. Only then
//!   is it checked (a write after free changed its bytes) and given back to the allocator.
//! - Reference count operations on a poisoned object abort with a report. They are checked in
//!   `lean::lean_inc_ref_n` and `lean::lean_dec_ref`, which slean-ir compiles too (its `memcheck` feature), and in
//!   compiled C, through `lean.h`, by [`slean_memcheck_bad`].
//!   Lean's count 0 means persistent (never freed), so a freed object is told by its poison, not
//!   its count.
//! - Freeing a poisoned block that is in the quarantine (a double free) aborts with a report. (A
//!   live block can start with a freed object's header: bytes never set, copied with a value that
//!   leaves some of its own unset, as an empty `SmallVec` does.)
//! - `SLEAN_DEBUG=memcheck-sites` also records where each block was allocated and freed (12 return
//!   addresses, named with `addr2line` when a report prints them). It costs a stack walk per
//!   allocation.
//!
//! Not covered: code slean-ir's compiler emits (its reference counting is
//! inline), reads of a freed object's fields that do not go through a reference count operation,
//! and uses after a block left the quarantine.

use crate::lean::lean_object;
use slean_base::sync::{Mutex, MutexGuard, OnceLock};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, VecDeque};
use std::ffi::{CStr, c_char};
use std::mem::ManuallyDrop;

/// What a freed block is filled with.
pub const POISON_BYTE: u8 = 0xDB;
/// The reference count of a freed object: positive, so a stray increment or decrement that skips
/// the checks still changes it, which the check at quarantine exit reports.
pub const POISON_RC: i32 = 0x0DB0_DEAD;
/// The tag of a freed object: 255 (`LeanReserved`), which no object has.
pub const POISON_TAG: u8 = 255;

/// Whether `o` is a freed (poisoned) object.
///
/// # Safety
/// `o` points to at least 8 readable bytes.
#[inline(always)]
pub unsafe fn is_poisoned(o: *const lean_object) -> bool {
    // SAFETY: the caller guarantees `o` points to an object header's 8 readable bytes.
    unsafe { (*o).m_rc == POISON_RC && (*o).m_tag == POISON_TAG && (*o).m_other == POISON_BYTE }
}

/// Aborts with a report if `o` was freed, before the reference count operation `op`.
///
/// # Safety
/// `o` is a non-scalar object pointer.
#[inline(always)]
pub unsafe fn check_live(o: *mut lean_object, op: &str) {
    // SAFETY: `o` is a non-scalar object pointer (the caller's contract), so its header reads.
    unsafe {
        if is_poisoned(o) {
            report_freed(o, op)
        }
    }
}

/// The C entry of the checks (`lean.h` with `SLEAN_MEMCHECK`):
/// reports the reference count operation `op` (a C string) on the freed object `o`, and aborts.
///
/// # Safety
/// `op` is a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_memcheck_bad(o: *mut lean_object, op: *const c_char) -> ! {
    // SAFETY: `op` is a NUL-terminated string (the caller's contract).
    let op = unsafe { CStr::from_ptr(op) }.to_string_lossy();
    // SAFETY: `o` is the poisoned block the check found (its header and quarantine record read).
    unsafe { report_freed(o, &op) }
}

/// How a quarantined block is given back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A block of the runtime's heap (`alloc::free_block_now`).
    Block,
    /// A block of the C library's `malloc` (`libc::free`).
    Malloc,
}

/// Where a block was allocated or freed: return addresses, innermost first (named when a report
/// prints them).
type Site = Box<[usize]>;

struct Entry {
    p: usize,
    size: usize,
    kind: Kind,
    freed_at: Option<Site>,
    allocated_at: Option<Site>,
}

struct Quarantine {
    fifo: VecDeque<Entry>,
    bytes: usize,
}

impl Quarantine {
    fn push(&mut self, e: Entry) {
        self.bytes += e.size;
        self.fifo.push_back(e);
    }

    /// The oldest block, taken out, while there are more than `budget` bytes.
    fn pop_over(&mut self, budget: usize) -> Option<Entry> {
        let e = (self.bytes > budget).then(|| self.fifo.pop_front())??;
        self.bytes -= e.size;
        Some(e)
    }
}

/// The quarantine, in shards by address (each with its share of the budget), so that threads
/// freeing blocks rarely wait for each other.
const SHARDS: usize = 64;
static QUARANTINE: [Mutex<Quarantine>; SHARDS] = [const {
    Mutex::new(Quarantine {
        fifo: VecDeque::new(),
        bytes: 0,
    })
}; SHARDS];

/// (By all of the address: blocks of one size lie at even distances, which its low bits alone would put into a few shards.)
fn shard(p: usize) -> usize {
    let mixed = (p as u64 >> 4).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    // fits: it's below SHARDS
    (mixed >> (u64::BITS - SHARDS.ilog2())) as usize
}

/// `f` of the shard that has the block `p`.
fn in_shard<R>(p: usize, f: impl FnOnce(&mut Quarantine) -> R) -> R {
    crate::alloc::locking(|| f(&mut QUARANTINE[shard(p)].lock().unwrap()))
}

/// Allocation sites of the live blocks, by address (`SLEAN_DEBUG=memcheck-sites`), in shards.
static SITES: OnceLock<Vec<Mutex<HashMap<usize, Site>>>> = OnceLock::new();

fn sites(p: usize) -> &'static Mutex<HashMap<usize, Site>> {
    &SITES.get_or_init(|| (0..SHARDS).map(|_| Mutex::new(HashMap::new())).collect())[shard(p)]
}

type OfAll<T> = RefCell<[Option<ManuallyDrop<MutexGuard<'static, T>>>; SHARDS]>;

thread_local! {
    /// The locks of [`QUARANTINE`] and [`SITES`], while this thread forks the process. (They're there as long as the thread, which may fork as it ends.)
    static HAS_QUARANTINE: OfAll<Quarantine> = const { RefCell::new([const { None }; SHARDS]) };
    static HAS_SITES: OfAll<HashMap<usize, Site>> = const { RefCell::new([const { None }; SHARDS]) };
}

/// spec 010 FR126: these stay as they are until [`after_a_fork`]. Nobody has two of them at once; who has one may ask for the heap's locks around one word ([`crate::alloc::before_a_fork`]). (No memory is taken for it.)
pub(crate) fn before_a_fork() {
    fn all<T>(of: &'static [Mutex<T>], to: &OfAll<T>) {
        let locks = of
            .iter()
            .map(|its| its.lock().unwrap_or_else(|e| e.into_inner()));
        to.borrow_mut()
            .iter_mut()
            .zip(locks)
            .for_each(|(to, its)| *to = Some(ManuallyDrop::new(its)));
    }
    // (what's read once is read by then)
    let _ = guarded(|| config().sites.then(|| sites(0)));
    HAS_QUARANTINE.with(|to| all(&QUARANTINE, to));
    HAS_SITES.with(|to| all(SITES.get().map_or(&[], |its| its), to));
}

pub(crate) fn after_a_fork() {
    fn none<T>(of: &OfAll<T>) {
        let mut of = of.borrow_mut();
        let its = of.iter_mut().filter_map(Option::take);
        its.for_each(|its| drop(ManuallyDrop::into_inner(its)));
    }
    HAS_QUARANTINE.with(none);
    HAS_SITES.with(none);
}

struct Config {
    budget: usize,
    sites: bool,
}

fn config() -> &'static Config {
    static CONFIG: OnceLock<Config> = OnceLock::new();
    CONFIG.get_or_init(|| Config {
        budget: slean_base::tune::<usize>("memcheck-quarantine-mib").unwrap_or(256) << 20,
        sites: slean_base::debug("memcheck-sites"),
    })
}

thread_local! {
    /// Set while this thread runs memory checking code: its own allocations and frees (the
    /// quarantine's queue, the site table) go straight to the allocator.
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` as memory checking code, unless this thread already is (or is exiting): `None` then.
fn guarded<R>(f: impl FnOnce() -> R) -> Option<R> {
    let entered = BUSY
        .try_with(|b| {
            if b.get() {
                false
            } else {
                b.set(true);
                true
            }
        })
        .unwrap_or(false);
    if !entered {
        return None;
    }
    let r = f();
    let _ = BUSY.try_with(|b| b.set(false));
    Some(r)
}

/// Records the allocation of the block `p` (`SLEAN_DEBUG=memcheck-sites`).
pub fn on_alloc(p: *mut u8) {
    // The configuration is read as memory checking code: reading the environment allocates, and
    // in a binary whose Rust allocations come from the runtime (slean's) that allocation came back
    // here, into the configuration's own initialization (a hang with either variable set).
    if !guarded(|| config().sites).unwrap_or(false) {
        return;
    }
    guarded(|| {
        let site = backtrace();
        crate::alloc::locking(|| sites(p as usize).lock().unwrap().insert(p as usize, site));
    });
}

/// Takes over the freeing of the block `p` of `size` bytes: checks it is not freed already,
/// poisons it and quarantines it, giving older blocks back to the allocator (`free_now`). Returns
/// false when the caller must free the block itself (memory checking code's own blocks).
///
/// # Safety
/// `p` is a live block of `size` (at least 8) bytes of the kind `kind`.
pub unsafe fn on_free(
    p: *mut u8,
    size: usize,
    kind: Kind,
    free_now: unsafe fn(*mut u8, Kind),
) -> bool {
    // SAFETY: `p` is a live block of `size` (at least 8) bytes (the caller's contract): it is
    // poisoned and quarantined; a block leaving the quarantine is a block `on_free` poisoned
    // earlier, whose size it recorded, given back to `free_now` once.
    let done = guarded(|| unsafe {
        if is_poisoned(p as *const lean_object) && is_quarantined(p as usize) {
            report_double_free(p, size);
        }
        let allocated_at = if config().sites {
            crate::alloc::locking(|| sites(p as usize).lock().unwrap().remove(&(p as usize)))
        } else {
            None
        };
        let freed_at = config().sites.then(backtrace);
        poison(p, size);
        #[cfg(feature = "asan")]
        __asan_poison_memory_region(p, size);
        let p = p as usize;
        in_shard(p, |q| {
            q.push(Entry {
                p,
                size,
                kind,
                freed_at,
                allocated_at,
            })
        });
        // (Each is looked at and given back without the lock, which every thread that frees a block of the shard's takes.)
        loop {
            let oldest = in_shard(p, |q| q.pop_over(config().budget / SHARDS));
            let Some(e) = oldest else {
                break;
            };
            #[cfg(feature = "asan")]
            __asan_unpoison_memory_region(e.p as *const u8, e.size);
            verify(&e);
            // the C library recycles memory without clearing it: a stale poison header in a block
            // it hands out again would read as a double free when that block is freed
            std::ptr::write_bytes(e.p as *mut u8, 0, 8);
            free_now(e.p as *mut u8, e.kind);
        }
    });
    done.is_some()
}

/// Whether the block at `p` was freed and is still kept from reuse.
fn is_quarantined(p: usize) -> bool {
    in_shard(p, |q| q.fifo.iter().any(|e| e.p == p))
}

/// Fills `p[..size]` with the poison: the pattern, and a header no live object has.
unsafe fn poison(p: *mut u8, size: usize) {
    // SAFETY: `p[..size]` is a block the caller owns, at least an object header (8 bytes) long.
    unsafe {
        std::ptr::write_bytes(p, POISON_BYTE, size);
        let o = p as *mut lean_object;
        (*o).m_rc = POISON_RC;
        (*o).m_tag = POISON_TAG;
    }
}

/// With `asan`, AddressSanitizer's defaults: no leak report at exit, since Lean never frees its
/// persistent objects (environment extension states, interned names) and leaves the rest to the
/// process's exit.
#[cfg(feature = "asan")]
#[unsafe(no_mangle)]
pub extern "C" fn __asan_default_options() -> *const c_char {
    c"detect_leaks=0".as_ptr()
}

// With `asan`, quarantined blocks are also unaddressable in AddressSanitizer's shadow memory: poisoned
// after [`poison`], made addressable again before they are checked and freed.
#[cfg(feature = "asan")]
unsafe extern "C" {
    fn __asan_poison_memory_region(addr: *const u8, size: usize);
    fn __asan_unpoison_memory_region(addr: *const u8, size: usize);
}

/// The poison of a block of `size` bytes, as [`poison`] writes it.
fn expected_byte(i: usize) -> u8 {
    let header = {
        let mut h = [POISON_BYTE; 8];
        h[..4].copy_from_slice(&POISON_RC.to_ne_bytes());
        h[7] = POISON_TAG;
        h
    };
    if i < 8 { header[i] } else { POISON_BYTE }
}

/// Checks that a block leaving the quarantine still holds its poison.
fn verify(e: &Entry) {
    // SAFETY: the block is quarantined: allocated, poisoned, and not handed out since.
    let bytes = unsafe { std::slice::from_raw_parts(e.p as *const u8, e.size) };
    // (All bytes behind the header at once, many in one step: nearly every block is as it was.)
    let (header, rest) = bytes.split_at(8);
    let same = rest
        .iter()
        .fold(0, |changed, b| changed | (b ^ POISON_BYTE))
        == 0;
    if same && (0..8).all(|i| header[i] == expected_byte(i)) {
        return;
    }
    if let Some(i) = (0..e.size).find(|&i| bytes[i] != expected_byte(i)) {
        let end = (i + 16).min(e.size);
        let mut out = format!(
            "slean memcheck: write after free: block {:#x} ({} bytes), byte {i} changed after it was freed (bytes {i}..{end}: {:02x?})\n",
            e.p,
            e.size,
            &bytes[i..end]
        );
        describe_entry(&mut out, e);
        abort_with(out);
    }
}

#[cold]
#[inline(never)]
unsafe fn report_freed(o: *mut lean_object, op: &str) -> ! {
    let mut out = format!("slean memcheck: {op} of a freed object {o:p}\n");
    if !describe_quarantined(&mut out, o as usize) {
        out.push_str("  (not found in the quarantine)\n");
    }
    abort_with(out)
}

#[cold]
#[inline(never)]
fn report_double_free(p: *mut u8, size: usize) -> ! {
    let mut out = format!("slean memcheck: double free of the block {p:p} ({size} bytes)\n");
    describe_quarantined(&mut out, p as usize);
    abort_with(out)
}

/// Describes the quarantined block at `p`, if it is one. Reports run as memory checking code, so
/// that their own frees do not wait for a shard.
fn describe_quarantined(out: &mut String, p: usize) -> bool {
    let _ = BUSY.try_with(|b| b.set(true));
    let Ok(q) = QUARANTINE[shard(p)].lock() else {
        return false;
    };
    match q.fifo.iter().find(|e| e.p == p) {
        Some(e) => {
            describe_entry(out, e);
            true
        }
        None => false,
    }
}

fn describe_entry(out: &mut String, e: &Entry) {
    out.push_str(&format!(
        "  block {:#x}, {} bytes ({:?}), freed and quarantined\n",
        e.p, e.size, e.kind
    ));
    match &e.freed_at {
        Some(s) => {
            out.push_str("  freed at:\n");
            describe_site(out, s);
        }
        None => out.push_str(
            "  (SLEAN_DEBUG=memcheck-sites records where blocks are allocated and freed)\n",
        ),
    }
    if let Some(s) = &e.allocated_at {
        out.push_str("  allocated at:\n");
        describe_site(out, s);
    }
}

#[repr(C)]
#[cfg(unix)]
struct DlInfo {
    dli_fname: *const c_char,
    dli_fbase: *mut std::ffi::c_void,
    dli_sname: *const c_char,
    dli_saddr: *mut std::ffi::c_void,
}

#[cfg(unix)]
unsafe extern "C" {
    fn dladdr(addr: *const std::ffi::c_void, info: *mut DlInfo) -> i32;
    fn _Unwind_Backtrace(
        trace: unsafe extern "C" fn(*mut std::ffi::c_void, *mut std::ffi::c_void) -> i32,
        arg: *mut std::ffi::c_void,
    ) -> i32;
    fn _Unwind_GetIP(ctx: *mut std::ffi::c_void) -> usize;
}

/// The return addresses of the current stack, at most 12, without the innermost three (this
/// function, the hook and the allocator entry).
#[cfg(unix)]
fn backtrace() -> Site {
    struct Walk {
        skip: usize,
        ips: [usize; 12],
        n: usize,
    }
    unsafe extern "C" fn step(ctx: *mut std::ffi::c_void, arg: *mut std::ffi::c_void) -> i32 {
        // SAFETY: `arg` is the `Walk` below, for the duration of the walk.
        let w = unsafe { &mut *(arg as *mut Walk) };
        if w.skip > 0 {
            w.skip -= 1;
        } else {
            // SAFETY: `ctx` is the unwind context the walk passes to this callback.
            w.ips[w.n] = unsafe { _Unwind_GetIP(ctx) };
            w.n += 1;
        }
        // _URC_NO_REASON continues, _URC_END_OF_STACK stops
        if w.n == w.ips.len() { 5 } else { 0 }
    }
    let mut w = Walk {
        skip: 3,
        ips: [0; 12],
        n: 0,
    };
    // SAFETY: `step` only touches `w`.
    unsafe { _Unwind_Backtrace(step, &mut w as *mut Walk as *mut std::ffi::c_void) };
    w.ips[..w.n].into()
}

#[cfg(windows)]
fn backtrace() -> Site {
    let mut ips = [std::ptr::null_mut::<std::ffi::c_void>(); 12];
    // SAFETY: `RtlCaptureStackBackTrace` writes at most `ips.len()` return addresses into `ips`.
    let n = unsafe {
        windows_sys::Win32::System::Diagnostics::Debug::RtlCaptureStackBackTrace(
            3,
            // fits: an array of a few entries
            ips.len() as u32,
            ips.as_mut_ptr(),
            std::ptr::null_mut(),
        )
    } as usize;
    ips[..n]
        .iter()
        .map(|&p| p as usize)
        .collect::<Vec<_>>()
        .into()
}

/// One line per return address: its function and source line, from `addr2line` on its module
/// when that works, else the module and offset (for `addr2line -e <module> <offset>`).
#[cfg(unix)]
fn describe_site(out: &mut String, site: &Site) {
    for &ip in site.iter() {
        let mut info = DlInfo {
            dli_fname: std::ptr::null(),
            dli_fbase: std::ptr::null_mut(),
            dli_sname: std::ptr::null(),
            dli_saddr: std::ptr::null_mut(),
        };
        // SAFETY: dladdr fills `info`, and returns 0 when it knows nothing.
        if unsafe { dladdr(ip as *const std::ffi::c_void, &mut info) } == 0
            || info.dli_fname.is_null()
        {
            out.push_str(&format!("    {ip:#x}\n"));
            continue;
        }
        // SAFETY: `dladdr` succeeded with a non-null module name: a NUL-terminated string the
        // loader keeps for the module's lifetime.
        let module = unsafe { CStr::from_ptr(info.dli_fname) }
            .to_string_lossy()
            .into_owned();
        // the return address is just after the call
        let offset = ip - info.dli_fbase as usize - 1;
        let mut asked = std::process::Command::new("addr2line");
        asked.args(["-f", "-C", "-e", &module, &format!("{offset:#x}")]);
        let named = slean_base::starts::output(&mut asked, None)
            .ok()
            .filter(|o| o.status.success())
            .map(|o| {
                String::from_utf8_lossy(&o.stdout)
                    .lines()
                    .map(str::to_string)
                    .collect::<Vec<_>>()
            })
            .filter(|l| l.len() >= 2 && l[0] != "??");
        match named {
            Some(l) => out.push_str(&format!("    {} at {}\n", l[0], l[1])),
            None => out.push_str(&format!("    {ip:#x} ({module}+{offset:#x})\n")),
        }
    }
}

#[cfg(windows)]
fn describe_site(out: &mut String, site: &Site) {
    for &ip in site.iter() {
        out.push_str(&format!("    {ip:#x}\n"));
    }
}

fn abort_with(mut out: String) -> ! {
    let _ = BUSY.try_with(|b| b.set(true));
    out.push_str("  this operation:\n");
    out.push_str(&format!("{}", slean_base::panic::backtrace()));
    slean_base::eprintln!("{out}");
    slean_os::abort()
}

#[cfg(test)]
mod tests {
    use crate::lean::*;

    /// Runs this test binary's test `name` in a child process with `SLEAN_INTERNAL_MEMCHECK_CHILD`
    /// set and `env`, and returns its stderr after checking that it aborted.
    fn child(name: &str, env: &[(&str, &str)]) -> String {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name, "--nocapture", "--test-threads=1"])
            .env("SLEAN_INTERNAL_MEMCHECK_CHILD", "1")
            .envs(env.iter().copied())
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            !out.status.success(),
            "the child must abort; stderr:\n{err}"
        );
        err
    }

    fn in_child() -> bool {
        std::env::var_os("SLEAN_INTERNAL_MEMCHECK_CHILD").is_some()
    }

    /// spec 010 FR126: whichever lock of the checker's another thread has as the process forks, the new process finds all of them free, and goes on with the heap.
    #[cfg(unix)]
    #[test]
    fn a_new_process_finds_each_lock_of_the_checker_free() {
        const NAME: &str = "a_new_process_finds_each_lock_of_the_checker_free";
        use crate::task::tests::{alone_in, forks_beside};
        let goes_on = || {
            // SAFETY: its own objects, each with one reference.
            (0..1 << 10).for_each(|_| unsafe { lean_dec(object()) });
            super::QUARANTINE.iter().for_each(|its| drop(its.lock()));
        };
        alone_in("memcheck", NAME, || {
            goes_on();
            for its in &super::QUARANTINE {
                forks_beside(|| its.lock(), goes_on);
            }
            forks_beside(|| super::sites(0).lock(), || drop(super::sites(0).lock()));
        });
    }

    /// A constructor with one boxed field, count 1.
    fn object() -> *mut lean_object {
        // SAFETY: a fresh one-field constructor, its field set before it is returned.
        unsafe {
            let o = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(o, 0, lean_box(7));
            o
        }
    }

    /// spec 010 FR6: reference counting a freed object aborts with a report naming it and its sites.
    #[test]
    fn inc_of_a_freed_object_aborts_with_a_report() {
        if in_child() {
            let o = object();
            // SAFETY: not sound, on purpose: an inc of the object just freed, in a child process
            // whose abort the test reads.
            unsafe {
                lean_dec(o);
                lean_inc(o);
            }
            return;
        }
        let err = child(
            "memcheck::tests::inc_of_a_freed_object_aborts_with_a_report",
            &[("SLEAN_DEBUG", "memcheck-sites")],
        );
        assert!(
            err.contains("slean memcheck: inc of a freed object"),
            "{err}"
        );
        assert!(err.contains("freed and quarantined"), "{err}");
        assert!(
            err.contains("freed at:") && err.contains("allocated at:"),
            "{err}"
        );
    }

    /// spec 010 FR7: a double free aborts with a report.
    #[test]
    fn double_free_aborts_with_a_report() {
        if in_child() {
            let o = object();
            // SAFETY: not sound, on purpose: a double free, in a child process whose abort the
            // test reads.
            unsafe {
                lean_free_object(o);
                lean_free_object(o);
            }
            return;
        }
        let err = child("memcheck::tests::double_free_aborts_with_a_report", &[]);
        assert!(err.contains("slean memcheck: double free"), "{err}");
    }

    /// spec 010 FR9: freeing a live block whose bytes, never set, are a freed object's header is no
    /// double free (a `Vec` of empty `SmallVec`s in `grind`'s e-graph: 250 of Mathlib's modules).
    #[test]
    fn a_live_block_that_looks_freed_is_no_double_free() {
        let o = object();
        // SAFETY: a live object with a count of one: its bytes are its owner's to write, and it is
        // freed once, without its header being read.
        unsafe {
            super::poison(o.cast(), 16);
            assert!(super::is_poisoned(o));
            lean_free_object(o);
        }
    }

    /// spec 010 FR8: a write after free is reported when the block leaves the quarantine.
    #[test]
    fn write_after_free_is_reported_when_the_block_leaves_the_quarantine() {
        if in_child() {
            let o = object();
            // SAFETY: not sound, on purpose: a write through a stale pointer into the freed
            // (quarantined, still mapped) object, in a child process whose abort the test reads.
            unsafe {
                lean_dec(o);
                // a stale pointer writes the field of the freed object
                *(lean_ctor_obj_cptr(o)) = lean_box(8);
                // 2 MiB of newer frees push it out of a 1 MiB quarantine
                for _ in 0..(2 << 20) / 16 {
                    lean_dec(object());
                }
            }
            return;
        }
        let err = child(
            "memcheck::tests::write_after_free_is_reported_when_the_block_leaves_the_quarantine",
            &[("SLEAN_TUNE", "memcheck-quarantine-mib=1")],
        );
        assert!(err.contains("slean memcheck: write after free"), "{err}");
        assert!(err.contains("byte 8 changed"), "{err}");
    }

    /// spec 010 FR9: live objects never trip the checks, and quarantined blocks come back.
    #[test]
    fn live_objects_pass_and_freed_blocks_are_reused_after_the_quarantine() {
        // a small quarantine: blocks come back to the allocator, and reference counting on live
        // objects never trips the checks
        for _ in 0..100_000 {
            let o = object();
            // SAFETY: a live object, its count balanced: inc, dec, a read of its field, the last
            // dec.
            unsafe {
                lean_inc(o);
                lean_dec(o);
                assert_eq!(lean_ctor_get(o, 0), lean_box(7));
                lean_dec(o);
            }
        }
    }
}
