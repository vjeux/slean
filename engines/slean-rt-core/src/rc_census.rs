//! spec 010 FR35: the reference-count census (`SLEAN_LOG=rc-census[=<file>]`): how often compiled
//! code releases a thread-shared object (an atomic decrement in `lean_dec_ref_cold`) against a
//! single-threaded one's last reference, the shapes of the thread-shared objects released and the
//! code releasing them (sampled), and what `lean_mark_mt` marks and who calls it, printed when the
//! process exits. Off, it costs a relaxed load on the paths that already pay an atomic operation
//! or a free.

use crate::lean::lean_object;
use core::cell::Cell;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use slean_base::sync::Mutex;
use std::collections::HashMap;

static ON: AtomicBool = AtomicBool::new(false);

/// Whether the census runs (`SLEAN_LOG=rc-census`), read once at runtime initialization.
#[inline(always)]
pub(crate) fn on() -> bool {
    ON.load(Ordering::Relaxed)
}

/// One in this many thread-shared releases records its object's shape.
const SHAPE_EVERY: u32 = 64;
/// One in this many thread-shared releases records its callers.
const CALLER_EVERY: u32 = 2048;
/// The callers recorded: the caller of the instrumented function and the two above it.
const DEPTH: usize = 3;

/// The totals, flushed from each thread's counts.
struct Totals {
    st_last: AtomicU64,
    mt_dec: AtomicU64,
    mt_freed: AtomicU64,
    mark_calls: AtomicU64,
    marked: AtomicU64,
}

static TOTALS: Totals = Totals {
    st_last: AtomicU64::new(0),
    mt_dec: AtomicU64::new(0),
    mt_freed: AtomicU64::new(0),
    mark_calls: AtomicU64::new(0),
    marked: AtomicU64::new(0),
};

/// A thread's counts since its last flush.
struct Local {
    st_last: Cell<u64>,
    mt_dec: Cell<u64>,
    mt_freed: Cell<u64>,
    mark_calls: Cell<u64>,
    marked: Cell<u64>,
    tick: Cell<u32>,
}

impl Local {
    fn flush(&self) {
        let add = |c: &Cell<u64>, t: &AtomicU64| t.fetch_add(c.replace(0), Ordering::Relaxed);
        add(&self.st_last, &TOTALS.st_last);
        add(&self.mt_dec, &TOTALS.mt_dec);
        add(&self.mt_freed, &TOTALS.mt_freed);
        add(&self.mark_calls, &TOTALS.mark_calls);
        add(&self.marked, &TOTALS.marked);
    }
}

impl Drop for Local {
    fn drop(&mut self) {
        self.flush();
    }
}

thread_local! {
    static LOCAL: Local = const {
        Local {
            st_last: Cell::new(0),
            mt_dec: Cell::new(0),
            mt_freed: Cell::new(0),
            mark_calls: Cell::new(0),
            marked: Cell::new(0),
            tick: Cell::new(0),
        }
    };
}

/// A sampled object's shape: its tag, its `m_other` (a constructor's object fields), its small
/// object size (`m_cs_sz`), and whether the release freed it.
type Shape = (u8, u8, u16, bool);

static SHAPES: Mutex<Option<HashMap<Shape, u64>>> = Mutex::new(None);
static CALLERS: Mutex<Option<HashMap<[usize; DEPTH], u64>>> = Mutex::new(None);
/// Sampled addresses of the thread-shared objects released, classified by mapping at exit.
static ADDRS: Mutex<Vec<usize>> = Mutex::new(Vec::new());
/// The calls of `lean_mark_mt` that marked objects: by caller chain, an id; by id, the chain, its
/// calls and the objects they marked.
type Sites = (
    HashMap<[usize; DEPTH], u32>,
    Vec<([usize; DEPTH], u64, u64)>,
);
static SITES: Mutex<Option<Sites>> = Mutex::new(None);
/// Each object `lean_mark_mt` marked, by address: the id of the call that marked it.
static MARKED_BY: Mutex<Option<HashMap<usize, u32>>> = Mutex::new(None);
/// Sampled thread-shared releases by the call that marked the object (`u32::MAX`: none seen).
static RELEASED_BY: Mutex<Option<HashMap<u32, u64>>> = Mutex::new(None);

fn bump<K: Eq + core::hash::Hash>(m: &Mutex<Option<HashMap<K, u64>>>, k: K) {
    let mut g = m.lock().unwrap_or_else(|e| e.into_inner());
    *g.get_or_insert_with(HashMap::new).entry(k).or_insert(0) += 1;
}

/// The return addresses `skip` frames above this function's caller (none where glibc's
/// `backtrace` is missing: Windows).
#[cfg(not(unix))]
fn callers(_skip: usize) -> [usize; DEPTH] {
    [0; DEPTH]
}

/// The return addresses `skip` frames above this function's caller.
#[cfg(unix)]
#[inline(never)]
fn callers(skip: usize) -> [usize; DEPTH] {
    let mut buf = [core::ptr::null_mut::<libc::c_void>(); 8];
    // SAFETY: `backtrace` writes at most `buf.len()` return addresses into `buf`.
    // fits: an array of a few entries
    let n = unsafe { libc::backtrace(buf.as_mut_ptr(), buf.len() as libc::c_int) } as usize;
    // frame 0 is this function, 1 the census hook, 2 the instrumented function
    let mut out = [0usize; DEPTH];
    for (i, o) in out.iter_mut().enumerate() {
        let f = 3 + skip + i;
        if f < n {
            *o = buf[f] as usize;
        }
    }
    out
}

/// `lean_dec_ref_cold`'s release of a thread-shared object `o`, which `freed` when it was the last
/// reference.
///
/// # Safety
/// `o` is a live heap object (its header readable).
#[inline(never)]
pub(crate) unsafe fn mt_release(o: *mut lean_object, freed: bool) {
    // SAFETY: the caller's contract: the header is readable.
    let shape: Shape = unsafe { ((*o).m_tag, (*o).m_other, (*o).m_cs_sz, freed) };
    // (a release while the thread's locals are destroyed counts straight into the totals)
    let tick = LOCAL
        .try_with(|l| {
            l.mt_dec.set(l.mt_dec.get() + 1);
            if freed {
                l.mt_freed.set(l.mt_freed.get() + 1);
            }
            let t = l.tick.get().wrapping_add(1);
            l.tick.set(t);
            if t % 4096 == 0 {
                l.flush();
            }
            t
        })
        .unwrap_or_else(|_| {
            TOTALS.mt_dec.fetch_add(1, Ordering::Relaxed);
            if freed {
                TOTALS.mt_freed.fetch_add(1, Ordering::Relaxed);
            }
            1
        });
    if tick % SHAPE_EVERY == 0 {
        bump(&SHAPES, shape);
        let site = MARKED_BY
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .and_then(|m| m.get(&(o as usize)).copied())
            .unwrap_or(u32::MAX);
        bump(&RELEASED_BY, site);
    }
    if tick % CALLER_EVERY == 0 {
        bump(&CALLERS, callers(0));
        ADDRS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(o as usize);
    }
}

/// `lean_dec_ref_cold`'s release of a single-threaded object's last reference.
#[inline(never)]
pub(crate) fn st_last() {
    let counted = LOCAL.try_with(|l| {
        l.st_last.set(l.st_last.get() + 1);
        let t = l.tick.get().wrapping_add(1);
        l.tick.set(t);
        if t % 4096 == 0 {
            l.flush();
        }
    });
    if counted.is_err() {
        TOTALS.st_last.fetch_add(1, Ordering::Relaxed);
    }
}

/// `lean_mark_mt` marked the objects at `objs` (none: its root was shared already); each is
/// remembered with the call that marked it, so that its releases can be charged to that call.
#[inline(never)]
pub(crate) fn marked(objs: &[usize]) {
    let n = objs.len() as u64;
    let _ = LOCAL
        .try_with(|l| {
            l.mark_calls.set(l.mark_calls.get() + 1);
            l.marked.set(l.marked.get() + n);
        })
        .unwrap_or_else(|_| {
            TOTALS.mark_calls.fetch_add(1, Ordering::Relaxed);
            TOTALS.marked.fetch_add(n, Ordering::Relaxed);
        });
    if n == 0 {
        return;
    }
    let k = callers(0);
    let site = {
        let mut s = SITES.lock().unwrap_or_else(|e| e.into_inner());
        let (ids, chains) = s.get_or_insert_with(Default::default);
        // fits: the call chains of a diagnostic, a few thousand
        let next = chains.len() as u32;
        let id = *ids.entry(k).or_insert(next);
        if id == next {
            chains.push((k, 0, 0));
        }
        chains[id as usize].1 += 1;
        chains[id as usize].2 += n;
        id
    };
    let mut m = MARKED_BY.lock().unwrap_or_else(|e| e.into_inner());
    let m = m.get_or_insert_with(HashMap::new);
    for o in objs {
        m.insert(*o, site);
    }
}

/// Turns the census on when `SLEAN_LOG` names it, its report printed at exit. Called once, at
/// runtime initialization.
pub(crate) fn init() {
    if slean_base::log("rc-census").is_none() {
        return;
    }
    ON.store(true, Ordering::Relaxed);
    // the unwinder loaded now, not on a sampled release
    let _ = callers(0);
    extern "C" fn at_exit() {
        report();
    }
    // SAFETY: registers a handler with no precondition, run once at exit.
    unsafe { libc::atexit(at_exit) };
}

/// The report: totals, the shapes of thread-shared objects released, and their callers.
fn report() {
    // (at exit the main thread's locals may be gone already: their destructor flushed them)
    let _ = LOCAL.try_with(|l| l.flush());
    let Some(t) = slean_base::log("rc-census") else {
        return;
    };
    let g = |a: &AtomicU64| a.load(Ordering::Relaxed);
    let (st, mt, freed) = (g(&TOTALS.st_last), g(&TOTALS.mt_dec), g(&TOTALS.mt_freed));
    let pct = |a: u64, b: u64| {
        if b == 0 {
            0.0
        } else {
            a as f64 * 100.0 / b as f64
        }
    };
    let mut out = String::new();
    out.push_str(&format!(
        "rc-census: lean_dec_ref_cold: {st} last references of single-threaded objects, {mt} releases of thread-shared objects (atomic; {freed} of them, {:.1}%, freed the object)\n",
        pct(freed, mt)
    ));
    out.push_str(&format!(
        "rc-census: lean_mark_mt: {} calls, {} objects marked\n",
        g(&TOTALS.mark_calls),
        g(&TOTALS.marked)
    ));
    let syms = Symbols::shared();
    let shapes = SHAPES.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some(shapes) = shapes {
        let total: u64 = shapes.values().sum();
        let mut v: Vec<_> = shapes.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        out.push_str(&format!(
            "rc-census: thread-shared releases by shape (1 in {SHAPE_EVERY} sampled, {total} samples):\n"
        ));
        for ((tag, other, cs_sz, freed), n) in v.into_iter().take(30) {
            out.push_str(&format!(
                "  {:5.1}%  {}{}\n",
                pct(n, total),
                shape_name(tag, other, cs_sz),
                if freed { " (freed)" } else { "" }
            ));
        }
    }
    let callers = CALLERS.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some(callers) = callers {
        let total: u64 = callers.values().sum();
        out.push_str(&format!(
            "rc-census: thread-shared releases by caller (1 in {CALLER_EVERY} sampled, {total} samples; the caller, then its callers):\n"
        ));
        for (n, line) in by_function(callers.into_iter(), &syms).into_iter().take(40) {
            out.push_str(&format!("  {:5.1}%  {line}\n", pct(n, total)));
        }
    }
    let addrs = std::mem::take(&mut *ADDRS.lock().unwrap_or_else(|e| e.into_inner()));
    if !addrs.is_empty() {
        let maps = mappings();
        let mut by: HashMap<String, u64> = HashMap::new();
        for a in &addrs {
            let m = maps
                .iter()
                .find(|(lo, hi, _)| *lo <= *a && *a < *hi)
                .map(|m| m.2.clone())
                .unwrap_or_else(|| "(unmapped)".into());
            *by.entry(m).or_insert(0) += 1;
        }
        let mut v: Vec<_> = by.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        out.push_str(&format!(
            "rc-census: thread-shared releases by the memory holding the object ({} sampled):\n",
            addrs.len()
        ));
        for (m, n) in v.into_iter().take(12) {
            out.push_str(&format!("  {:5.1}%  {m}\n", pct(n, addrs.len() as u64)));
        }
    }
    let sites = SITES.lock().unwrap_or_else(|e| e.into_inner()).take();
    let released = RELEASED_BY.lock().unwrap_or_else(|e| e.into_inner()).take();
    let chains = sites.map(|s| s.1).unwrap_or_default();
    if let Some(released) = released {
        let total: u64 = released.values().sum();
        let mut agg: HashMap<String, u64> = HashMap::new();
        for (site, n) in released {
            let line = match chains.get(site as usize) {
                Some((k, calls, objs)) => {
                    format!("{} ({calls} calls marked {objs} objects)", chain(k, &syms))
                }
                None => "no lean_mark_mt call this run marked it".to_string(),
            };
            *agg.entry(line).or_insert(0) += n;
        }
        let mut v: Vec<_> = agg.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        out.push_str(&format!(
            "rc-census: thread-shared releases by the lean_mark_mt call that marked the object ({total} samples):\n"
        ));
        for (line, n) in v.into_iter().take(25) {
            out.push_str(&format!("  {:5.1}%  {line}\n", pct(n, total)));
        }
    }
    if !chains.is_empty() {
        let total: u64 = chains.iter().map(|c| c.2).sum();
        let mut agg: HashMap<String, (u64, u64)> = HashMap::new();
        for (k, calls, objs) in chains {
            let e = agg.entry(chain(&k, &syms)).or_insert((0, 0));
            e.0 += calls;
            e.1 += objs;
        }
        let mut v: Vec<_> = agg.into_iter().collect();
        v.sort_by(|a, b| b.1.1.cmp(&a.1.1));
        out.push_str(&format!(
            "rc-census: lean_mark_mt by caller ({total} objects marked):\n"
        ));
        for (line, (calls, objs)) in v.into_iter().take(25) {
            out.push_str(&format!(
                "  {:5.1}% of the objects, {calls} calls  {line}\n",
                pct(objs, total)
            ));
        }
    }
    t.write(&out);
}

/// The process's mappings (`/proc/self/maps`): (start, end, what): a file by its extension, or
/// anonymous memory (this allocator's segments are anonymous).
fn mappings() -> Vec<(usize, usize, String)> {
    let Ok(text) = std::fs::read_to_string("/proc/self/maps") else {
        return Vec::new();
    };
    text.lines()
        .filter_map(|l| {
            let mut it = l.split_whitespace();
            let (lo, hi) = it.next()?.split_once('-')?;
            let lo = usize::from_str_radix(lo, 16).ok()?;
            let hi = usize::from_str_radix(hi, 16).ok()?;
            let path = it.nth(4).unwrap_or("");
            let base = path.rsplit('/').next().unwrap_or(path);
            let what = match base.rsplit_once('.') {
                _ if path.is_empty() => "anonymous memory (the heap)".to_string(),
                Some((_, ext)) if !path.starts_with('[') => format!("a .{ext} file"),
                _ => base.to_string(),
            };
            Some((lo, hi, what))
        })
        .collect()
}

/// A shape's name: the runtime kinds by name, a constructor by tag, fields and size.
fn shape_name(tag: u8, other: u8, cs_sz: u16) -> String {
    use crate::lean::*;
    match tag {
        LeanClosure => format!("closure ({cs_sz} bytes)"),
        LeanArray => "array".into(),
        LeanStructArray => "struct array".into(),
        LeanScalarArray => "scalar array".into(),
        LeanString => "string".into(),
        LeanMPZ => "big number".into(),
        LeanThunk => "thunk".into(),
        LeanTask => "task".into(),
        LeanPromise => "promise".into(),
        LeanRef => "reference".into(),
        LeanExternal => "external".into(),
        _ => format!("constructor {tag}, {other} object fields, {cs_sz} bytes"),
    }
}

/// Callers merged by function: each line names the functions of the chain (without offsets).
fn by_function(
    v: impl Iterator<Item = ([usize; DEPTH], u64)>,
    syms: &Symbols,
) -> Vec<(u64, String)> {
    let mut agg: HashMap<String, u64> = HashMap::new();
    for (k, n) in v {
        *agg.entry(chain(&k, syms)).or_insert(0) += n;
    }
    let mut out: Vec<_> = agg.into_iter().map(|(s, n)| (n, s)).collect();
    out.sort_by(|a, b| b.0.cmp(&a.0));
    out
}

fn chain(k: &[usize; DEPTH], syms: &Symbols) -> String {
    k.iter()
        .filter(|a| **a != 0)
        .map(|a| syms.name(*a))
        .collect::<Vec<_>>()
        .join(" <- ")
}

/// The executable's function symbols (its `.symtab`, read from `/proc/self/exe`), to name
/// addresses; another object's addresses are named by the dynamic loader.
pub(crate) struct Symbols {
    base: usize,
    /// The executable's functions: start, size and name's offset in `strtab`, by start.
    funcs: Vec<(u64, u64, u32)>,
    /// The executable's string table, in its mapping (kept for the process: no copy of the file
    /// in the heap, which a census run at each request would have made: 300 MB a report).
    strtab: &'static [u8],
}

impl Symbols {
    pub(crate) fn load() -> Symbols {
        let base = image_base(on as *const () as usize).unwrap_or(0);
        let (funcs, strtab) = map_executable().and_then(elf_functions).unwrap_or_default();
        Symbols {
            base,
            funcs,
            strtab,
        }
    }

    /// The process's symbols, loaded once (a census reporting at each request names its sites
    /// from them).
    pub(crate) fn shared() -> &'static Symbols {
        static S: slean_base::sync::OnceLock<Symbols> = slean_base::sync::OnceLock::new();
        S.get_or_init(Symbols::load)
    }

    pub(crate) fn name(&self, addr: usize) -> String {
        let off = addr.wrapping_sub(self.base) as u64;
        let i = self.funcs.partition_point(|f| f.0 <= off);
        if i > 0 {
            let (start, size, name) = self.funcs[i - 1];
            if off < start + size.max(1) {
                let name = self.strtab.get(name as usize..).unwrap_or_default();
                let end = name.iter().position(|c| *c == 0).unwrap_or(name.len());
                return String::from_utf8_lossy(&name[..end]).into_owned();
            }
        }
        dl_name(addr).unwrap_or_else(|| format!("{addr:#x}"))
    }
}

/// The load address of the object holding `addr` (none without `dladdr`: Windows).
#[cfg(not(unix))]
fn image_base(_addr: usize) -> Option<usize> {
    None
}

/// The load address of the object holding `addr` (`dladdr`'s `dli_fbase`).
#[cfg(unix)]
fn image_base(addr: usize) -> Option<usize> {
    // SAFETY: `dladdr` only reads the loader's tables and fills `info`.
    unsafe {
        let mut info: libc::Dl_info = core::mem::zeroed();
        (libc::dladdr(addr as *const libc::c_void, &mut info) != 0)
            .then_some(info.dli_fbase as usize)
    }
}

/// The dynamic symbol for `addr` (none without `dladdr`: Windows).
#[cfg(not(unix))]
fn dl_name(_addr: usize) -> Option<String> {
    None
}

/// The dynamic symbol `dladdr` names for `addr`, if any.
#[cfg(unix)]
fn dl_name(addr: usize) -> Option<String> {
    // SAFETY: `dladdr` only reads the loader's tables and fills `info`, whose name, when set, is
    // a NUL-terminated string of the loaded object.
    unsafe {
        let mut info: libc::Dl_info = core::mem::zeroed();
        if libc::dladdr(addr as *const libc::c_void, &mut info) == 0 || info.dli_sname.is_null() {
            return None;
        }
        Some(
            core::ffi::CStr::from_ptr(info.dli_sname)
                .to_string_lossy()
                .into_owned(),
        )
    }
}

/// The function symbols of an ELF64 little-endian file's `.symtab`: (value, size, name), sorted.
/// The executable's bytes, mapped read-only for the rest of the process (none where it cannot be
/// opened or mapped, or without `mmap`: Windows).
#[cfg(unix)]
fn map_executable() -> Option<&'static [u8]> {
    use std::os::fd::AsRawFd;
    let f = std::fs::File::open("/proc/self/exe").ok()?;
    let len = f.metadata().ok()?.len() as usize;
    if len == 0 {
        return None;
    }
    // SAFETY: a private read-only mapping of the whole file, never unmapped: the slice stays valid
    // for the process (the executable is not written while it runs).
    unsafe {
        let p = libc::mmap(
            core::ptr::null_mut(),
            len,
            libc::PROT_READ,
            libc::MAP_PRIVATE,
            f.as_raw_fd(),
            0,
        );
        (p != libc::MAP_FAILED).then(|| core::slice::from_raw_parts(p as *const u8, len))
    }
}

/// No `mmap` (Windows): no symbols of the executable.
#[cfg(not(unix))]
fn map_executable() -> Option<&'static [u8]> {
    None
}

/// The function symbols of the ELF file `b` (start, size, name's offset in the string table, by
/// start) and its string table.
fn elf_functions(b: &'static [u8]) -> Option<(Vec<(u64, u64, u32)>, &'static [u8])> {
    let u16_at = |o: usize| Some(u16::from_le_bytes(b.get(o..o + 2)?.try_into().ok()?));
    let u32_at = |o: usize| Some(u32::from_le_bytes(b.get(o..o + 4)?.try_into().ok()?));
    let u64_at = |o: usize| Some(u64::from_le_bytes(b.get(o..o + 8)?.try_into().ok()?));
    if b.get(..4)? != b"\x7fELF" || *b.get(4)? != 2 || *b.get(5)? != 1 {
        return None;
    }
    let shoff = u64_at(0x28)? as usize;
    let shentsize = u16_at(0x3a)? as usize;
    let shnum = u16_at(0x3c)? as usize;
    let section = |i: usize| -> Option<(u32, usize, usize, u32)> {
        let h = shoff + i * shentsize;
        Some((
            u32_at(h + 4)?,
            u64_at(h + 24)? as usize,
            u64_at(h + 32)? as usize,
            u32_at(h + 40)?,
        ))
    };
    let (_, symoff, symsize, link) = (0..shnum).filter_map(section).find(|s| s.0 == 2)?;
    let (_, stroff, strsize, _) = section(link as usize)?;
    let strtab = b.get(stroff..stroff + strsize)?;
    let mut funcs = Vec::new();
    for s in (symoff..symoff + symsize).step_by(24) {
        let info = *b.get(s + 4)?;
        if info & 0xf != 2 {
            continue;
        }
        let value = u64_at(s + 8)?;
        let size = u64_at(s + 16)?;
        funcs.push((value, size, u32_at(s)?));
    }
    funcs.sort_by_key(|f| f.0);
    Some((funcs, strtab))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR35: the census names this test binary's own functions from its `.symtab`. (Elsewhere a program is no ELF file, and it says what `dladdr` knows, or addresses.)
    #[cfg(target_os = "linux")]
    #[test]
    fn the_census_names_functions_from_the_symbol_table() {
        let syms = Symbols::shared();
        assert!(syms.funcs.len() > 100, "the executable's function symbols");
        let me = syms.name(elf_functions as *const () as usize);
        assert!(me.contains("elf_functions"), "{me}");
        assert_eq!(
            shape_name(5, 2, 32),
            "constructor 5, 2 object fields, 32 bytes"
        );
    }

    /// spec 010 FR35: each object `lean_mark_mt` marks is charged to that call, and the releases
    /// of thread-shared objects are counted (flushed from the thread's counts).
    #[test]
    #[cfg(feature = "abi")]
    fn the_census_charges_releases_to_the_call_that_marked_the_object() {
        use crate::lean::*;
        ON.store(true, Ordering::Relaxed);
        // SAFETY: a fresh constructor with one boxed field, marked, released by its only owner.
        let o = unsafe {
            let o = lean_alloc_ctor(0, 1, 0);
            lean_ctor_set(o, 0, lean_box(3));
            o
        };
        let before = TOTALS.mt_dec.load(Ordering::Relaxed);
        // SAFETY: `o` is live and owned here.
        unsafe { crate::object::lean_mark_mt(o) };
        let site = MARKED_BY
            .lock()
            .unwrap()
            .as_ref()
            .and_then(|m| m.get(&(o as usize)).copied())
            .expect("the marked object is charged to its call");
        let chains = SITES.lock().unwrap();
        let (_, calls, objs) = chains.as_ref().expect("a call site").1[site as usize];
        assert!(calls >= 1 && objs >= 1);
        drop(chains);
        // SAFETY: the only reference, released (the count is multi-threaded now).
        unsafe { lean_dec_ref(o) };
        LOCAL.with(|l| l.flush());
        assert!(TOTALS.mt_dec.load(Ordering::Relaxed) > before);
    }
}
