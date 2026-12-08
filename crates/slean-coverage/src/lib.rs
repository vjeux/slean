//! Function coverage for the oracle's test selection.
//!
//! `cargo xtask slean --coverage` compiles Lean's generated C (the implementation slean still
//! runs as compiled code) with `-fsanitize-coverage=func,trace-pc-guard,pc-table`: every
//! function's entry calls [`__sanitizer_cov_trace_pc_guard`] with its own guard, and the
//! compiler emits a table of the functions' addresses in guard order. This crate, linked only
//! into that build (the `coverage` feature of `slean-cli` and `slean-lake`), records which
//! guards fired; at exit, when `SLEAN_COVERAGE_DIR` is set, it writes `exe <path>` and the reached functions'
//! offsets from the executable's load address to `<dir>/<pid>.cov`, one hexadecimal offset per
//! line. The oracle maps offsets to symbols with the binary's symbol table, symbols to Lean
//! modules, and modules to the tests that reach them (`cargo xtask oracle coverage`).
//!
//! Each guard fires at most once: the first call records it and zeroes the guard, so later
//! calls return at once.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicUsize, Ordering};

/// One flag per guard (index 0 unused: a zero guard means "already recorded").
static HITS: OnceLock<Box<[AtomicU8]>> = OnceLock::new();
/// Guards numbered so far.
static GUARDS: AtomicU32 = AtomicU32::new(0);
/// The table of `(function address, flags)` pairs, in guard order.
static PCS_BEGIN: AtomicUsize = AtomicUsize::new(0);
static PCS_END: AtomicUsize = AtomicUsize::new(0);
static REGISTERED: AtomicBool = AtomicBool::new(false);

/// Upper bound on guards (one per instrumented function; Lean's libraries have about 300k).
const MAX_GUARDS: usize = 4 << 20;

fn hits() -> &'static [AtomicU8] {
    HITS.get_or_init(|| (0..MAX_GUARDS).map(|_| AtomicU8::new(0)).collect())
}

/// Numbers the guards of one module (the executable is one module: the linker merges the
/// sections of all objects).
///
/// # Safety
/// Called by the instrumented code's constructors with the bounds of a guard array.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __sanitizer_cov_trace_pc_guard_init(start: *mut u32, stop: *mut u32) {
    if start == stop || unsafe { *start } != 0 {
        return;
    }
    let n = unsafe { stop.offset_from(start) } as u32;
    let first = GUARDS.fetch_add(n, Ordering::Relaxed) + 1;
    for i in 0..n {
        let idx = first + i;
        unsafe { *start.add(i as usize) = if (idx as usize) < MAX_GUARDS { idx } else { 0 } };
    }
    if !REGISTERED.swap(true, Ordering::Relaxed) {
        unsafe { libc::atexit(dump) };
    }
}

/// Records the table of function addresses that parallels the guards.
///
/// # Safety
/// Called by the instrumented code's constructors with the bounds of the table.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __sanitizer_cov_pcs_init(begin: *const usize, end: *const usize) {
    // One module: keep the first table (a second would be another DSO's).
    if PCS_BEGIN.load(Ordering::Relaxed) == 0 {
        PCS_BEGIN.store(begin as usize, Ordering::Relaxed);
        PCS_END.store(end as usize, Ordering::Relaxed);
    }
}

/// A function was entered.
///
/// # Safety
/// Called by the instrumented code with its guard.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __sanitizer_cov_trace_pc_guard(guard: *mut u32) {
    let idx = unsafe { *guard };
    if idx == 0 {
        return;
    }
    unsafe { *guard = 0 };
    hits()[idx as usize].store(1, Ordering::Relaxed);
}

/// The executable's load address (its symbol table's offsets are relative to it).
fn load_base() -> usize {
    let mut info: libc::Dl_info = unsafe { std::mem::zeroed() };
    let f: extern "C" fn() = dump;
    if unsafe { libc::dladdr(f as *const libc::c_void, &mut info) } != 0 {
        info.dli_fbase as usize
    } else {
        0
    }
}

extern "C" fn dump() {
    let Some(dir) = std::env::var_os("SLEAN_COVERAGE_DIR") else {
        return;
    };
    let (begin, end) = (
        PCS_BEGIN.load(Ordering::Relaxed),
        PCS_END.load(Ordering::Relaxed),
    );
    if begin == 0 {
        return;
    }
    let base = load_base();
    // Guard i (from 1) ↔ table entry i - 1, a pair (address, flags).
    let table = unsafe {
        std::slice::from_raw_parts(begin as *const usize, (end - begin) / size_of::<usize>())
    };
    let n = (GUARDS.load(Ordering::Relaxed) as usize).min(MAX_GUARDS - 1);
    let hits = hits();
    // The executable first (slean and slean's lake are different binaries), then the offsets.
    let exe = std::env::current_exe()
        .map(|p| p.to_string_lossy().to_string())
        .unwrap_or_default();
    let mut out = format!("exe {exe}\n");
    for idx in 1..=n {
        if hits[idx].load(Ordering::Relaxed) == 0 {
            continue;
        }
        if let Some(&pc) = table.get(2 * (idx - 1)) {
            out.push_str(&format!("{:x}\n", pc.wrapping_sub(base)));
        }
    }
    let dir = std::path::PathBuf::from(dir);
    let _ = std::fs::create_dir_all(&dir);
    let _ = std::fs::write(dir.join(format!("{}.cov", std::process::id())), out);
}
