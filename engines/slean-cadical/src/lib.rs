//! CaDiCaL in process (perf-sat track, spec 028 FR5): the solver Lean's `cadical` binary runs
//! (CaDiCaL 3.0.1, compiled from source by cadical-sys and linked into every toolchain binary with
//! Lean's bindings, src/runtime/cadical.cpp, ported in [`binding`]), driven exactly as that
//! binary's `main` (CaDiCaL's src/cadical.cpp,
//! MIT) drives it for `bv_decide`: options in command-line order, the proof traced to a file,
//! `read_dimacs` (which reserves the header's variables and clause ids, so the input clauses keep
//! the ids `1..=n` that Lean's checker reads), `solve`, the proof closed, the witness read with
//! `val`. Here the DIMACS problem is read from memory (`fmemopen`) and the LRAT proof written to
//! memory (`open_memstream`), so no process is spawned and no file is written or read.
//!
//! Tier 1 (SAFETY.md): calls into CaDiCaL's C++ API by its Itanium-ABI symbols (non-virtual member
//! functions: the object pointer first, then the arguments, as the C ABI passes them) and into
//! libc's stdio. The solver object is created by Lean's binding (`lean_cadical_solver_new`), whose
//! external object owns it (its finalizer deletes it), adopted as an [`lean_obj::Obj`].

pub mod app;
pub mod binding;
mod bridge;

// CaDiCaL's compiled library: nothing of the crate's Rust API is used (spec 028 DEC-3).
use cadical_sys as _;

use std::ffi::{CString, c_char, c_int, c_void};
use std::marker::PhantomData;

/// `CaDiCaL::Solver`, opaque.
#[repr(C)]
struct CSolver {
    _private: [u8; 0],
}

/// libc's `FILE`, opaque.
#[repr(C)]
struct CFile {
    _private: [u8; 0],
}

unsafe extern "C" {
    #[link_name = "_ZN7CaDiCaL6Solver9configureEPKc"]
    fn solver_configure(s: *mut CSolver, name: *const c_char) -> bool;
    #[link_name = "_ZN7CaDiCaL6Solver15set_long_optionEPKc"]
    fn solver_set_long_option(s: *mut CSolver, arg: *const c_char) -> bool;
    // `FILE` mangles as glibc's `struct _IO_FILE`, Darwin's `struct __sFILE` (spec 035 FR7),
    // and UCRT's `struct _iobuf` on Windows LLVM-MinGW (spec 035 FR11).
    #[cfg_attr(
        not(any(target_vendor = "apple", target_os = "windows")),
        link_name = "_ZN7CaDiCaL6Solver11trace_proofEP8_IO_FILEPKc"
    )]
    #[cfg_attr(
        target_vendor = "apple",
        link_name = "_ZN7CaDiCaL6Solver11trace_proofEP7__sFILEPKc"
    )]
    #[cfg_attr(
        target_os = "windows",
        link_name = "_ZN7CaDiCaL6Solver11trace_proofEP6_iobufPKc"
    )]
    fn solver_trace_proof(s: *mut CSolver, file: *mut CFile, name: *const c_char) -> bool;
    #[cfg_attr(
        not(any(target_vendor = "apple", target_os = "windows")),
        link_name = "_ZN7CaDiCaL6Solver11read_dimacsEP8_IO_FILEPKcRii"
    )]
    #[cfg_attr(
        target_vendor = "apple",
        link_name = "_ZN7CaDiCaL6Solver11read_dimacsEP7__sFILEPKcRii"
    )]
    #[cfg_attr(
        target_os = "windows",
        link_name = "_ZN7CaDiCaL6Solver11read_dimacsEP6_iobufPKcRii"
    )]
    fn solver_read_dimacs(
        s: *mut CSolver,
        file: *mut CFile,
        name: *const c_char,
        vars: *mut c_int,
        strict: c_int,
    ) -> *const c_char;
    #[link_name = "_ZN7CaDiCaL6Solver5solveEv"]
    fn solver_solve(s: *mut CSolver) -> c_int;
    // CaDiCaL 3: `val (int lit, bool use_default_value_for_declared_but_not_used_variable = true)`.
    #[link_name = "_ZN7CaDiCaL6Solver3valEib"]
    fn solver_val(s: *mut CSolver, lit: c_int, use_default: bool) -> c_int;
    #[link_name = "_ZN7CaDiCaL6Solver17close_proof_traceEb"]
    fn solver_close_proof_trace(s: *mut CSolver, print: bool);
    #[link_name = "_ZN7CaDiCaL6Solver9terminateEv"]
    fn solver_terminate(s: *mut CSolver);
    #[link_name = "_ZN7CaDiCaL6Solver9signatureEv"]
    fn solver_signature() -> *const c_char;

    #[cfg(unix)]
    fn fmemopen(buf: *mut c_void, size: usize, mode: *const c_char) -> *mut CFile;
    #[cfg(unix)]
    fn open_memstream(ptr: *mut *mut c_char, size: *mut usize) -> *mut CFile;
    #[cfg(unix)]
    fn free(p: *mut c_void);
    #[cfg(windows)]
    fn _open_osfhandle(osfhandle: isize, flags: c_int) -> c_int;
    #[cfg(windows)]
    fn _fdopen(fd: c_int, mode: *const c_char) -> *mut CFile;
    #[cfg(windows)]
    fn _close(fd: c_int) -> c_int;
    #[cfg(windows)]
    fn fwrite(ptr: *const c_void, size: usize, nmemb: usize, stream: *mut CFile) -> usize;
    #[cfg(windows)]
    fn fread(ptr: *mut c_void, size: usize, nmemb: usize, stream: *mut CFile) -> usize;
    #[cfg(windows)]
    fn fflush(stream: *mut CFile) -> c_int;
    #[cfg(windows)]
    fn rewind(stream: *mut CFile);
    #[cfg(windows)]
    fn _fseeki64(stream: *mut CFile, offset: i64, origin: c_int) -> c_int;
    #[cfg(windows)]
    fn _ftelli64(stream: *mut CFile) -> i64;
    fn fclose(f: *mut CFile) -> c_int;
}

/// On Windows, opens a temporary `FILE *` backed by a delete-on-close Win32 handle marked
/// `FILE_ATTRIBUTE_TEMPORARY` so the cache manager keeps small buffers in RAM and removes the file
/// automatically when `fclose` closes the stream (spec 028 DEC-3, spec 035 FR11).
#[cfg(windows)]
fn open_win_temp_stream() -> *mut CFile {
    use std::os::windows::ffi::OsStrExt;
    use std::sync::atomic::{AtomicU64, Ordering};
    use windows_sys::Win32::Foundation::{
        CloseHandle, GENERIC_READ, GENERIC_WRITE, INVALID_HANDLE_VALUE,
    };
    use windows_sys::Win32::Storage::FileSystem::{
        CREATE_ALWAYS, CreateFileW, FILE_ATTRIBUTE_TEMPORARY, FILE_FLAG_DELETE_ON_CLOSE,
        FILE_SHARE_DELETE, FILE_SHARE_READ, FILE_SHARE_WRITE,
    };
    const O_BINARY: c_int = 0x8000;
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let name = format!(
        "slean-cadical-{}-{}.tmp",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    );
    let wide: Vec<u16> = slean_base::env::temp_dir()
        .join(name)
        .as_os_str()
        .encode_wide()
        .chain(std::iter::once(0))
        .collect();
    // SAFETY: `wide` is a NUL-terminated UTF-16 path; on any failure after `CreateFileW`, the
    // handle or CRT descriptor is closed before returning null, so no resource leaks.
    unsafe {
        let handle = CreateFileW(
            wide.as_ptr(),
            GENERIC_READ | GENERIC_WRITE,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            std::ptr::null(),
            CREATE_ALWAYS,
            FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE,
            std::ptr::null_mut(),
        );
        if handle == INVALID_HANDLE_VALUE {
            return std::ptr::null_mut();
        }
        let fd = _open_osfhandle(handle as isize, O_BINARY);
        if fd < 0 {
            CloseHandle(handle);
            return std::ptr::null_mut();
        }
        let fp = _fdopen(fd, c"w+b".as_ptr());
        if fp.is_null() {
            _close(fd);
        }
        fp
    }
}

/// A proof trace being written to memory (`open_memstream` on Unix; temporary delete-on-close
/// stream on Windows): the stream and, on Unix, the buffer it grows.
struct MemStream {
    file: *mut CFile,
    /// Where `open_memstream` stores the buffer and its size; boxed so the addresses stay put.
    #[cfg(unix)]
    buf: Box<(*mut c_char, usize)>,
}

impl MemStream {
    #[cfg(unix)]
    fn open() -> Option<MemStream> {
        let mut buf = Box::new((std::ptr::null_mut(), 0usize));
        // SAFETY: both out-pointers point into `buf`, which outlives the stream (it is closed in
        // `finish` or `Drop` before `buf` goes).
        let file = unsafe { open_memstream(&mut buf.0, &mut buf.1) };
        (!file.is_null()).then_some(MemStream { file, buf })
    }

    #[cfg(windows)]
    fn open() -> Option<MemStream> {
        let file = open_win_temp_stream();
        (!file.is_null()).then_some(MemStream { file })
    }

    /// Closes the stream (flushing it) and returns its bytes.
    #[cfg(unix)]
    fn finish(mut self) -> Vec<u8> {
        self.close();
        let (p, n) = *self.buf;
        if p.is_null() {
            return Vec::new();
        }
        // SAFETY: after `fclose`, `open_memstream`'s buffer holds `n` valid bytes.
        let v = unsafe { std::slice::from_raw_parts(p as *const u8, n) }.to_vec();
        v
    }

    /// Reads the stream's bytes and closes it (deleting the temporary file).
    #[cfg(windows)]
    fn finish(mut self) -> Vec<u8> {
        const SEEK_END: c_int = 2;
        let mut out = Vec::new();
        if !self.file.is_null() {
            // SAFETY: `self.file` is an open read/write binary stream; we flush, measure its size,
            // rewind and read up to that many bytes before `self.close()` closes it.
            unsafe {
                fflush(self.file);
                if _fseeki64(self.file, 0, SEEK_END) == 0 {
                    let len = _ftelli64(self.file);
                    if len > 0 {
                        let len = len as usize;
                        rewind(self.file);
                        out.resize(len, 0);
                        let got = fread(out.as_mut_ptr() as *mut c_void, 1, len, self.file);
                        out.truncate(got);
                    }
                }
            }
            self.close();
        }
        out
    }

    fn close(&mut self) {
        if !self.file.is_null() {
            // SAFETY: a stream opened by `MemStream::open`, closed once (then nulled).
            unsafe { fclose(self.file) };
            self.file = std::ptr::null_mut();
        }
    }
}

impl Drop for MemStream {
    fn drop(&mut self) {
        self.close();
        #[cfg(unix)]
        // SAFETY: the buffer `open_memstream` allocated with `malloc` (or null), freed once.
        unsafe {
            free(self.buf.0 as *mut c_void);
        }
    }
}

/// A CaDiCaL solver (`CaDiCaL::Solver`), owned by a Lean external object.
pub struct Solver {
    /// Lean's external object owning the solver: dropping it deletes the solver. Declared before
    /// `proof`, so the solver (whose trace writes to the stream until it is deleted) goes first.
    _owner: lean_obj::Obj,
    raw: *mut CSolver,
    proof: Option<MemStream>,
}

/// The results of [`Solver::solve`]: CaDiCaL's codes.
pub const SATISFIABLE: i32 = 10;
pub const UNSATISFIABLE: i32 = 20;

/// The options cadical-sys's `QUIET` build of CaDiCaL leaves out (`QUTOPT`), with their ranges:
/// they govern messages only, and that build prints none.
const QUIET_OPTIONS: [(&str, i32); 2] = [("quiet", 1), ("verbose", 3)];

/// Whether `arg` sets one of [`QUIET_OPTIONS`] in its range, as Lean's CaDiCaL (built without
/// `QUIET`) parses a long option (`--name`, `--no-name`, `--name=<value>`, the value an integer,
/// `true` or `false`): such an option is accepted and changes nothing (spec 028 DEC-3).
pub fn quiet_option(arg: &str) -> bool {
    let Some(body) = arg.strip_prefix("--") else {
        return false;
    };
    let (name, value) = match body.split_once('=') {
        Some((n, v)) => (n, Some(v)),
        None => (body, None),
    };
    let (name, negated) = match name.strip_prefix("no-") {
        Some(n) if value.is_none() => (n, true),
        _ => (name, false),
    };
    let Some(&(_, max)) = QUIET_OPTIONS.iter().find(|(n, _)| *n == name) else {
        return false;
    };
    let v = match value {
        None => Some(if negated { 0 } else { 1 }),
        Some("true") => Some(1),
        Some("false") => Some(0),
        Some(v) => v.parse::<i32>().ok(),
    };
    v.is_some_and(|v| (0..=max).contains(&v))
}

/// Whether `name` is one of [`QUIET_OPTIONS`], with `v` in its range.
pub fn quiet_option_value(name: &str, v: i32) -> Option<bool> {
    QUIET_OPTIONS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|&(_, max)| (0..=max).contains(&v))
}

fn cstring(s: &str) -> CString {
    CString::new(s).unwrap_or_else(|_| CString::new("?").expect("no NUL"))
}

impl Solver {
    /// A fresh solver, in CaDiCaL's configuring state.
    pub fn new() -> Solver {
        // Lean's binding: an owned external object (reference count 1) whose data is a new
        // `CaDiCaL::Solver`.
        let raw_obj = binding::lean_cadical_solver_new();
        // SAFETY: a solver external, alive: its data is the solver.
        let raw = unsafe { slean_rt::lean::lean_get_external_data(raw_obj) } as *mut CSolver;
        // SAFETY: the reference just returned, given up to the handle.
        let obj: lean_obj::Obj = unsafe { lean_obj::ffi::from_raw(raw_obj) };
        Solver {
            _owner: obj,
            raw,
            proof: None,
        }
    }

    /// `solver->configure (name)` (a command line's `--<configuration>`).
    pub fn configure(&mut self, name: &str) -> bool {
        let name = cstring(name);
        // SAFETY: a live solver in its configuring state (its own REQUIRE checks the state);
        // the string outlives the call.
        unsafe { solver_configure(self.raw, name.as_ptr()) }
    }

    /// `solver->set_long_option (arg)` (a command line's `--name[=value]`), a [`quiet_option`]
    /// accepted as Lean's CaDiCaL accepts it (`bv_decide` passes `--quiet`).
    pub fn set_long_option(&mut self, arg: &str) -> bool {
        if quiet_option(arg) {
            return true;
        }
        let arg = cstring(arg);
        // SAFETY: as in `configure`.
        unsafe { solver_set_long_option(self.raw, arg.as_ptr()) }
    }

    /// `solver->trace_proof (file, name)` into memory: the proof (LRAT, binary or not by the
    /// options set so far) is collected until [`Solver::take_proof`].
    pub fn trace_proof_to_memory(&mut self) -> bool {
        let Some(stream) = MemStream::open() else {
            return false;
        };
        let name = cstring("<memory>");
        // SAFETY: a live solver in its configuring state; the stream stays open until the trace
        // is closed (`take_proof`, or the solver's own deletion before the stream: field order).
        let ok = unsafe { solver_trace_proof(self.raw, stream.file, name.as_ptr()) };
        self.proof = Some(stream);
        ok
    }

    /// `solver->read_dimacs (file, name, vars, strict)` on `dimacs`: the parse a command line's
    /// DIMACS path gets. Returns the maximum variable (`vars`) or the parser's error.
    pub fn read_dimacs(&mut self, dimacs: &[u8], strict: i32) -> Result<i32, String> {
        if dimacs.is_empty() {
            // `fmemopen` needs a non-empty buffer; a DIMACS problem has at least its header.
            return Err("empty DIMACS problem".into());
        }
        #[cfg(unix)]
        let mut copy = dimacs.to_vec();
        #[cfg(unix)]
        let file = {
            let mode = cstring("r");
            // SAFETY: `copy` outlives the stream (closed below); read-only mode.
            unsafe { fmemopen(copy.as_mut_ptr() as *mut c_void, copy.len(), mode.as_ptr()) }
        };
        #[cfg(windows)]
        let file = {
            let f = open_win_temp_stream();
            if !f.is_null() {
                // SAFETY: `f` is an open read/write binary stream; write `dimacs` and rewind it
                // for CaDiCaL's reader, closing on short write.
                unsafe {
                    let wrote = fwrite(dimacs.as_ptr() as *const c_void, 1, dimacs.len(), f);
                    if wrote != dimacs.len() || fflush(f) != 0 {
                        fclose(f);
                        return Err("can not write the DIMACS problem in memory".into());
                    }
                    rewind(f);
                }
            }
            f
        };
        if file.is_null() {
            return Err("can not open the DIMACS problem in memory".into());
        }
        let name = cstring("<memory>");
        let mut vars: c_int = 0;
        // SAFETY: a live solver in its configuring state; `file` is open; `vars` outlives the call.
        let err = unsafe { solver_read_dimacs(self.raw, file, name.as_ptr(), &mut vars, strict) };
        let err = (!err.is_null()).then(|| {
            // SAFETY: CaDiCaL's error message, a NUL-terminated string it keeps alive.
            unsafe { std::ffi::CStr::from_ptr(err) }
                .to_string_lossy()
                .into_owned()
        });
        // SAFETY: the stream opened above, closed once; CaDiCaL does not close files it was given.
        unsafe { fclose(file) };
        match err {
            Some(e) => Err(e),
            None => Ok(vars),
        }
    }

    /// A handle to run `solve` on another thread while this one watches it: borrows the solver
    /// mutably so nothing else uses it meanwhile.
    pub fn solving(&mut self) -> Solving<'_> {
        Solving {
            raw: self.raw,
            _solver: PhantomData,
        }
    }

    /// `solver->val (lit)`, after a satisfiable `solve`.
    pub fn val(&self, lit: i32) -> i32 {
        // SAFETY: a live solver; CaDiCaL checks its state and the literal.
        unsafe { solver_val(self.raw, lit, true) }
    }

    /// `solver->close_proof_trace (false)` and the proof traced since
    /// [`Solver::trace_proof_to_memory`].
    pub fn take_proof(&mut self) -> Vec<u8> {
        let Some(stream) = self.proof.take() else {
            return Vec::new();
        };
        // SAFETY: a live solver with an open proof trace (taken once, here).
        unsafe { solver_close_proof_trace(self.raw, false) };
        stream.finish()
    }
}

impl Default for Solver {
    fn default() -> Solver {
        Solver::new()
    }
}

/// [`Solver::solving`]'s handle: `solve` (on any thread) and `terminate` (from any thread).
pub struct Solving<'a> {
    raw: *mut CSolver,
    _solver: PhantomData<&'a mut Solver>,
}

// SAFETY: the handle holds the solver's mutable borrow, so the solver is used through it alone;
// it touches no Lean object, and CaDiCaL's solver is not tied to the thread that created it.
unsafe impl Send for Solving<'_> {}

impl<'a> Solving<'a> {
    /// A handle that terminates the search (`solver->terminate ()`), from any thread. It borrows
    /// the solver, not this handle, so the handle can move to the thread that runs `solve`.
    pub fn terminator(&self) -> Terminator<'a> {
        Terminator {
            raw: self.raw,
            _solving: PhantomData,
        }
    }

    /// `solver->solve ()`: [`SATISFIABLE`], [`UNSATISFIABLE`] or `0` (unknown: terminated).
    pub fn solve(&mut self) -> i32 {
        // SAFETY: a live solver used by this handle alone (see `Send`).
        unsafe { solver_solve(self.raw) }
    }
}

/// [`Solving::terminator`]'s handle.
#[derive(Clone, Copy)]
pub struct Terminator<'a> {
    raw: *mut CSolver,
    _solving: PhantomData<&'a ()>,
}

// SAFETY: `Solver::terminate` is CaDiCaL's asynchronous termination ("useful for interrupting a
// search from a different thread or a signal handler", cadical.hpp): it only raises a flag the
// search polls.
unsafe impl Send for Terminator<'_> {}
// SAFETY: as for `Send`.
unsafe impl Sync for Terminator<'_> {}

impl Terminator<'_> {
    pub fn terminate(&self) {
        // SAFETY: see `Sync`; the solver lives as long as the `Solving` handle this borrows.
        unsafe { solver_terminate(self.raw) }
    }
}

/// `CaDiCaL::Solver::signature ()`: the linked solver's name and version (`cadical-3.0.1`).
pub fn signature() -> String {
    // SAFETY: a static member function returning a pointer to a static NUL-terminated string.
    unsafe { std::ffi::CStr::from_ptr(solver_signature()) }
        .to_string_lossy()
        .into_owned()
}
