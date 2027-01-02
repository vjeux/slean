//! Object lifetime (deletion, persistence, multi-threading marks), panics, arrays, scalar arrays,
//! thunks, external classes and once-cells. Ported from `src/runtime/object.cpp` and parts of
//! `src/runtime/io.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::frame::{AsObj as _, Borrowed, Owned};
use crate::lean::*;
use core::ffi::{c_char, c_void};
use core::sync::atomic::{AtomicPtr, Ordering};
use std::io::Write;
use std::sync::atomic::AtomicBool;

// The `unsafe` blocks of this file rely on `lean.h`'s object model, cited as O1-O4:
// O1. A non-scalar `*mut lean_object` points to a live object whose header (`m_rc`, `m_cs_sz`,
//     `m_other`, `m_tag`) gives its kind and layout: a constructor (tag up to `LeanMaxCtorTag`)
//     holds `m_other` object fields, then its scalars; the other kinds (arrays, scalar arrays,
//     strings, closures, thunks, refs, tasks, promises, externals, mpz numbers) have their
//     `lean.h` structs.
// O2. Ownership: an owned argument (`lean_obj_arg`) is consumed exactly once (passed on, stored
//     or released); a borrowed one (`b_lean_obj_arg`) is neither released nor stored without an
//     inc.
// O3. Reference counts: `m_rc > 0` is single-threaded (plain updates), `< 0` multi-threaded
//     (atomic updates), `0` persistent (neither counted nor freed).
// O4. An object whose count reaches zero is reachable by nobody else: its fields are released
//     and its block goes back to the allocator its kind and size name.

// ---------------------------------------------------------------------------------------------
// Panics

static EXIT_ON_PANIC: AtomicBool = AtomicBool::new(false);
static PANIC_MESSAGES: AtomicBool = AtomicBool::new(true);

/// Whether a panic ends the process (`LEAN_ABORT_ON_PANIC`). (Asked when memory has run out, too.)
pub(crate) fn should_abort_on_panic() -> bool {
    slean_base::env::LEAN_ABORT_ON_PANIC.is_set_without_memory()
}

fn abort_on_panic() {
    if should_abort_on_panic() {
        slean_base::panic::abort();
    }
}

/// Writes directly to the standard error (file descriptor 2), bypassing Lean's (redirectable)
/// stderr stream: the bound session's own when it captured one (spec 044 FR7).
pub(crate) fn raw_stderr(bytes: &[u8]) {
    // spec 044 FR7: a session's standard error is its own
    if crate::session::write_stderr(bytes) {
        return;
    }
    let _ = std::io::stderr().write_all(bytes);
}

/// Writes `bytes` as Lean's runtime writes to `std::cerr`: the C library's `stdout` flushed first
/// (`std::cerr` is tied to `std::cout`, which shares `stdout`'s buffer), so output merged from both
/// streams keeps the order of the writes (spec 010 FR15: under `-Dprofiler=true` the cumulative
/// profiling times came before every buffered "took" line of stdout), and an abort that follows
/// loses none of it.
pub(crate) fn cerr(bytes: &[u8]) {
    crate::io::flush_std_streams();
    raw_stderr(bytes);
}

/// `lean_internal_panic` as a Rust function (usable without the `abi` feature). Lean's runtime
/// writes the message with `fprintf`, which flushes nothing: what `stdout` buffers comes after it,
/// written as the process exits (spec 010 FR15). In a session it ends the session (spec 044 FR10).
pub fn internal_panic(msg: &[u8]) -> ! {
    slean_base::crash::note("INTERNAL PANIC", msg);
    let message = [b"INTERNAL PANIC: ", msg, b"\n"].concat();
    crate::stop::stop(internal_panic_end(), &message);
    if crate::ending::first_to_say() {
        raw_stderr(&message);
    }
    abort_on_panic();
    crate::ending::after_streams(1)
}

/// spec 017 FR74: ends the run where the file `path`, a module's, is found damaged once nobody can be given an error any
/// more: what an import leaves to be read later was opened and checked, and still says something that can't be. What's wrong
/// with it, by its name, and exit code 1, as an import ends that finds it at once; no panic, since nothing of slean's is wrong.
/// In a session it ends the session (spec 044 FR10).
pub fn damaged(path: &std::path::Path, what: &str) -> ! {
    let message = format!("error: failed to read '{}': {what}\n", path.display());
    crate::ending::run_fails(message.as_bytes())
}

/// How Lean's process ends after an internal panic.
pub(crate) fn internal_panic_end() -> crate::stop::Stop {
    if should_abort_on_panic() {
        crate::stop::ABORTED
    } else {
        crate::stop::Stop::Exit(1)
    }
}

/// `src/library/llvm.cpp` as `__FILE__` names it in Lean's release builds (their CI checkout).
/// (Spelled in pieces: submissions may not add home-directory paths.)
const RELEASE_LLVM_CPP: &str = concat!("/ho", "me/runner/work/lean4/lean4/src/library/llvm.cpp");

/// An LLVM binding (`Lean.LLVM.*`) as Lean's release builds it, without LLVM: `src/library/llvm.cpp`'s
/// `lean_always_assert(false && "...")` at `line` reports the violation (`std::cerr`, so the C
/// library's `stdout` is flushed first), then its `lean_unreachable()` throws `unreachable_reached`.
/// Who takes that: [`slean_base::panic::uncaught`]. slean-compiler-ir's natives for the bindings call it.
pub fn llvm_unavailable(line: u32) -> ! {
    crate::reporting::before_the_end();
    cerr(
        format!(
            "LEAN ASSERTION VIOLATION\nFile: {RELEASE_LLVM_CPP}\nLine: {line}\nfalse && (\"Please build a version of Lean4 with -DLLVM=ON to invoke \" \"the LLVM backend function.\")\n"
        )
        .as_bytes(),
    );
    slean_base::panic::uncaught(
        "lean::unreachable_reached",
        "'unreachable' code was reached",
    )
}

/// The panic of a program's or a library's code whose `case` doesn't name the value it gets (spec 015 FR40).
const INCOMPLETE_CASE: &[u8] = b"incomplete case";

/// What that panic does first in a process with an interpreter ([`on_incomplete_case`]).
static RAISE_INCOMPLETE_CASE: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// Has `raise` called before the panic of an incomplete case, as the process starts: it raises the interpreter's error
/// where an evaluation is there to take it, for a library that `lean` has loaded, and returns elsewhere.
pub fn on_incomplete_case(raise: fn()) {
    let _ = RAISE_INCOMPLETE_CASE.set(raise);
}

/// `lean_internal_panic` of `lean.h`: the C entry; Rust code calls `internal_panic`.
#[abi]
pub unsafe extern "C-unwind" fn lean_internal_panic(msg: *const c_char) -> ! {
    // SAFETY: `msg` is a NUL-terminated string (the caller's contract).
    let msg = unsafe { core::ffi::CStr::from_ptr(msg) }.to_bytes();
    if msg == INCOMPLETE_CASE
        && let Some(raise) = RAISE_INCOMPLETE_CASE.get()
    {
        raise();
    }
    internal_panic(msg)
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_out_of_memory() -> ! {
    crate::alloc::size_too_big()
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_unreachable() -> ! {
    internal_panic(b"unreachable code has been reached")
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_rc_overflow() -> ! {
    internal_panic(b"reference counter overflowed")
}

#[abi]
pub extern "C-unwind" fn lean_internal_panic_overflow() -> ! {
    internal_panic(b"integer overflow in runtime computation")
}

/// Reports a failed `assert` in C code compiled without `NDEBUG`.
#[abi]
pub unsafe extern "C-unwind" fn lean_notify_assert(
    file: *const c_char,
    line: i32,
    cond: *const c_char,
) {
    // SAFETY: `file` and `cond` are NUL-terminated strings (`assert`'s expansion passes
    // `__FILE__` and the stringized condition).
    let (file, cond) = unsafe {
        (
            core::ffi::CStr::from_ptr(file),
            core::ffi::CStr::from_ptr(cond),
        )
    };
    raw_stderr(
        format!(
            "{}:{}: assertion violation: {}\n",
            file.to_string_lossy(),
            line,
            cond.to_string_lossy()
        )
        .as_bytes(),
    );
    slean_os::abort();
}

#[abi]
pub extern "C-unwind" fn lean_set_exit_on_panic(flag: bool) {
    EXIT_ON_PANIC.store(flag, Ordering::Relaxed);
}

/// `setExitOnPanic (exit : Bool) : BaseIO Unit`
#[abi(frame)]
pub fn lean_internal_set_exit_on_panic(exit: u8) {
    crate::observe::outside();
    // (a panic of any run would end all that share its process)
    if crate::runs::own_process("an exit on panic", "ends on a panic").is_err() {
        return;
    }
    EXIT_ON_PANIC.store(exit != 0, Ordering::Relaxed);
}

#[abi]
pub extern "C-unwind" fn lean_set_panic_messages(flag: bool) {
    PANIC_MESSAGES.store(flag, Ordering::Relaxed);
}

fn panic_eprintln(line: &[u8], force_stderr: bool) {
    slean_base::step::spoils("a panic's message");
    if force_stderr || EXIT_ON_PANIC.load(Ordering::Relaxed) || should_abort_on_panic() {
        // If we are about to kill the process, we should skip the Lean stderr buffer. `std::cerr`,
        // as in Lean: `stdout` is flushed first, since an abort would lose what it buffers.
        cerr(&[line, b"\n"].concat());
    } else {
        // SAFETY: a fresh string passed owned to Lean's stderr printer.
        unsafe { crate::io::io_eprintln(crate::string::mk_string_from_bytes(line)) };
    }
}

/// A demangler of backtrace lines, `lean_demangle_bt_line_cstr`'s (the `@[export]` of
/// `Lean.Compiler.NameDemangling`, which slean-lean ports and registers at startup): the line with
/// its symbol made readable (`String.Slice.pos! [boxed]+0x8b`), `None` when it holds no Lean
/// symbol.
pub type BacktraceDemangler = fn(&str) -> Option<String>;

static BACKTRACE_DEMANGLER: slean_base::sync::OnceLock<BacktraceDemangler> =
    slean_base::sync::OnceLock::new();

/// Sets the [`BacktraceDemangler`] a panic's backtrace goes through (once; later calls do nothing).
pub fn set_backtrace_demangler(demangle: BacktraceDemangler) {
    let _ = BACKTRACE_DEMANGLER.set(demangle);
}

/// One frame as object.cpp's `print_backtrace` prints it: through the demangler unless
/// `raw` (`LEAN_BACKTRACE_RAW` set), else as `backtrace_symbols` wrote it (also when the demangler
/// finds no Lean symbol, its `""`).
pub fn backtrace_line(line: &[u8], raw: bool) -> std::borrow::Cow<'_, [u8]> {
    if !raw
        && let Some(demangle) = BACKTRACE_DEMANGLER.get()
        && let Some(d) = demangle(&String::from_utf8_lossy(line))
        && !d.is_empty()
    {
        return std::borrow::Cow::Owned(d.into_bytes());
    }
    std::borrow::Cow::Borrowed(line)
}

/// What `backtrace_symbols` says of `address`: the file it's in, its symbol and itself. The C library looks through all
/// the file's symbols, 1 ms in slean's own, and holds the dynamic linker's lock meanwhile.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn symbol_line(address: *mut c_void) -> Option<Vec<u8>> {
    // SAFETY: one address; null or one malloc'd block with one NUL-terminated string, read then freed once.
    unsafe {
        let symbols = libc::backtrace_symbols(&address, 1);
        if symbols.is_null() {
            return None;
        }
        let line = core::ffi::CStr::from_ptr(*symbols).to_bytes().to_vec();
        libc::free(symbols.cast());
        Some(line)
    }
}

/// spec 010 FR82: [`symbol_line`], asked once for each address in slean's own file, which is never unloaded. A
/// module of a `lake build` that panicked again and again kept every other thread waiting that looked a symbol up.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn frame_line(address: *mut c_void) -> Option<std::sync::Arc<[u8]>> {
    type Lines = std::collections::BTreeMap<usize, std::sync::Arc<[u8]>>;
    static OWN: slean_base::sync::Mutex<Lines> = slean_base::sync::Mutex::new(Lines::new());
    static OWN_FILE: slean_base::sync::OnceLock<Option<Vec<u8>>> =
        slean_base::sync::OnceLock::new();
    let own = || OWN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(line) = own().get(&address.addr()) {
        return Some(line.clone());
    }
    // `file(symbol+0x12) [0x3456]`
    let file = |line: Vec<u8>| Some(line[..line.iter().rposition(|b| *b == b'(')?].to_vec());
    let line = symbol_line(address)?;
    let own_file = OWN_FILE.get_or_init(|| file(symbol_line(frame_line as *mut c_void)?));
    let is_own = own_file.is_some() && file(line.clone()) == *own_file;
    let line = std::sync::Arc::from(line);
    if is_own {
        own().insert(address.addr(), std::sync::Arc::clone(&line));
    }
    Some(line)
}

/// object.cpp's `print_backtrace`, where it has one (`__GLIBC__ || __APPLE__`): the native stack's
/// frames, each through [`backtrace_line`], at most 100. (Lean's `...` after a cut stack never
/// prints: it compares the number of frames with its buffer's size in bytes.)
fn print_backtrace(force_stderr: bool) {
    #[cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos"))]
    let frames = {
        let mut buf = [core::ptr::null_mut::<c_void>(); 100];
        // SAFETY: `backtrace` fills at most `buf.len()` frames.
        // fits: an array of 100 entries
        let n = unsafe { libc::backtrace(buf.as_mut_ptr(), buf.len() as i32) };
        buf.into_iter().take(n as usize)
    };
    #[cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos"))]
    let raw = slean_base::env::LEAN_BACKTRACE_RAW.is_set();
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    for line in frames.filter_map(frame_line) {
        panic_eprintln(&backtrace_line(&line, raw), force_stderr);
    }
    // (there each line begins with the frame's number)
    #[cfg(target_os = "macos")]
    // SAFETY: `backtrace_symbols` returns null or one malloc'd block with a NUL-terminated string for each
    // address, read then freed once.
    unsafe {
        let frames: Vec<_> = frames.collect();
        // fits: at most 100
        let symbols = libc::backtrace_symbols(frames.as_ptr(), frames.len() as i32);
        if !symbols.is_null() {
            for i in 0..frames.len() {
                let line = core::ffi::CStr::from_ptr(*symbols.add(i)).to_bytes();
                panic_eprintln(&backtrace_line(line, raw), force_stderr);
            }
            libc::free(symbols.cast());
        }
    }
    #[cfg(not(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos")))]
    panic_eprintln(b"(stack trace unavailable)", force_stderr);
}

fn lean_panic_impl(msg: &[u8], force_stderr: bool) {
    if should_abort_on_panic() || EXIT_ON_PANIC.load(Ordering::Relaxed) {
        crate::reporting::before_the_end();
    }
    if PANIC_MESSAGES.load(Ordering::Relaxed) {
        crate::panics::says();
        crate::observe::outside();
        panic_eprintln(msg, force_stderr);
        // (elsewhere, on Windows, object.cpp has a panic print its message alone)
        #[cfg(any(all(target_os = "linux", target_env = "gnu"), target_os = "macos"))]
        if slean_base::env::LEAN_BACKTRACE.get().as_deref() != Some(std::ffi::OsStr::new("0")) {
            panic_eprintln(b"backtrace:", force_stderr);
            print_backtrace(force_stderr);
        }
    }
    abort_on_panic();
    if EXIT_ON_PANIC.load(Ordering::Relaxed) {
        crate::stop::stop(crate::stop::Stop::Exit(1), b"");
        crate::ending::after_streams(1)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_panic(msg: *const c_char, force_stderr: bool) {
    lean_panic_impl(
        // SAFETY: `msg` is a NUL-terminated string (the caller's contract).
        unsafe { core::ffi::CStr::from_ptr(msg) }.to_bytes(),
        force_stderr,
    )
}

/// `panicCore msg` with the default value `default_val`: the panic reported (and the process
/// ended, as configured), `default_val` returned.
fn panic_fn(default_val: Owned, msg: Owned) -> Owned {
    lean_panic_impl(msg.borrow().str_bytes().unwrap_or_default(), false);
    default_val
}

#[abi(frame)]
pub fn lean_panic_fn(default_val: Owned, msg: Owned) -> Owned {
    panic_fn(default_val, msg)
}

#[abi(frame)]
pub fn lean_panic_fn_borrowed(default_val: Borrowed<'_>, msg: Owned) -> Owned {
    panic_fn(default_val.to_owned(), msg)
}

#[abi(frame)]
pub fn lean_sorry(_unit: u8) -> Owned {
    internal_panic(b"executed 'sorry'")
}

// ---------------------------------------------------------------------------------------------
// Object sizes and deallocation

#[abi(frame)]
pub fn lean_object_byte_size(o: Borrowed<'_>) -> usize {
    o.byte_size().0
}

#[abi(frame)]
pub fn lean_object_data_byte_size(o: Borrowed<'_>) -> usize {
    o.byte_size().1
}

#[abi]
pub unsafe extern "C-unwind" fn lean_free_object(o: *mut lean_object) {
    // SAFETY: O4: `o` is dead (the caller's contract); its kind and size name its allocator.
    unsafe {
        match lean_ptr_tag(o) {
            LeanArray => crate::alloc::dealloc(o, lean_array_byte_size(o)),
            LeanScalarArray => crate::alloc::dealloc(o, lean_sarray_byte_size(o)),
            LeanString => crate::alloc::dealloc(o, lean_string_byte_size(o)),
            LeanClosure => crate::alloc::dealloc(o, lean_closure_byte_size(o)),
            LeanMPZ => crate::nat::free_mpz(o),
            _ => lean_free_small_object(o),
        }
    }
}

// The deletion worklist threads objects through their (dead) `m_rc` and `m_cs_sz` fields: the
// pointer goes in the low 48 bits, `m_other`/`m_tag` (bytes 6 and 7) are preserved.

#[inline(always)]
unsafe fn get_next(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: O4: `o` is a dead object on the worklist; its first 8 bytes (the header) hold the
    // link.
    unsafe { ((o as *const u64).read() & 0x0000_ffff_ffff_ffff) as *mut lean_object }
}

#[inline(always)]
unsafe fn set_next(o: *mut lean_object, n: *mut lean_object) {
    // SAFETY: as `get_next`; the tag bytes are kept.
    unsafe {
        let p = o as *mut u64;
        p.write((p.read() & 0xffff_0000_0000_0000) | n as u64);
    }
}

#[inline(always)]
unsafe fn push_back(todo: &mut *mut lean_object, v: *mut lean_object) {
    // SAFETY: O4: `v` is dead (its count reached zero), so its header is the worklist's.
    unsafe { set_next(v, *todo) };
    *todo = v;
}

#[inline(always)]
unsafe fn dec_todo(o: *mut lean_object, todo: &mut *mut lean_object) {
    if lean_is_scalar(o) || slean_os::late::is_late(o.addr()) {
        return;
    }
    // SAFETY: O3: a field of a dead object is released by the rule of its count (plain, atomic, or
    // none when persistent); one reaching zero joins the worklist (O4).
    unsafe {
        let rc = lean_internal_get_rc(o);
        if rc > 1 {
            lean_internal_set_rc(o, rc - 1);
        } else if rc == 1 {
            push_back(todo, o);
        } else if lean_is_never_freed(o) {
        } else if lean_rc_atomic(o).fetch_add(1, Ordering::AcqRel) == -1 {
            push_back(todo, o);
        }
    }
}

thread_local! {
    /// What died while this thread held up every free, and ends behind that ([`put_aside`]), the last one first, linked as a worklist is.
    static ASIDE: core::cell::Cell<*mut lean_object> = const { core::cell::Cell::new(core::ptr::null_mut()) };
}

/// Whether the dead promise `p` was resolved: its end sets nothing free then, and what it gave may lie in a file's region.
unsafe fn is_resolved(p: *mut lean_object) -> bool {
    // SAFETY: O4, T4: the dead promise, which nobody else has, still has its reference to its task.
    unsafe {
        !(*(*lean_to_promise(p)).m_result)
            .m_value
            .load(Ordering::Acquire)
            .is_null()
    }
}

/// Whether the dead external object `o` is one of the runtime's whose end can wait for somebody: a handle of the event loop's, for the loop, which may be
/// running the program's code; and a file's, which writes what it holds into a pipe, say, for whoever reads that.
unsafe fn its_end_may_wait(o: *mut lean_object) -> bool {
    // SAFETY: O4: `o` still has its class.
    unsafe { crate::uv::is_the_loop_s(o) || crate::io::is_a_file_s(o) }
}

/// spec 003 FR17: `o` dies while this thread holds up every free (`slean_base::regions::is_read`), and ends once the thread is through: a promise that
/// nobody resolved, whose end runs the program's code, a `sync` task that waited for it; or a handle whose end waits for somebody
/// ([`its_end_may_wait`]). Either may wait for a free. (Neither lies in a region, nor does what it has, whatever is freed until then. Another
/// external object's end stays where it is: what that has may lie in one.)
#[cold]
unsafe fn put_aside(o: *mut lean_object) {
    slean_base::regions::once_given_back(end_those_aside);
    // SAFETY: O4: `o` is dead, so its header is a worklist's.
    ASIDE.with(|aside| unsafe { set_next(o, aside.replace(o)) });
}

/// What this thread put aside ends now, the first one first.
fn end_those_aside() {
    let mut last = ASIDE.replace(core::ptr::null_mut());
    let mut first = core::ptr::null_mut();
    // SAFETY: O4: they're dead, and this list's alone; each is freed once, its link read before that.
    unsafe {
        while !last.is_null() {
            let before = get_next(last);
            push_back(&mut first, last);
            last = before;
        }
        while !first.is_null() {
            let next = get_next(first);
            del(first);
            first = next;
        }
    }
}

#[inline(never)]
unsafe fn lean_del_core_other(
    o: *mut lean_object,
    tag: u8,
    mut todo: *mut lean_object,
) -> *mut lean_object {
    // SAFETY: O1, O4: `o` is dead and of kind `tag`: its object fields go to the worklist, its
    // block back to its allocator (tasks and promises to the task manager, externals through
    // their class's finalizer).
    unsafe {
        match tag {
            LeanClosure => {
                let it = lean_closure_arg_cptr(o);
                for i in 0..lean_closure_num_fixed(o) as usize {
                    dec_todo(*it.add(i), &mut todo);
                }
                crate::alloc::dealloc(o, lean_closure_byte_size(o));
            }
            LeanArray => {
                let (it, n) = (lean_array_cptr(o), lean_array_size(o));
                if n >= LARGE {
                    return free_large(o, todo);
                }
                for i in 0..n {
                    dec_todo(*it.add(i), &mut todo);
                }
                crate::alloc::dealloc(o, lean_array_byte_size(o));
            }
            LeanScalarArray => crate::alloc::dealloc(o, lean_sarray_byte_size(o)),
            LeanString => crate::alloc::dealloc(o, lean_string_byte_size(o)),
            LeanThunk => {
                let t = lean_to_thunk(o);
                let c = (*t).m_closure.load(Ordering::Relaxed);
                if !c.is_null() {
                    dec_todo(c, &mut todo);
                }
                let v = (*t).m_value.load(Ordering::Relaxed);
                if !v.is_null() {
                    dec_todo(v, &mut todo);
                }
                lean_free_small_object(o);
            }
            LeanRef => {
                let v = (*lean_to_ref(o)).m_value;
                if !v.is_null() {
                    dec_todo(v, &mut todo);
                }
                lean_free_small_object(o);
            }
            LeanPromise if slean_base::regions::is_read() && !is_resolved(o) => put_aside(o),
            LeanTask | LeanPromise => {
                let kept = match tag {
                    LeanTask => crate::task::deactivate_task(lean_to_task(o)),
                    _ => crate::task::deactivate_promise(lean_to_promise(o)),
                };
                if !kept.is_null() {
                    dec_todo(kept, &mut todo);
                }
            }
            LeanExternal if slean_base::regions::is_read() && its_end_may_wait(o) => put_aside(o),
            LeanExternal => {
                let e = lean_to_external(o);
                if let Some(fin) = (*(*e).m_class).m_finalize {
                    fin((*e).m_data);
                }
                lean_free_small_object(o);
            }
            _ => lean_internal_panic_unreachable(),
        }
    }
    todo
}

#[inline(always)]
unsafe fn lean_del_core(o: *mut lean_object, mut todo: *mut lean_object) -> *mut lean_object {
    // SAFETY: O1, O4: `o` is dead: a constructor's object fields go to the worklist and its small
    // block back to the heap, and so does a big number's; other kinds go to `lean_del_core_other`.
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag <= LeanMaxCtorTag {
            let it = lean_ctor_obj_cptr(o);
            for i in 0..lean_ctor_num_objs(o) as usize {
                dec_todo(*it.add(i), &mut todo);
            }
            lean_free_small_object(o);
            todo
        } else if tag == LeanMPZ {
            crate::nat::free_mpz(o);
            todo
        } else {
            lean_del_core_other(o, tag, todo)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_inc_ref_huge_n(o: *mut lean_object, mut n: usize) {
    // SAFETY: O3: a single-threaded count is updated in place (sticking at the overflow mark), a
    // multi-threaded one atomically in chunks the atomic can take.
    unsafe {
        if lean_is_st(o) {
            let rc = lean_internal_get_rc(o);
            if n > (i32::MAX - rc) as usize {
                lean_internal_set_rc(o, LEAN_RC_STUCK_ST);
            } else {
                // fits: at most `i32::MAX - rc` (checked above)
                lean_internal_set_rc(o, rc + n as i32);
            }
        } else {
            while n > 0 && lean_is_unstuck_mt(o) {
                let chunk = n.min(LEAN_RC_INC_MAX);
                // fits: at most `LEAN_RC_INC_MAX`, an `i32`
                lean_rc_atomic(o).fetch_sub(chunk as i32, Ordering::Relaxed);
                n -= chunk;
            }
        }
    }
}

/// spec 010 FR1: the release of an object's last single-threaded reference or of a
/// multi-threaded one. A multi-threaded release that is not the last (most of them: 3.5 M of 6.5 M
/// calls compiling `Mathlib.Algebra.Group.Basic`) returns without having saved a register: freeing
/// what an object alone reaches, and the census, are calls of their own. So does the release of a
/// constructor that alone reaches nothing (FR29): a boxed number, a pair of things that others hold,
/// too. It's freed here, without the worklist.
#[abi]
pub unsafe extern "C-unwind" fn lean_dec_ref_cold(o: *mut lean_object) {
    // SAFETY: O3, O4: `o` is freed only when this release took its count to zero (exclusive, or
    // the atomic decrement saw the last reference).
    unsafe {
        let rc = lean_internal_get_rc(o);
        if rc != 1 {
            // `lean_is_never_freed`, of the count read
            if (rc as u32) <= (LEAN_RC_STICKY_DROP as u32) {
                return;
            }
            let last = lean_rc_atomic(o).fetch_add(1, Ordering::AcqRel) == -1;
            if crate::rc_census::on() {
                return census_release(o, Some(last));
            }
            if !last {
                return;
            }
        } else if crate::rc_census::on() {
            return census_release(o, None);
        }
        if lean_ptr_tag(o) > LeanMaxCtorTag {
            return del(o);
        }
        let it = lean_ctor_obj_cptr(o);
        for i in 0..lean_ctor_num_objs(o) as usize {
            let field = *it.add(i);
            if lean_is_scalar(field) {
                continue;
            }
            match lean_internal_get_rc(field) {
                0 => {}
                rc if rc > 1 => lean_internal_set_rc(field, rc - 1),
                _ => return del_from(o, i),
            }
        }
        lean_free_small_object(o)
    }
}

/// [`lean_dec_ref_cold`] with the census on: the release noted (`last`, of a multi-threaded one),
/// then the object freed if it was the last.
///
/// # Safety
/// As [`del`] when the release was the last.
#[cold]
#[inline(never)]
unsafe fn census_release(o: *mut lean_object, mt: Option<bool>) {
    let last = match mt {
        Some(last) => {
            // SAFETY: `o`'s header, read right after this thread's release of it, before `del`
            // frees it when the release was the last (the census's read where it always was).
            unsafe { crate::rc_census::mt_release(o, last) };
            last
        }
        None => {
            crate::rc_census::st_last();
            true
        }
    };
    if last {
        // SAFETY: the last reference, released (the caller's contract).
        unsafe { del(o) }
    }
}

/// Frees `o`, whose count reached zero, and what it alone reached, with a worklist.
///
/// # Safety
/// `o` is dead: its last reference was released.
#[inline(never)]
unsafe fn del(o: *mut lean_object) {
    // SAFETY: the caller's contract.
    unsafe { del_all(o, core::ptr::null_mut()) }
}

/// [`del`] of the constructor `o`, whose first `from` objects are released.
#[inline(never)]
unsafe fn del_from(o: *mut lean_object, from: usize) {
    // SAFETY: O4: `o` is dead (the caller's contract); each of its other objects is released once.
    unsafe {
        let mut todo: *mut lean_object = core::ptr::null_mut();
        let it = lean_ctor_obj_cptr(o);
        for i in from..lean_ctor_num_objs(o) as usize {
            dec_todo(*it.add(i), &mut todo);
        }
        lean_free_small_object(o);
        if !todo.is_null() {
            let next = get_next(todo);
            del_all(todo, next);
        }
    }
}

/// Frees `o`, what's on the worklist `todo`, and what they alone reached.
///
/// # Safety
/// They are dead.
#[inline(always)]
unsafe fn del_all(mut o: *mut lean_object, mut todo: *mut lean_object) {
    // SAFETY: O4: they are dead (the caller's contract); the worklist frees what they reach.
    unsafe {
        loop {
            todo = lean_del_core(o, todo);
            if todo.is_null() {
                return;
            }
            o = todo;
            todo = get_next(todo);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Persistent and multi-threaded marks

/// A work stack that stays on the C stack for small graphs (like Lean's `buffer<object*>`), so
/// marking a small object graph allocates nothing. Its slots are left uninitialized until pushed
/// (spec 010 FR63): a mark of one object zeroed all 32 of them.
pub(crate) struct Todo {
    inline: [core::mem::MaybeUninit<*mut lean_object>; 32],
    len: usize,
    spill: Vec<*mut lean_object>,
}

impl Todo {
    #[inline(always)]
    pub(crate) fn new(o: *mut lean_object) -> Todo {
        let mut t = Todo {
            inline: [const { core::mem::MaybeUninit::uninit() }; 32],
            len: 0,
            spill: Vec::new(),
        };
        t.push(o);
        t
    }
    #[inline(always)]
    pub(crate) fn push(&mut self, o: *mut lean_object) {
        if self.len < self.inline.len() {
            self.inline[self.len].write(o);
            self.len += 1;
        } else {
            self.spill.push(o);
        }
    }
    #[inline(always)]
    pub(crate) fn pop(&mut self) -> Option<*mut lean_object> {
        if let Some(o) = self.spill.pop() {
            return Some(o);
        }
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: the slots below `len` were written by `push`, the only way `len` grows.
        Some(unsafe { self.inline[self.len].assume_init() })
    }
}

/// Pushes the children of `o` (any object kind) that `visit` accepts on `todo`; `on_external`
/// handles external objects. The marks filter children before pushing them: one already marked or
/// scalar (most children of a freshly imported environment are .olean objects, persistent already)
/// costs one header read instead of a push and a pop.
#[inline(always)]
unsafe fn push_children(
    o: *mut lean_object,
    todo: &mut Todo,
    mut visit: impl FnMut(*mut lean_object) -> bool,
    on_external: unsafe extern "C-unwind" fn(lean_obj_arg) -> lean_obj_res,
) {
    let mut push = |c: *mut lean_object| {
        if visit(c) {
            todo.push(c);
        }
    };
    // SAFETY: O1: `o` is live and its tag picks its layout's children; an external object's class
    // visits its children through a fresh closure of `on_external`, released after.
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag <= LeanMaxCtorTag {
            let it = lean_ctor_obj_cptr(o);
            for i in 0..lean_ctor_num_objs(o) as usize {
                // (another thread may give a map its two fields meanwhile, lean-obj's `later`: they're what threads share, or nothing)
                push(AtomicPtr::from_ptr(it.add(i)).load(Ordering::Acquire));
            }
            return;
        }
        match tag {
            LeanScalarArray | LeanString | LeanMPZ => {}
            LeanExternal => {
                let f = lean_alloc_closure(on_external as *mut c_void, 1, 0);
                let e = lean_to_external(o);
                if let Some(fe) = (*(*e).m_class).m_foreach {
                    fe((*e).m_data, f);
                }
                lean_dec(f);
            }
            LeanTask => push(crate::task::task_value(o)),
            LeanPromise => push((*lean_to_promise(o)).m_result as *mut lean_object),
            LeanClosure => {
                let it = lean_closure_arg_cptr(o);
                for i in 0..lean_closure_num_fixed(o) as usize {
                    push(*it.add(i));
                }
            }
            LeanArray => {
                let it = lean_array_cptr(o);
                for i in 0..lean_array_size(o) {
                    push(*it.add(i));
                }
            }
            LeanThunk => {
                let t = lean_to_thunk(o);
                let c = (*t).m_closure.load(Ordering::Relaxed);
                if !c.is_null() {
                    push(c);
                }
                let v = (*t).m_value.load(Ordering::Relaxed);
                if !v.is_null() {
                    push(v);
                }
            }
            LeanRef => {
                crate::states::leave(o);
                let v = (*lean_to_ref(o)).m_value;
                if !v.is_null() {
                    push(v);
                }
            }
            _ => lean_internal_panic_unreachable(),
        }
    }
}

unsafe extern "C-unwind" fn mark_persistent_fn(o: lean_obj_arg) -> lean_obj_res {
    // SAFETY: an external object's child, live (its class's `foreach` contract).
    unsafe { lean_mark_persistent(o) };
    lean_box(0)
}

/// spec 010 FR63: marks `o` persistent alone when it is a constructor whose object fields are all
/// scalars or persistent (one built bottom-up from persistent parts, as a pack's terms are, each
/// marked as it is stored), without [`lean_mark_persistent`]'s walk and its stack; whether it did
/// (else `o` is a scalar, persistent already, one other threads may hold, or needs the walk).
/// Inlined into its callers, so such a node costs a check of its fields and one store, not a call.
///
/// # Safety
/// `o` is a scalar or a live object the caller holds a reference to.
#[inline(always)]
pub unsafe fn lean_mark_persistent_node(o: *mut lean_object) -> bool {
    // SAFETY: O1: `o` is a scalar or live (the caller's), and so is each field of a live
    // constructor; its count is single-threaded, so no other thread holds it, and zeroing it makes
    // it persistent, which nothing frees afterwards.
    unsafe {
        if lean_is_scalar(o) || !lean_is_st(o) || lean_ptr_tag(o) > LeanMaxCtorTag {
            return false;
        }
        let it = lean_ctor_obj_cptr(o);
        let fields = lean_ctor_num_objs(o) as usize;
        if (0..fields).all(|i| {
            let c = *it.add(i);
            lean_is_scalar(c) || slean_os::late::is_late(c.addr()) || !lean_has_rc(c)
        }) {
            lean_internal_set_rc(o, 0);
            return true;
        }
        false
    }
}

/// spec 010 FR26: makes every object reached from `o` never freed, and its count never written
/// again by a reference taken or dropped, while other threads may hold any of them:
/// - a single-threaded object is this thread's alone (every object a shared one reaches is
///   thread-shared): it gets the persistent count, 0;
/// - a live multi-threaded one gets the sticky count, with one compare-and-swap ([`freeze_count`]).
///   (Another thread that takes or drops a reference between a read and a store of 0 would leave the
///   count at 1 or -1 on an object its holder no longer counts: freed while in use.)
///
/// Both are walked whole, as Lean walks them, what a task computes included: it waits for a task still
/// running. The cells other threads may change are read as any thread reads them ([`shared_cell`]).
/// Persistent and sticky objects are left as they are, and not walked. A process that forks after
/// marking what its children read (a server's imported environment) keeps those pages shared: no
/// child's reference dirties them.
#[abi]
pub unsafe extern "C-unwind" fn lean_mark_persistent(o: *mut lean_object) {
    // SAFETY: the caller's contract: a scalar or a live object it holds a reference to.
    unsafe {
        if !lean_mark_persistent_node(o) {
            mark_kept(o, SharedCells::Walked, nothing);
        }
    }
}

unsafe extern "C-unwind" fn freeze_persistent_fn(o: lean_obj_arg) -> lean_obj_res {
    // SAFETY: an external object's child, live (its class's `foreach` contract).
    unsafe { freeze_persistent(o) };
    lean_box(0)
}

/// spec 010 FR36: [`lean_mark_persistent`] of a thunk's value, by the thread that forced it: the cells
/// other threads hold are marked but not looked into, so it waits for no task (one could be waiting
/// for this thunk). Of a thunk and its function, too, that are to stay for good before anybody asks ([`crate::session::freeze`]).
///
/// # Safety
/// `o` is a scalar or a live object the caller holds a reference to.
pub(crate) unsafe fn freeze_persistent(o: *mut lean_object) {
    // SAFETY: the caller's contract.
    unsafe { mark_kept(o, SharedCells::Left, nothing) }
}

/// Nothing stays apart ([`mark_kept`]).
fn nothing(_: *mut lean_object) -> bool {
    false
}

/// spec 010 FR26: [`lean_mark_persistent`] of a value while others still make what will hold it: marks what can't change, and says each cell that it comes to, a task,
/// promise, thunk, reference or external object, as often as something holds it. That stays as it is, and what's in it. So this waits for no task, which could
/// wait for what somebody does only afterwards, and reads nothing that may be another one by then. **Whoever has all of it in the end marks these cells, too:** a walk
/// from what holds them ends at what's marked here.
///
/// # Safety
/// `o` is a scalar or a live object the caller holds a reference to.
pub unsafe fn mark_persistent_but_cells(
    o: *mut lean_object,
    mut cell: impl FnMut(*mut lean_object),
) {
    // SAFETY: the caller's contract; an object that the walk comes to is live.
    unsafe {
        mark_kept(o, SharedCells::Left, |c| {
            let is_cell = matches!(
                lean_ptr_tag(c),
                LeanPromise | LeanThunk | LeanTask | LeanRef | LeanExternal
            );
            if is_cell && !is_kept(c) {
                cell(c);
            }
            is_cell
        });
    }
}

/// What [`mark_kept`] does with the contents of a task, promise, thunk, reference or external object
/// that other threads may hold too.
#[derive(Clone, Copy, PartialEq)]
enum SharedCells {
    Walked,
    Left,
}

/// The walk of [`lean_mark_persistent`], [`freeze_persistent`] and [`mark_persistent_but_cells`]. What's `apart` is left as it is, and all behind it.
///
/// # Safety
/// `o` is a scalar or a live object the caller holds a reference to, which keeps every object
/// reached live. (Every single-threaded object is its creating thread's by Lean's object model, so
/// the calling thread owns those it reaches.)
unsafe fn mark_kept(
    o: *mut lean_object,
    cells: SharedCells,
    mut apart: impl FnMut(*mut lean_object) -> bool,
) {
    let on_external = match cells {
        SharedCells::Walked => mark_persistent_fn,
        SharedCells::Left => freeze_persistent_fn,
    };
    // SAFETY: the caller's contract. A single-threaded count is this thread's to write; a
    // multi-threaded one is replaced by `freeze_count`, and never freed from then on, so what it
    // holds for good stays live too. An external object is not changed once threads share it
    // (`lean_obj`'s `make_mut` copies it), so its class's `foreach` reads it beside them.
    unsafe {
        // Marks `c`, if nobody has: whether there's something in it to go through. As in `lean_mark_mt` (spec 010 FR39), an object is marked when
        // it's pushed: so what many hold (an extension has the one empty array for each module that has nothing of it) is pushed once.
        let mut mark = |c: *mut lean_object| {
            // (what nobody has read yet is never freed, nor is anything behind it)
            if lean_is_scalar(c) || slean_os::late::is_late(c.addr()) || apart(c) {
                return false;
            }
            if is_unshared(c) {
                lean_internal_set_rc(c, 0);
            } else if !freeze_count(lean_rc_atomic(c)) {
                return false;
            }
            has_children(c)
        };
        if !mark(o) {
            return;
        }
        let mut todo = Todo::new(o);
        while let Some(o) = todo.pop() {
            let tag = lean_ptr_tag(o);
            // (0 is what was this thread's own: a shared one has the sticky count since it was marked)
            let is_own = lean_internal_get_rc(o) == 0;
            if is_own || tag <= LeanMaxCtorTag || tag == LeanClosure || tag == LeanArray {
                push_children(o, &mut todo, &mut mark, on_external);
            } else if cells == SharedCells::Walked {
                match tag {
                    LeanThunk | LeanRef => {
                        if let Some(c) = shared_cell(o).filter(|&c| mark(c)) {
                            todo.push(c);
                        }
                    }
                    // A task's value and a promise's task never change once set.
                    _ => push_children(o, &mut todo, &mut mark, on_external),
                }
            }
        }
    }
}

/// Whether the live object `o`, no scalar, can hold others: a leaf (a scalar array, string or big number, or a constructor without object
/// fields) doesn't, so no walk pushes it.
#[inline(always)]
unsafe fn has_children(o: *mut lean_object) -> bool {
    // SAFETY: O1: `o` is live (the caller's contract).
    unsafe {
        let tag = lean_ptr_tag(o);
        if tag <= LeanMaxCtorTag {
            lean_ctor_num_objs(o) != 0
        } else {
            !matches!(tag, LeanScalarArray | LeanString | LeanMPZ)
        }
    }
}

/// What the thunk or reference `o`, which other threads may hold, holds now, with a reference of the
/// caller's own: a thunk's closure while it has not run, else its value; a reference's value. `None`
/// while another thread has it out (it runs the closure, or changes the reference).
///
/// # Safety
/// `o` is a live multi-threaded thunk or reference.
unsafe fn shared_cell(o: *mut lean_object) -> Option<*mut lean_object> {
    // SAFETY: the caller's contract. The slot is emptied while the new reference is counted, so no
    // other thread frees what it held meanwhile: the readers of a reference wait for its value to be
    // back (`mt_take`), and a thunk's for its closure or its value (`lean_thunk_get_core`). It goes
    // back at once, before the caller walks it (a task the walk waits for may read this cell), and
    // only into the slot this read emptied (spec 010 FR61). A thunk's value, once stored, stays.
    unsafe {
        let slot = match lean_ptr_tag(o) {
            LeanThunk => &(*lean_to_thunk(o)).m_closure,
            _ => mt_ref_val(o),
        };
        let v = slot.swap(core::ptr::null_mut(), Ordering::SeqCst);
        if v.is_null() {
            if lean_ptr_tag(o) != LeanThunk {
                return None;
            }
            let v = (*lean_to_thunk(o)).m_value.load(Ordering::Acquire);
            if v.is_null() {
                return None;
            }
            lean_inc(v);
            return Some(v);
        }
        lean_inc(v);
        if slot
            .compare_exchange(core::ptr::null_mut(), v, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            lean_dec(v);
        }
        Some(v)
    }
}

/// Whether the live object `o` is never freed, whatever any thread does with its references:
/// persistent, or thread-shared with the sticky count, what [`lean_mark_persistent`] leaves. (A
/// single-threaded object whose count overflowed is not one: only its thread may reach its fields.)
///
/// # Safety
/// `o` is a live object, not a scalar.
#[inline]
pub unsafe fn is_kept(o: *mut lean_object) -> bool {
    /// Out of line: nearly every object asked about has the count 0 (each term an import builds is).
    #[cold]
    fn is_sticky(rc: i32) -> bool {
        rc > LEAN_RC_STUCK_ST && rc <= LEAN_RC_STICKY_DROP
    }
    // SAFETY: the caller's contract.
    let rc = unsafe { lean_internal_get_rc(o) };
    rc == 0 || is_sticky(rc)
}

unsafe extern "C-unwind" fn mark_mt_fn(o: lean_obj_arg) -> lean_obj_res {
    // SAFETY: an external object's child, owned here (its class's `foreach` contract).
    unsafe {
        lean_mark_mt(o);
        lean_dec(o);
    }
    lean_box(0)
}

/// An external object's child ([`wait_for_tasks_in`]).
unsafe extern "C-unwind" fn wait_for_tasks_fn(o: lean_obj_arg) -> lean_obj_res {
    // SAFETY: an external object's child, owned here (its class's `foreach` contract).
    unsafe {
        wait_for_tasks_in(o);
        lean_dec(o);
    }
    lean_box(0)
}

/// spec 044 FR5: waits for the tasks in `o`'s graph, as [`lean_mark_persistent`] does on its way through it
/// (it takes a task's value), and leaves every object as it is. The closure of a thunk other threads may be
/// evaluating isn't looked into: they may free it meanwhile.
///
/// # Safety
/// `o` is a scalar or a live object the caller holds a reference to.
pub unsafe fn wait_for_tasks_in(o: *mut lean_object) {
    let mut seen = std::collections::HashSet::new();
    // what cells held as they were read: a reference of our own, since another thread may write the cell
    let mut read: Vec<Owned> = Vec::new();
    let mut todo = Todo::new(o);
    while let Some(o) = todo.pop() {
        // SAFETY: O1: every object reached is live: `o` holds it, through objects and tasks no thread
        // changes, or `read` does; a thunk keeps its value as long as it lives.
        unsafe {
            // (a file's object that nobody has read yet has no task: it isn't read for that)
            let is_none = |o: *mut lean_object| {
                lean_is_scalar(o) || slean_os::late::is_late(o.addr()) || !lean_has_rc(o)
            };
            if is_none(o) || !seen.insert(o as usize) {
                continue;
            }
            match lean_ptr_tag(o) {
                LeanRef => {
                    let v = <Borrowed<'_> as crate::frame::FromC>::from_c(o).st_ref_get();
                    todo.push(v.obj());
                    read.push(v);
                }
                LeanThunk if !lean_is_exclusive(o) => {
                    let v = (*lean_to_thunk(o)).m_value.load(Ordering::Acquire);
                    if !v.is_null() {
                        todo.push(v);
                    }
                }
                _ => push_children(o, &mut todo, |_| true, wait_for_tasks_fn),
            }
        }
    }
}

/// Swaps a live multi-threaded count for the sticky one: whether this call froze its object. Safe
/// while other threads take and drop references to it: an update that lands after the swap moves the
/// sticky count within the margin below `LEAN_RC_STICKY_DROP`, which keeps the object never freed.
fn freeze_count(rc: &core::sync::atomic::AtomicI32) -> bool {
    let mut cur = rc.load(Ordering::Relaxed);
    loop {
        // a live multi-threaded count: negative, above the sticky range
        if !(cur < 0 && (cur as u32) > (LEAN_RC_STICKY as u32)) {
            return false;
        }
        match rc.compare_exchange_weak(cur, LEAN_RC_STICKY, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return true,
            Err(c) => cur = c,
        }
    }
}

#[inline(always)]
unsafe fn is_unshared(o: *mut lean_object) -> bool {
    // SAFETY: O1: `o` is a live non-scalar object (the caller's contract).
    let rc = unsafe { lean_internal_get_rc(o) };
    rc > 0 || rc <= LEAN_RC_STUCK_ST
}

#[abi]
pub unsafe extern "C-unwind" fn lean_mark_mt(o: *mut lean_object) {
    // SAFETY: O1, O3: every object reached from `o` is live and, until marked, single-threaded
    // (only this thread holds it), so its count turns multi-threaded in place.
    unsafe {
        if lean_is_scalar(o) || !is_unshared(o) {
            return;
        }
        // spec 010 FR35: the census remembers which call marked each object
        let census = crate::rc_census::on();
        let mut marked = Vec::new();
        // spec 043 FR19: a reference cell that becomes shared is told of
        let tell = crate::cell_reads::on();
        // spec 010 FR39: an object is marked when it is pushed, not when it is popped, so a child
        // that several parents share is pushed once (a shared DAG's edges cost a header read each,
        // not a push and a pop), and a leaf (no children) is marked without a push. The order
        // cannot matter: until marked, only this thread holds these objects.
        let mut mark = |o: *mut lean_object| {
            if census {
                marked.push(o as usize);
            }
            if tell && lean_ptr_tag(o) == LeanRef as u8 {
                crate::cell_reads::shared(o);
            }
            let rc = lean_internal_get_rc(o);
            lean_internal_set_rc(
                o,
                if rc < 0 || -rc <= LEAN_RC_STICKY_DROP {
                    LEAN_RC_STICKY
                } else {
                    -rc
                },
            );
        };
        mark(o);
        let mut todo = Todo::new(o);
        while let Some(o) = todo.pop() {
            let visit = |c: *mut lean_object| {
                if lean_is_scalar(c) || slean_os::late::is_late(c.addr()) || !is_unshared(c) {
                    return false;
                }
                mark(c);
                has_children(c)
            };
            push_children(o, &mut todo, visit, mark_mt_fn);
        }
        if census {
            crate::rc_census::marked(&marked);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Thunks

#[abi]
pub unsafe extern "C-unwind" fn lean_thunk_get_core(t: b_lean_obj_arg) -> b_lean_obj_res {
    // SAFETY: O1: `t` is a borrowed thunk; the thread that swaps its closure out runs it (owning
    // it) and publishes the value, marked multi-threaded, with a SeqCst store the others wait for;
    // the value lives as long as the thunk.
    unsafe {
        // (a session's own thunk, for one that was there before the sessions: spec 044 FR60. It may have its value.)
        let t = crate::session::thunk_of(t);
        let th = lean_to_thunk(t);
        let v = (*th).m_value.load(Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        loop {
            let c = (*th)
                .m_closure
                .swap(core::ptr::null_mut(), Ordering::SeqCst);
            if !c.is_null() {
                return force_thunk(t, th, c);
            }
            // Another thread is executing the closure: its value, once stored, or the closure
            // again, put back when its run unwound (spec 010 FR62), which this thread then runs.
            let mut spinning = slean_base::sync::Spinning::new();
            loop {
                let v = (*th).m_value.load(Ordering::SeqCst);
                if !v.is_null() {
                    return v;
                }
                if !(*th).m_closure.load(Ordering::SeqCst).is_null() {
                    break;
                }
                spinning.pause_after(0);
            }
        }
    }
}

/// What the thunk `t` will run once somebody asks for its value, a reference of the caller's own; null where somebody
/// has: it has a value then, or is running. The closure is taken out for a moment, in which whoever asks waits as for
/// another thread's run, and another caller of this function pauses.
///
/// # Safety
/// `t` is a live thunk, borrowed for the call.
pub unsafe fn thunk_closure(t: b_lean_obj_arg) -> lean_obj_res {
    /// More than such a moment takes.
    const PAUSES: u32 = 128;
    // SAFETY: the caller's; the closure that this thread swapped out is its own until it's put back, and the thunk's
    // again after that.
    unsafe {
        let th = lean_to_thunk(crate::session::thunk_of(t));
        let mut spinning = slean_base::sync::Spinning::new();
        for _ in 0..PAUSES {
            // (first, so that one with a value is never written to: it may lie in a module's file)
            if !(*th).m_value.load(Ordering::SeqCst).is_null() {
                break;
            }
            let c = (*th)
                .m_closure
                .swap(core::ptr::null_mut(), Ordering::SeqCst);
            if !c.is_null() {
                lean_inc(c);
                (*th).m_closure.store(c, Ordering::SeqCst);
                return c;
            }
            spinning.pause();
        }
        core::ptr::null_mut()
    }
}

/// [`lean_thunk_get_core`] on the thread that took the thunk's closure `c` out: runs it and stores
/// its value.
///
/// # Safety
/// `th` is the live thunk `t`, whose closure `c` (owned) this thread swapped out.
unsafe fn force_thunk(
    t: b_lean_obj_arg,
    th: *mut lean_thunk_object,
    c: lean_obj_arg,
) -> b_lean_obj_res {
    // spec 010 FR62: a closure whose run unwinds (a build that unwinds: dev, test, gate; a release
    // aborts on a panic, spec 010 DEC-4) is put back, with a reference of its own taken before the
    // run consumes the thunk's, so that the next force runs it again: the threads waiting for the
    // value would otherwise wait forever for one that no thread stores any more.
    #[cfg(panic = "unwind")]
    struct PutBack {
        th: *mut lean_thunk_object,
        c: lean_obj_arg,
    }
    #[cfg(panic = "unwind")]
    impl Drop for PutBack {
        fn drop(&mut self) {
            // SAFETY: the guard's own reference to the closure moves into the slot it came from,
            // which no thread fills meanwhile (it stays empty while a run holds the closure).
            unsafe { (*self.th).m_closure.store(self.c, Ordering::SeqCst) };
        }
    }
    // SAFETY: the caller's contract; `apply_1` consumes the reference the thunk held.
    unsafe {
        slean_base::step::spoils("a thunk that nobody had asked");
        #[cfg(panic = "unwind")]
        let put_back = {
            lean_inc(c);
            PutBack { th, c }
        };
        let r = lean_apply_1(c, lean_box(0));
        #[cfg(panic = "unwind")]
        {
            let c = put_back.c;
            core::mem::forget(put_back);
            lean_dec(c);
        }
        let rc = lean_internal_get_rc(t);
        if rc <= 0 && lean_is_never_freed(t) {
            // spec 010 FR36: a thunk never freed (persistent, as the imported environment's lazy
            // states are, or sticky) keeps its value, and so everything the value reaches,
            // until the process ends: the value is frozen (no count kept) rather than marked
            // multi-threaded, so that the threads reading it touch no count (marked, each of
            // their references costs an atomic operation)
            freeze_persistent(r);
        } else {
            lean_mark_mt(r);
        }
        (*th).m_value.store(r, Ordering::SeqCst);
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Arrays

/// `panic! msg` returning `default` (`lean_panic_fn`: the message reported as the panic setting
/// says, the default passed back).
pub fn panic_with(default: Owned, msg: &str) -> Owned {
    // SAFETY: O2: the owned default and a fresh message pass on owned; the result is owned.
    unsafe { Owned::from_raw(lean_panic_fn(default.into_raw(), mk_string(msg))) }
}

#[abi(frame)]
pub fn lean_array_get_panic(def_val: Owned) -> Owned {
    panic_with(def_val, "Error: index out of bounds")
}

#[abi(frame)]
pub fn lean_array_set_panic(a: Owned, v: Owned) -> Owned {
    drop(v);
    panic_with(a, "Error: index out of bounds")
}

// ---------------------------------------------------------------------------------------------
// Scalar arrays

/// Two scalar arrays' elements compared bytewise (`lean_sarray_eq`'s cold path, once it compared
/// their element sizes and lengths).
#[abi(frame)]
pub fn lean_sarray_eq_cold(a1: Borrowed<'_>, a2: Borrowed<'_>) -> bool {
    a1.sarray_bytes().expect("a scalar array") == a2.sarray_bytes().expect("a scalar array")
}

#[inline(always)]
unsafe fn byte_array_copy_slice_raw(
    src: b_lean_obj_arg,
    o_src_off: lean_obj_arg,
    dest: lean_obj_arg,
    o_dest_off: lean_obj_arg,
    o_len: lean_obj_arg,
    exact: bool,
) -> lean_obj_res {
    // SAFETY: O1, O2: the `Nat` offsets and length are read (small or big, `lean_nat_to_size_t`)
    // and clamped to the arrays' sizes; `dest` comes back exclusive with room for `new_dsz`
    // bytes, so the copy stays inside both arrays (a distinct `src`, or the same bytes when
    // `dest` was `src` and got copied).
    unsafe {
        let ssz = lean_sarray_size(src);
        let dsz = lean_sarray_size(dest);
        let src_off = crate::nat::lean_nat_to_size_t(o_src_off);
        if src_off > ssz {
            return dest;
        }
        let len = crate::nat::lean_nat_to_size_t(o_len).min(ssz - src_off);
        let dest_off = crate::nat::lean_nat_to_size_t(o_dest_off).min(dsz);
        let new_dsz = dsz.max(dest_off + len);
        let r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(dest, new_dsz, exact));
        (*lean_to_sarray(r)).m_size = new_dsz;
        core::ptr::copy_nonoverlapping(
            lean_sarray_cptr(src).add(src_off),
            lean_sarray_cptr(r).add(dest_off),
            len,
        );
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Names and runtime info

#[abi(frame)]
pub fn lean_closure_max_args(_unit: Owned) -> Owned {
    Owned::nat(LEAN_CLOSURE_MAX_ARGS as u64)
}

#[abi(frame)]
pub fn lean_max_small_nat(_unit: Owned) -> Owned {
    Owned::nat(LEAN_MAX_SMALL_NAT as u64)
}

// ---------------------------------------------------------------------------------------------
// Debugging helpers

#[abi(frame)]
pub fn lean_dbg_trace(s: Owned, f: Owned) -> Owned {
    // (the stream it prints to says what it printed)
    crate::observe::outside().known();
    crate::io::eprintln(s);
    f.apply_unit()
}

#[abi(frame)]
pub fn lean_dbg_sleep(ms: u32, f: Owned) -> Owned {
    crate::task::sleep(ms);
    f.apply_unit()
}

#[abi(frame)]
pub fn lean_dbg_trace_if_shared(s: Borrowed<'_>, a: Owned) -> Owned {
    crate::observe::outside();
    if a.is_shared() {
        let mut msg = b"shared RC ".to_vec();
        msg.extend_from_slice(crate::io::c_text(s));
        crate::io::eprintln(Owned::string(&msg));
    }
    a
}

#[abi(frame)]
pub fn lean_dbg_stack_trace(f: Owned) -> Owned {
    crate::observe::outside();
    print_backtrace(false);
    f.apply_unit()
}

// ---------------------------------------------------------------------------------------------
// External classes

#[abi]
pub extern "C-unwind" fn lean_register_external_class(
    finalize: lean_external_finalize_proc,
    foreach: lean_external_foreach_proc,
) -> *mut lean_external_class {
    // Classes live for the whole process.
    Box::into_raw(Box::new(lean_external_class {
        m_finalize: finalize,
        m_foreach: foreach,
    }))
}

/// The classes of the values that slean keeps behind the fields that an object's type has ([`own_fields`]), by their addresses.
static KEPT_BEHIND: slean_base::sync::Mutex<Vec<usize>> = slean_base::sync::Mutex::new(Vec::new());

/// Has [`own_fields`] leave out a value of the external class `class`, which was registered.
pub fn keep_behind(class: *mut lean_external_class) {
    let mut all = KEPT_BEHIND.lock().unwrap_or_else(|e| e.into_inner());
    all.push(class as usize);
}

/// spec 017 FR59: gives an array that stands for a module's entries these, by its address, if it stands for any
/// ([`with_entries`]).
static ENTRIES: slean_base::sync::OnceLock<fn(usize)> = slean_base::sync::OnceLock::new();

/// Sets what [`with_entries`] asks (slean-lean's `pack_read`).
pub fn set_entries_of(give: fn(usize)) {
    let _ = ENTRIES.set(give);
}

/// spec 017 FR101: the constructor's number of a structure of which slean makes the fields when somebody first reads them (lean-obj's `later`): no
/// other object has it, as no type of Lean's that is used has so many constructors with fields.
pub const MADE_LATER: u8 = LeanMaxCtorTag;

/// The number that the constructor `o` has for Lean, as [`own_fields`] says how many fields. Who copies an object, or compares it with another one,
/// asks here.
///
/// # Safety
/// `o` is a live constructor object.
#[inline(always)]
pub unsafe fn own_tag(o: *mut lean_object) -> u8 {
    // SAFETY: `o` is a live constructor (the contract).
    unsafe {
        let tag = lean_ptr_tag(o);
        let is_later = tag == MADE_LATER && own_fields(o) != lean_ctor_num_objs(o);
        if is_later { 0 } else { tag }
    }
}

/// spec 017 FR101: gives an object that waits for its fields these ([`own_fields`]).
static FIELDS: slean_base::sync::OnceLock<fn(*mut lean_object)> = slean_base::sync::OnceLock::new();

/// Sets what [`own_fields`] asks of an object behind whose fields slean keeps something (lean-obj's `later`).
pub fn set_fields_of(give: fn(*mut lean_object)) {
    let _ = FIELDS.set(give);
}

/// spec 017 FR72: whether the array `o` may be one that an import left empty until somebody reads it: persistent, with
/// room, and nothing in it.
///
/// # Safety
/// `o` is a live array.
pub unsafe fn may_wait(o: *mut lean_object) -> bool {
    // SAFETY: a live array's words. Another thread may give it its elements meanwhile, once, by an atomic store of the size.
    unsafe {
        let size = core::ptr::addr_of_mut!((*lean_to_array(o)).m_size);
        let size = core::sync::atomic::AtomicUsize::from_ptr(size);
        size.load(core::sync::atomic::Ordering::Acquire) == 0
            && lean_is_persistent(o)
            && lean_array_capacity(o) != 0
    }
}

/// spec 017 FR72: the array `o` has all its elements once this returns, also where an import left them until somebody
/// reads them. Lean's code is told when it reads a field that may lead to such an array. A function that goes through
/// objects whatever they are, and copies them or writes them into a file, asks here for each array that it meets.
///
/// # Safety
/// `o` is a live array.
#[inline(always)]
pub unsafe fn with_entries(o: *mut lean_object) {
    // SAFETY: the caller's.
    if unsafe { may_wait(o) }
        && let Some(give) = ENTRIES.get()
    {
        give(o as usize);
    }
}

/// spec 016 FR18: how many object fields the constructor `o` has for Lean: all but a last one in which slean keeps a value of its own,
/// behind those of the object's type. It's no part of what the object says, and stays there when Lean's code writes another value into
/// the object's memory. Who copies an object, or compares it field by field, asks here. One whose fields are made when somebody first
/// reads them (spec 017 FR101) has them once this returns.
///
/// # Safety
/// `o` is a live constructor object.
#[inline(always)]
pub unsafe fn own_fields(o: *mut lean_object) -> u32 {
    // SAFETY: `o` is a live constructor (the contract), whose fields are live objects or boxed scalars.
    unsafe {
        let n = lean_ctor_num_objs(o);
        let last = if n == 0 {
            lean_box(0)
        } else {
            lean_ctor_get(o, n - 1)
        };
        if lean_is_scalar(last) || lean_ptr_tag(last) != LeanExternal {
            return n;
        }
        if !is_slean_s(last) {
            return n;
        }
        if let Some(give) = FIELDS.get() {
            give(o);
        }
        n - 1
    }
}

/// Whether the external object `o` is one that slean keeps behind an object's fields ([`keep_behind`]).
///
/// # Safety
/// `o` is a live external object.
#[cold]
#[inline(never)]
unsafe fn is_slean_s(o: *mut lean_object) -> bool {
    // SAFETY: an external object's class is readable while it lives (the contract).
    let class = unsafe { lean_get_external_class(o) } as usize;
    let all = KEPT_BEHIND.lock().unwrap_or_else(|e| e.into_inner());
    all.contains(&class)
}

// ---------------------------------------------------------------------------------------------
// Once cells (closed terms initialized on first use)

/// How often a thread looks whether a once cell is free before it sleeps until one is.
const ONCE_LOOKS: u32 = 100;
/// spec 010 FR88: how many threads sleep until a once cell is free, any of them, and where they do.
static ONCE_WAITERS: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);
static ONCE_LOCK: slean_base::sync::Mutex<()> = slean_base::sync::Mutex::new(());
static ONCE_FREE: slean_base::sync::Condvar = slean_base::sync::Condvar::new();

/// The next thread's number.
static NEXT_THREAD: core::sync::atomic::AtomicI32 = core::sync::atomic::AtomicI32::new(1);

std::thread_local! {
    /// This thread's number among those that came for a once cell, 0 before that.
    static THREAD: core::cell::Cell<i32> = const { core::cell::Cell::new(0) };
}

/// A number that no other thread has, and not 0. (After 2^32 threads two can have one: one of them computes a value for itself then.)
fn this_thread() -> i32 {
    let mut n = THREAD.get();
    while n == 0 {
        n = NEXT_THREAD.fetch_add(1, Ordering::Relaxed);
        THREAD.set(n);
    }
    n
}

/// Takes the lock of a once cell: its word has the number of the thread that has it. (Compiled code reads `state` alone.)
unsafe fn lock_simple_atomic(tok: *mut lean_once_cell_t) {
    // SAFETY: `tok` is a once-cell token of compiled code, live for the process (the callers'
    // contract); only its atomic lock word is touched.
    let lock = unsafe { &(*tok).lock };
    let me = this_thread();
    // spec 010 FR69: the swap is tried only when the lock reads free
    let takes = || {
        lock.load(Ordering::SeqCst) == 0
            && lock
                .compare_exchange(0, me, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
    };
    let mut spinning = slean_base::sync::Spinning::new();
    for _ in 0..ONCE_LOOKS {
        if takes() {
            return;
        }
        spinning.pause();
    }
    // As `std::atomic::wait` in Lean's: what is computed may take long. (It says that it waits before it looks once more,
    // and whoever frees a cell does so before it looks whether anybody waits.)
    ONCE_WAITERS.fetch_add(1, Ordering::SeqCst);
    let mut asleep = ONCE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    while !takes() {
        asleep = ONCE_FREE.wait(asleep).unwrap_or_else(|e| e.into_inner());
    }
    drop(asleep);
    ONCE_WAITERS.fetch_sub(1, Ordering::Relaxed);
}

unsafe fn unlock_simple_atomic(tok: *mut lean_once_cell_t) {
    // SAFETY: as `lock_simple_atomic`; the caller holds the lock.
    unsafe { (*tok).lock.store(0, Ordering::SeqCst) }
    if ONCE_WAITERS.load(Ordering::SeqCst) != 0 {
        let _asleep = ONCE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        ONCE_FREE.notify_all();
    }
}

/// spec 010 FR109: whether this thread has the lock of `tok`: it asks for a value while it computes that. The definition goes on for ever
/// then, so it's computed again, as an interpreter does, until the stack is at its end. (To wait for the lock would be to wait for oneself.)
#[inline]
unsafe fn asks_for_itself(tok: *mut lean_once_cell_t) -> bool {
    // SAFETY: `tok` is a once-cell token of compiled code, live for the process (the callers' contract).
    let who = unsafe { (*tok).lock.load(Ordering::Relaxed) };
    who != 0 && who == this_thread()
}

#[abi]
pub unsafe extern "C-unwind" fn lean_obj_once_cold(
    loc: *mut *mut lean_object,
    tok: *mut lean_once_cell_t,
    init: unsafe extern "C-unwind" fn() -> *mut lean_object,
) -> *mut lean_object {
    // SAFETY: `loc` and `tok` are a closed term's slot and once-cell token, live for the process
    // (compiled code's contract); under the token's lock one thread runs `init`, makes its result
    // persistent and publishes it (Release) before any reader sees the state (Acquire).
    unsafe {
        if asks_for_itself(tok) {
            let again = init();
            lean_mark_persistent(again);
            return again;
        }
        lock_simple_atomic(tok);
        if (*tok).state.load(Ordering::Acquire) != 1 {
            *loc = init();
            lean_mark_persistent(*loc);
            (*tok).state.store(1, Ordering::Release);
        }
        unlock_simple_atomic(tok);
        *loc
    }
}

macro_rules! once_cold {
    ($($name:ident: $t:ty),* $(,)?) => {$(
        #[abi]
        pub unsafe extern "C-unwind" fn $name(loc: *mut $t, tok: *mut lean_once_cell_t, init: unsafe extern "C-unwind" fn() -> $t) -> $t {
            // SAFETY: as `lean_obj_once_cold`, for a scalar closed term.
            unsafe {
                if asks_for_itself(tok) {
                    return init();
                }
                lock_simple_atomic(tok);
                if (*tok).state.load(Ordering::Acquire) != 1 {
                    *loc = init();
                    (*tok).state.store(1, Ordering::Release);
                }
                unlock_simple_atomic(tok);
                *loc
            }
        }
    )*};
}
once_cold! {
    lean_uint8_once_cold: u8, lean_uint16_once_cold: u16, lean_uint32_once_cold: u32,
    lean_uint64_once_cold: u64, lean_usize_once_cold: usize, lean_float32_once_cold: f32,
    lean_float_once_cold: f64,
}

// ---------------------------------------------------------------------------------------------
// ST refs (`src/runtime/io.cpp`)

#[inline(always)]
unsafe fn mt_ref_val<'a>(r: *mut lean_object) -> &'a AtomicPtr<lean_object> {
    // SAFETY: O1: `r` is a live ref cell (the caller's contract), whose value slot is aligned for
    // an atomic pointer and lives as long as the borrow the callers hold.
    unsafe { AtomicPtr::from_ptr(&raw mut (*lean_to_ref(r)).m_value) }
}

/// Refs created during initialization are persistent and may be shared between threads.
#[inline(always)]
pub(crate) unsafe fn ref_maybe_mt(r: b_lean_obj_arg) -> bool {
    // SAFETY: O1: `r` is a live ref cell (the caller's contract).
    unsafe { lean_is_mt(r) || lean_is_persistent(r) }
}

thread_local! {
    /// spec 010 FR61: the shared references whose value this thread took out (`ST.Ref.take`, the
    /// first half of `modify`), innermost last: only this thread fills their slots again, at once
    /// (`st_ref_put_raw`), where any other thread's write waits for the value to be back.
    static TAKEN: core::cell::RefCell<Vec<usize>> = const { core::cell::RefCell::new(Vec::new()) };
}

/// How many shared references this thread has the value of: noted before an evaluation, which isn't left
/// while it has another's too (whoever reads that one would wait for it).
pub(crate) fn note_taken() -> slean_base::scoped::PutBack {
    let taken = TAKEN.with_borrow(Vec::len);
    slean_base::scoped::PutBack::only_if(move || TAKEN.with_borrow(Vec::len) == taken)
}

/// Takes the value out of a multi-threaded reference's slot (leaving it null), waiting while
/// another thread has it out. The waiting threads only read the slot until it is filled again
/// (test and test-and-set: swapping a null slot in a loop kept its cache line moving between
/// them and delayed the holder's own swap back), with a pause per read and, after a while,
/// yielding their core (a holder that computes before putting the value back, `ST.Ref.modify`,
/// may be waiting for one).
#[inline(always)]
fn mt_take(slot: &AtomicPtr<lean_object>) -> *mut lean_object {
    loop {
        let v = slot.swap(core::ptr::null_mut(), Ordering::SeqCst);
        if !v.is_null() {
            return v;
        }
        mt_wait(slot);
    }
}

/// Waits until a multi-threaded reference's slot holds a value again (see [`mt_take`]).
#[cold]
fn mt_wait(slot: &AtomicPtr<lean_object>) {
    let mut spinning = slean_base::sync::Spinning::new();
    while slot.load(Ordering::Relaxed).is_null() {
        spinning.pause_after(MT_SPINS);
    }
}

/// Pauses before a thread waiting for a reference's value yields its core. 1024 (~34 us of
/// PAUSEs here): on `import Mathlib` + `exact?` at -j40 (kernel perf, Dec 12, LTO builds, 2 runs
/// each) 128 gave 9.16/9.00 s wall, 18.1/15.1 s sys and 966k/185k context switches; 1024 gave
/// 8.89/8.80 s, 13.8/11.3 s and 59k/26k; 8192 added nothing over 1024.
const MT_SPINS: u32 = 1024;

#[inline(always)]
unsafe fn st_ref_put_raw(r: b_lean_obj_arg, a: lean_obj_arg) -> lean_obj_res {
    // SAFETY: O1, O2, O3: the owned `a` goes into the slot (marked multi-threaded first when the
    // ref is shared); the old value of a thread-local ref is released.
    // spec 044 FR3: the cell a bound session uses for `r`, alive while the session lives.
    unsafe {
        crate::init_watch::note_write(r);
        let r = crate::session::cell_of(r);
        if ref_maybe_mt(r) {
            lean_mark_mt(a);
            let slot = mt_ref_val(r);
            // spec 010 FR61: the slot this thread emptied (`modify`'s take) takes `a` at once;
            // another thread's put (`ST.Ref.set` in v4.33 and v4.34, Rust callers that set a
            // cell) waits while a thread has the value out, as `swap` does, and replaces the
            // value: stored into a slot that a read had emptied, it was lost when the read put
            // its value back.
            let own = TAKEN.with(|t| {
                let mut t = t.borrow_mut();
                match t.iter().rposition(|&c| c == r as usize) {
                    Some(i) => {
                        t.swap_remove(i);
                        true
                    }
                    None => false,
                }
            });
            let old = if own {
                slot.swap(a, Ordering::SeqCst)
            } else {
                loop {
                    let old = slot.load(Ordering::SeqCst);
                    if old.is_null() {
                        mt_wait(slot);
                    } else if slot
                        .compare_exchange(old, a, Ordering::SeqCst, Ordering::SeqCst)
                        .is_ok()
                    {
                        break old;
                    }
                }
            };
            if !old.is_null() {
                lean_dec(old);
            }
        } else {
            // spec 010 FR59: the ref holds `a` before its old value is released, as the shared
            // ref's swap above has it.
            let old = (*lean_to_ref(r)).m_value;
            (*lean_to_ref(r)).m_value = a;
            if !old.is_null() {
                lean_dec(old);
            }
        }
    }
    lean_box(0)
}

// spec 036 FR4: v4.33's and v4.34's `ST.Prim.Ref.set` is this extern (v4.35 defines `Ref.set` in

#[abi(frame)]
pub fn lean_st_ref_ptr_eq(r1: Borrowed<'_>, r2: Borrowed<'_>) -> bool {
    r1.same_object(r2)
}

#[abi(frame)]
pub fn lean_runtime_mark_multi_threaded(a: Owned) -> Owned {
    a.mark_mt();
    a
}

#[abi(frame)]
pub fn lean_runtime_mark_persistent(a: Owned) -> Owned {
    crate::observe::reads(crate::observe::Reads::Unseen);
    a.mark_persistent();
    a
}

/// `Runtime.forget a`: discards the owned reference `a`, so that `a` and what it reaches are never
/// freed, the deallocation of a big object graph kept alive until the process ends anyway elided
/// (Lean's `runFrontend` forgets its snapshot tree, which holds the module's environment). spec 044
/// OQ2: a session's run ends long before the process: the session takes the reference instead,
/// and releases it when it ends, as a forked child's exit gave its memory back (each session of a
/// `lake build` worker kept its module's snapshot tree and environment, 17.4 MiB for an empty
/// module).
#[abi(frame)]
pub fn lean_runtime_forget(o: Owned) {
    // the caller's owned reference, which the bound session (or, with none, nobody) takes
    crate::session::take(o.into_raw() as usize);
}

// ---------------------------------------------------------------------------------------------
// Entries implemented in slean-rt-std on lean-obj's safe API (`export!`'s `native` form, with
// slean-rt's `abi` feature), declared here for the runtime's own callers and for Rust code that
// calls them by these names.

#[abi]
unsafe extern "C-unwind" {
    pub fn lean_array_mk(lst: lean_obj_arg) -> lean_obj_res;
    pub fn lean_array_to_list(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_mk_array(n: lean_obj_arg, v: lean_obj_arg) -> lean_obj_res;
    pub fn lean_byte_array_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    /// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
    pub fn lean_byte_array_compare(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> u8;
    pub fn lean_byte_array_mk(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_byte_array_data(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_byte_array_hash(a: b_lean_obj_arg) -> u64;
    pub fn lean_float_array_mk(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_float_array_data(a: lean_obj_arg) -> lean_obj_res;
}

/// Puts `v` after the last element of the array `a`, and gives `a`.
///
/// # Safety
/// `a` is a live array that this call alone holds, with room for one more element, which takes over
/// the caller's reference `v`.
#[inline(always)]
pub unsafe fn array_push_in_room(a: *mut lean_object, v: *mut lean_object) -> *mut lean_object {
    // SAFETY: O2: the slot after the last is within the capacity (the caller's contract), and no one
    // else reads the array.
    unsafe {
        let arr = lean_to_array(a);
        let sz = (*arr).m_size;
        *lean_array_cptr(a).add(sz) = v;
        (*arr).m_size = sz + 1;
    }
    a
}

/// `v` after the last element of the scalar array `a`, in place when it is exclusive with room, as
/// [`Owned::array_push`].
///
/// # Safety
/// `a` is a live scalar array of `T`s, whose reference the caller gives up; the result is its
/// caller's.
#[inline(always)]
unsafe fn sarray_push<T: Copy>(a: *mut lean_object, v: T) -> *mut lean_object {
    // SAFETY: O2: exclusive, with room (checked).
    unsafe {
        if lean_is_exclusive(a) && lean_sarray_capacity(a) > lean_sarray_size(a) {
            return sarray_push_in_room(a, v);
        }
        sarray_push_growing(a, v)
    }
}

/// # Safety
/// As [`sarray_push`].
#[inline(never)]
unsafe fn sarray_push_growing<T: Copy>(a: *mut lean_object, v: T) -> *mut lean_object {
    // SAFETY: O1, O2: the owned array comes back exclusive with room for one more element.
    unsafe {
        let size = lean_sarray_size(a) + 1;
        let r = lean_sarray_ensure_exclusive(lean_sarray_ensure_capacity(a, size, false));
        sarray_push_in_room(r, v)
    }
}

/// # Safety
/// As [`array_push_in_room`], of a scalar array of `T`s.
#[inline(always)]
unsafe fn sarray_push_in_room<T: Copy>(a: *mut lean_object, v: T) -> *mut lean_object {
    // SAFETY: O2: the slot after the last is within the capacity (the caller's contract), and no one
    // else reads the array.
    unsafe {
        let s = lean_to_sarray(a);
        *lean_sarray_cptr(a).cast::<T>().add((*s).m_size) = v;
        (*s).m_size += 1;
    }
    a
}

/// The array `a`, whose only reference is the caller's whatever its `count` says, with room for `cap` elements, at least those that it has: its elements,
/// its marks and its count stay. It lies elsewhere then, or gets longer where it is ([`crate::alloc::grown`]).
///
/// # Safety
/// As it says; the caller gives the reference up for the one that comes back.
#[inline(always)]
unsafe fn array_with_room(a: *mut lean_object, cap: usize, count: i32) -> *mut lean_object {
    // SAFETY: the caller's.
    unsafe {
        match crate::alloc::may_grow(lean_array_byte_size(a)) {
            true => large_array_with_room(a, cap, count),
            false => array_moved(a, cap, count),
        }
    }
}

/// [`array_with_room`] for an array whose block may get longer.
///
/// # Safety
/// As there.
#[inline(never)]
unsafe fn large_array_with_room(a: *mut lean_object, cap: usize, count: i32) -> *mut lean_object {
    // SAFETY: the caller's; the new block has room for `cap` elements.
    unsafe {
        let more = lean_usize_add_checked(24, lean_usize_mul_checked(8, cap));
        let Some(r) = crate::alloc::grown(a, lean_array_byte_size(a), more) else {
            return array_moved(a, cap, count);
        };
        (*lean_to_array(r)).m_capacity = cap;
        r
    }
}

/// From how many elements on an array is large: its numbers are looked at in groups then (spec 010 FR123). Nearly all arrays are shorter, and nothing of this may cost them anything: they
/// go one by one, and what's for the large ones is code of its own.
const LARGE: usize = 512;

/// How many of these `n` elements come before the first group that has an object in it: numbers, which nobody counts, so whoever counts an array's elements, or lets go of them, goes on
/// behind these.
///
/// # Safety
/// `elements` points to `n` of them.
#[inline(always)]
unsafe fn numbers_first(elements: *const *mut lean_object, n: usize) -> usize {
    const GROUP: usize = 8;
    let mut k = 0;
    while n - k >= GROUP {
        // SAFETY: a whole group is left (the caller's `n`); an element is a word.
        let group = unsafe { &*elements.add(k).cast::<[usize; GROUP]>() };
        // (a number's lowest bit is set, an object's not)
        if group.iter().fold(1, |all, x| all & x) == 0 {
            break;
        }
        k += GROUP;
    }
    k
}

/// Copies the `n` elements of a [`LARGE`] array, each object among them counted once more.
///
/// # Safety
/// `src` points to `n` elements that somebody holds, and `dst`, which is somewhere else, has room for them.
#[cold]
#[inline(never)]
unsafe fn copy_large(src: *const *mut lean_object, dst: *mut *mut lean_object, n: usize) {
    // SAFETY: the caller's; O2: the copy holds each of its objects once.
    unsafe {
        let numbers = numbers_first(src, n);
        core::ptr::copy_nonoverlapping(src, dst, numbers);
        for i in numbers..n {
            let x = *src.add(i);
            lean_inc(x);
            *dst.add(i) = x;
        }
    }
}

/// Lets go of what the dead [`LARGE`] array `o` holds, by the worklist `todo`, which it returns, and gives its block back.
///
/// # Safety
/// O4: `o` is a dead array.
#[cold]
#[inline(never)]
unsafe fn free_large(o: *mut lean_object, mut todo: *mut lean_object) -> *mut lean_object {
    // SAFETY: O1, O4: its elements go to the worklist, but for numbers, and its block to its allocator.
    unsafe {
        let (it, n) = (lean_array_cptr(o), lean_array_size(o));
        for i in numbers_first(it, n)..n {
            dec_todo(*it.add(i), &mut todo);
        }
        crate::alloc::dealloc(o, lean_array_byte_size(o));
    }
    todo
}

/// Whether a copy of `a` for want of the only count ends the process (`LEAN_ABORT_ON_NONLINEAR`).
///
/// # Safety
/// `a` is a live array.
#[inline(always)]
unsafe fn array_may_not_be_copied(a: *mut lean_object) -> bool {
    // SAFETY: the caller's.
    let is_marked = unsafe { lean_array_is_marked_linear(a) };
    is_marked && slean_base::env::LEAN_ABORT_ON_NONLINEAR.is_set()
}

/// [`array_with_room`] in a new block.
///
/// # Safety
/// As there.
#[inline(always)]
unsafe fn array_moved(a: *mut lean_object, cap: usize, count: i32) -> *mut lean_object {
    // SAFETY: the caller's; the new block has room for `cap` elements, and the old one goes without them.
    unsafe {
        let (had, sz) = (lean_array_byte_size(a), lean_array_size(a));
        let r = lean_alloc_array(sz, cap);
        lean_internal_set_rc(r, count);
        if lean_array_is_marked_linear(a) {
            lean_array_mark_linear_core(r);
        }
        core::ptr::copy_nonoverlapping(lean_array_cptr(a), lean_array_cptr(r), sz);
        crate::alloc::dealloc(a, had);
        r
    }
}

impl Owned {
    /// [`lean_copy_expand_array`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_expand_array(self, expand: bool) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_copy_expand_array`'s Lean signature declares them (the
        // frame's contract); O1, O2: the owned array `a` is copied into a fresh one with room for
        // its elements: moved when `a` is exclusive (its block freed without releasing them), else
        // retained one by one before `a` is released.
        unsafe {
            Owned::from_raw({
                // (one that gets its elements when somebody first reads it: spec 017 FR72)
                with_entries(a);
                let mut cap = lean_array_capacity(a);
                if expand {
                    cap = (cap + 1) * 2;
                }
                if lean_is_exclusive(a) {
                    return Owned::from_raw(array_with_room(a, cap, 1));
                }
                let sz = lean_array_size(a);
                let r = lean_alloc_array(sz, cap);
                if lean_array_is_marked_linear(a) {
                    lean_array_mark_linear_core(r);
                }
                let src = lean_array_cptr(a);
                let dst = lean_array_cptr(r);
                if sz >= LARGE {
                    copy_large(src, dst, sz);
                } else {
                    for i in 0..sz {
                        let x = *src.add(i);
                        lean_inc(x);
                        *dst.add(i) = x;
                    }
                }
                lean_dec(a);
                r
            })
        }
    }

    /// [`lean_copy_expand_array_nonlinear`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_expand_array_nonlinear(self, expand: bool) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_copy_expand_array_nonlinear`'s Lean signature declares them
        // (the frame's contract); as `lean_copy_expand_array`, whose arguments these are.
        unsafe {
            Owned::from_raw({
                if array_may_not_be_copied(a) {
                    internal_panic(b"array marked by `Array.markLinear` was used non-linearly");
                }
                lean_copy_expand_array(a, expand)
            })
        }
    }

    /// [`lean_array_push`] (spec 003 FR19). An exclusive array with room takes the element without
    /// having saved a register: programs push far more often than arrays grow.
    #[inline(always)]
    pub(crate) fn array_push(self, v: Owned) -> Owned {
        let a = self.into_raw();
        // SAFETY: the object as `lean_array_push`'s Lean signature declares it (the frame's
        // contract); O1, O2: an exclusive array with room takes the owned `v` in its first free
        // slot.
        unsafe {
            if lean_is_exclusive(a) && lean_array_capacity(a) > lean_array_size(a) {
                return Owned::from_raw(array_push_in_room(a, v.into_raw()));
            }
            Owned::from_raw(a).array_push_growing(v)
        }
    }

    /// [`Owned::array_push`] when the array is shared or full.
    #[inline(never)]
    fn array_push_growing(self, v: Owned) -> Owned {
        let a = self.into_raw();
        let v = v.into_raw();
        // SAFETY: the objects as `lean_array_push`'s Lean signature declares them (the frame's
        // contract); O1, O2: the result is exclusive with room for one more element, which takes
        // the owned `v`; a multi-threaded `a` with a count of -1 is held by this call alone (a
        // reference another thread holds is one more count), so nothing reads it while it grows,
        // and `v` is marked multi-threaded before a multi-threaded array reaches it.
        unsafe {
            Owned::from_raw({
                let r = if lean_is_exclusive(a) {
                    lean_copy_expand_array(a, true)
                } else if lean_internal_get_rc(a) == -1 && !array_may_not_be_copied(a) {
                    // spec 010 FR53: a multi-threaded array the caller holds the only reference to (an
                    // `IO.Ref`'s value taken out of a shared reference) grows in place, as an exclusive one
                    // does (one that's marked linear doesn't where a copy ends the process, FR70: Lean's code copies it): a session's registries (`persistentEnvExtensionsRef.modify (·.push ext)`) were
                    // copied whole at each of its modules' registrations, and the copy then marked
                    // element by element (1.5% of a cold Mathlib cone's cycles in lake workers of 8
                    // sessions, quadratic in the extensions). The count was read Relaxed: the other
                    // threads' last uses of the array (each before the release of its reference) come
                    // before this call's writes and free only with an acquire here, as in
                    // `Arc::get_mut` (alloc-proof's model; `Obj::make_mut` has the same). An acquire load
                    // of the count rather than `Arc::get_mut`'s fence, which ThreadSanitizer does not
                    // model (spec 044 FR31: the multi-session run under it read the fence as a race
                    // between this free and the other thread's decrement).
                    crate::lean::lean_rc_atomic(a).load(Ordering::Acquire);
                    lean_mark_mt(v);
                    // (its elements are multi-threaded already, and so is `v`)
                    if lean_array_capacity(a) > lean_array_size(a) {
                        a
                    } else {
                        array_with_room(a, (lean_array_capacity(a) + 1) * 2, -1)
                    }
                } else {
                    lean_copy_expand_array_nonlinear(
                        a,
                        lean_array_capacity(a) < 2 * lean_array_size(a) + 1,
                    )
                };
                array_push_in_room(r, v)
            })
        }
    }

    /// [`lean_copy_sarray`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_sarray(self, cap: usize) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_copy_sarray`'s Lean signature declares them (the frame's
        // contract); O1, O2: the owned scalar array's bytes go into a fresh one of capacity `cap`
        // (at least its size, the callers' contract), then `a` is released.
        unsafe {
            Owned::from_raw({
                let esz = lean_sarray_elem_size(a);
                let sz = lean_sarray_size(a);
                let had = lean_sarray_byte_size(a);
                if crate::alloc::may_grow(had)
                    && lean_is_exclusive(a)
                    && !lean_alloc_sarray_would_overflow(esz, cap)
                    && let Some(r) = crate::alloc::grown(a, had, 24 + esz as usize * cap)
                {
                    (*lean_to_sarray(r)).m_capacity = cap;
                    return Owned::from_raw(r);
                }
                let r = lean_alloc_sarray(esz, sz, cap);
                if lean_sarray_is_marked_linear(a) {
                    lean_sarray_mark_linear_core(r);
                }
                core::ptr::copy_nonoverlapping(
                    lean_sarray_cptr(a),
                    lean_sarray_cptr(r),
                    esz as usize * sz,
                );
                lean_dec(a);
                r
            })
        }
    }

    /// [`lean_copy_byte_array`]: a copy with the original's capacity.
    pub(crate) fn copy_sarray_whole(self) -> Owned {
        // SAFETY: a live scalar array, as `lean_copy_byte_array`'s Lean signature declares it.
        let cap = unsafe { lean_sarray_capacity(self.borrow().obj()) };
        self.copy_sarray(cap)
    }

    /// [`lean_copy_sarray_nonlinear`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_sarray_nonlinear(self, cap: usize) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_copy_sarray_nonlinear`'s Lean signature declares them (the
        // frame's contract); as `lean_copy_sarray`, whose arguments these are.
        unsafe {
            Owned::from_raw({
                if lean_sarray_is_marked_linear(a)
                    && slean_base::env::LEAN_ABORT_ON_NONLINEAR.is_set()
                {
                    internal_panic(b"scalar array marked by `markLinear` was used non-linearly");
                }
                lean_copy_sarray(a, cap)
            })
        }
    }

    /// [`lean_sarray_ensure_capacity`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn sarray_ensure_capacity(self, min_cap: usize, exact: bool) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_sarray_ensure_capacity`'s Lean signature declares them (the
        // frame's contract); O2: the owned `a` is returned or passed on owned.
        unsafe {
            Owned::from_raw({
                let cap = lean_sarray_capacity(a);
                if min_cap <= cap {
                    a
                } else if lean_is_exclusive(a) {
                    lean_copy_sarray(a, if exact { min_cap } else { min_cap * 2 })
                } else {
                    lean_copy_sarray_nonlinear(a, if exact { min_cap } else { min_cap * 2 })
                }
            })
        }
    }

    /// [`lean_byte_array_push`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn byte_array_push(self, b: u8) -> Owned {
        // SAFETY: the object as `lean_byte_array_push`'s Lean signature declares it (the frame's
        // contract): an owned array of bytes.
        unsafe { Owned::from_raw(sarray_push(self.into_raw(), b)) }
    }

    /// [`lean_float_array_push`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn float_array_push(self, d: f64) -> Owned {
        // SAFETY: the object as `lean_float_array_push`'s Lean signature declares it (the frame's
        // contract): an owned array of floats.
        unsafe { Owned::from_raw(sarray_push(self.into_raw(), d)) }
    }

    /// [`lean_st_mk_ref`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn st_mk_ref(self) -> Owned {
        let a = self.into_raw();
        // SAFETY: the objects as `lean_st_mk_ref`'s Lean signature declares them (the frame's
        // contract); O1, O2: a fresh 16-byte ref cell (header and value), which takes the owned
        // `a`; a cell of the builtin initialization gets one more reference, which nothing
        // releases.
        unsafe {
            Owned::from_raw({
                let o = lean_alloc_small_object(16);
                lean_set_st_header(o, LeanRef as u32, 0);
                (*lean_to_ref(o)).m_value = a;
                crate::init_watch::note_create(o);
                // spec 044 FR2: a cell of the builtin initialization, a global cell once it is frozen
                if crate::session::tracking() {
                    lean_inc_ref(o);
                    crate::session::note_pristine(o as usize);
                }
                o
            })
        }
    }
}

/// The second half of a name's header ([`header_rest`]): 32 bytes, for two objects (the prefix and the last component) and the
/// hash, and which of them it is, a `Name.str` or a `Name.num`.
const NAME_STR: u32 = 32 | 2 << 16 | 1 << 24;
const NAME_NUM: u32 = 32 | 2 << 16 | 2 << 24;

/// The second half of an object's header: its size, how many objects it has, and its kind.
///
/// # Safety
/// `o` is a live object.
#[inline(always)]
unsafe fn header_rest(o: *mut lean_object) -> u32 {
    // SAFETY: the caller's contract; a header is two words of 32 bits.
    unsafe { *(o as *const u32).add(1) }
}

/// The answer that two objects' headers give, which are compared as names; `None` where both are names of one kind. A name is
/// never the same as something else, which a module's file can have in its place (spec 003 FR31), and nothing of that is read.
///
/// # Safety
/// Each is a scalar or a live object.
#[inline(always)]
unsafe fn by_headers(n1: *mut lean_object, n2: *mut lean_object) -> Option<u8> {
    if n1 == n2 {
        return Some(1);
    }
    if lean_is_scalar(n1) || lean_is_scalar(n2) {
        return Some(0);
    }
    // SAFETY: the caller's contract: both are objects.
    let (kind, other) = unsafe { (header_rest(n1), header_rest(n2)) };
    let names = kind == other && (kind == NAME_STR || kind == NAME_NUM);
    (!names).then_some(0)
}

/// Whether two names of one kind that have one hash are the same, part by part. (Out of line, so that who compares two with
/// different hashes, as nearly everybody does, saves no registers for it.)
///
/// # Safety
/// Both are live objects, and names of one kind by their headers.
#[inline(never)]
unsafe fn same_parts(mut n1: *mut lean_object, mut n2: *mut lean_object) -> u8 {
    loop {
        // SAFETY: a name has two fields, each a scalar or a live object. (One that's no string has as many bytes as its
        // size is read of; who compares the two then asks what they are, as for the numbers.)
        unsafe {
            let (c1, c2) = (lean_ctor_get(n1, 1), lean_ctor_get(n2, 1));
            let same = match header_rest(n1) == NAME_STR {
                true if c1 == c2 => true,
                true if lean_is_scalar(c1) || lean_is_scalar(c2) => false,
                true => lean_string_eq(c1, c2),
                false => lean_nat_eq(c1, c2),
            };
            if !same {
                return 0;
            }
            (n1, n2) = (lean_ctor_get(n1, 0), lean_ctor_get(n2, 0));
            if let Some(answer) = by_headers(n1, n2) {
                return answer;
            }
        }
    }
}

impl Borrowed<'_> {
    /// [`lean_byte_array_copy_slice`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn byte_array_copy_slice(
        self,
        o_src_off: Owned,
        dest: Owned,
        o_dest_off: Owned,
        o_len: Owned,
        exact: bool,
    ) -> Owned {
        // SAFETY: the objects as `lean_byte_array_copy_slice`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(byte_array_copy_slice_raw(
                self.obj(),
                o_src_off.into_raw(),
                dest.into_raw(),
                o_dest_off.into_raw(),
                o_len.into_raw(),
                exact,
            ))
        }
    }

    /// [`lean_name_eq`] (spec 003 FR19). slean's own code calls it with what it takes for names, and a module's file can
    /// have something else there: an object is read as a name's only where its header says that it's one (spec 003 FR31).
    #[inline(always)]
    pub(crate) fn name_eq(self, n2: Borrowed<'_>) -> u8 {
        let (n1, n2) = (self.obj(), n2.obj());
        // SAFETY: O1: each is a scalar or a live object, borrowed for the call (the frame's contract), and a name has a hash.
        unsafe {
            match by_headers(n1, n2) {
                Some(answer) => answer,
                None if lean_name_hash_ptr(n1) != lean_name_hash_ptr(n2) => 0,
                None => same_parts(n1, n2),
            }
        }
    }

    /// [`lean_st_ref_get`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn st_ref_get(self) -> Owned {
        let r = self.obj();
        // SAFETY: the objects as `lean_st_ref_get`'s Lean signature declares them (the frame's
        // contract); O1, O3: a ref shared between threads is read by taking its value out of the
        // slot (so no other thread frees it meanwhile), counting a new reference and putting it
        // back; a scalar is read without the take: the load is the ref's value at that moment and a
        // scalar is neither counted nor freed (its bits are never dereferenced). A thread-local ref
        // is read in place. spec 044 FR3: the cell read is the one a bound session uses for `r`
        // (`r` itself but for a global cell), alive while the session lives, which outlasts this
        // call.
        unsafe {
            Owned::from_raw('raw: {
                let r = crate::session::cell_of(r);
                if ref_maybe_mt(r) {
                    let a = mt_ref_val(r);
                    // A scalar value (a `Bool` flag, a cancellation token's state: `IO.checkSystem`
                    // reads one per call) skips the take's two swaps. A null slot (taken by another
                    // thread) or an object goes the counted way.
                    let v = a.load(Ordering::Acquire);
                    if lean_is_scalar(v) {
                        break 'raw v;
                    }
                    // owning the slot's reference while counting a new one: another thread could otherwise
                    // replace the value and free it in between
                    let v = mt_take(a);
                    lean_inc(v);
                    // spec 010 FR61: `v` goes back only into the slot this read emptied. A value another
                    // thread stored meanwhile (`lean_st_ref_put`, v4.33's and v4.34's `ST.Ref.set`, stores
                    // into a taken slot) stays: the read comes before that write, and the slot's
                    // reference to `v`, which the read took, is released. Lean's runtime puts `v` back
                    // over the newer value, and that write is lost.
                    if a.compare_exchange(
                        core::ptr::null_mut(),
                        v,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                    )
                    .is_err()
                    {
                        lean_dec(v);
                    }
                    v
                } else {
                    let v = (*lean_to_ref(r)).m_value;
                    lean_inc(v);
                    v
                }
            })
        }
    }

    /// [`lean_st_ref_take`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn st_ref_take(self) -> Owned {
        let r = self.obj();
        // SAFETY: the objects as `lean_st_ref_take`'s Lean signature declares them (the frame's
        // contract); O1, O2: the slot's reference moves to the caller, leaving the slot null (taken
        // out atomically when the ref is shared between threads). spec 044 FR3: the cell a bound
        // session uses for `r`, alive while the session lives.
        unsafe {
            Owned::from_raw({
                crate::init_watch::note_write(r);
                let r = crate::session::cell_of(r);
                if ref_maybe_mt(r) {
                    let v = mt_take(mt_ref_val(r));
                    // spec 010 FR61: this thread fills the slot again (`modify`'s put)
                    TAKEN.with(|t| {
                        slean_base::mem::with_room(&mut *t.borrow_mut()).push(r as usize)
                    });
                    v
                } else {
                    let v = (*lean_to_ref(r)).m_value;
                    (*lean_to_ref(r)).m_value = core::ptr::null_mut();
                    v
                }
            })
        }
    }

    /// [`lean_st_ref_put`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn st_ref_put(self, a: Owned) -> Owned {
        // SAFETY: the objects as `lean_st_ref_put`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(st_ref_put_raw(self.obj(), a.into_raw())) }
    }

    /// [`lean_st_ref_swap`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn st_ref_swap(self, a: Owned) -> Owned {
        let r = self.obj();
        let a = a.into_raw();
        // SAFETY: the objects as `lean_st_ref_swap`'s Lean signature declares them (the frame's
        // contract); O1, O2, O3: the owned `a` replaces the slot's value, whose reference moves to
        // the caller (atomically, waiting while another thread has the value out, when the ref is
        // shared). spec 044 FR3: the cell a bound session uses for `r`, alive while the session
        // lives.
        unsafe {
            Owned::from_raw('raw: {
                crate::init_watch::note_write(r);
                let r = crate::session::cell_of(r);
                if ref_maybe_mt(r) {
                    lean_mark_mt(a);
                    let v = mt_ref_val(r);
                    loop {
                        let old = v.load(Ordering::SeqCst);
                        if old.is_null() {
                            mt_wait(v);
                        } else if v
                            .compare_exchange(old, a, Ordering::SeqCst, Ordering::SeqCst)
                            .is_ok()
                        {
                            break 'raw old;
                        }
                    }
                } else {
                    let old = (*lean_to_ref(r)).m_value;
                    if old.is_null() {
                        internal_panic(b"null reference read");
                    }
                    (*lean_to_ref(r)).m_value = a;
                    old
                }
            })
        }
    }
}

#[abi(frame)]
pub fn lean_copy_expand_array(a: Owned, expand: bool) -> Owned {
    a.copy_expand_array(expand)
}

#[abi(frame)]
#[inline(never)]
pub fn lean_copy_expand_array_nonlinear(a: Owned, expand: bool) -> Owned {
    a.copy_expand_array_nonlinear(expand)
}

#[abi(frame)]
pub fn lean_array_push(a: Owned, v: Owned) -> Owned {
    a.array_push(v)
}

#[abi(frame)]
pub fn lean_copy_sarray(a: Owned, cap: usize) -> Owned {
    a.copy_sarray(cap)
}

#[abi(frame)]
#[inline(never)]
pub fn lean_copy_sarray_nonlinear(a: Owned, cap: usize) -> Owned {
    a.copy_sarray_nonlinear(cap)
}

/// Lean v4.33's and v4.34's name for a byte array's copy: C that stock Lean's `lean.h` of those versions
/// compiled calls it (slean's own `lean.h` calls [`lean_copy_sarray`]).
#[abi(frame)]
pub fn lean_copy_byte_array(a: Owned) -> Owned {
    a.copy_sarray_whole()
}

/// [`lean_copy_byte_array`] of an array of floats.
#[abi(frame)]
pub fn lean_copy_float_array(a: Owned) -> Owned {
    a.copy_sarray_whole()
}

#[abi(frame)]
pub fn lean_sarray_ensure_capacity(a: Owned, min_cap: usize, exact: bool) -> Owned {
    a.sarray_ensure_capacity(min_cap, exact)
}

#[abi(frame)]
pub fn lean_byte_array_push(a: Owned, b: u8) -> Owned {
    a.byte_array_push(b)
}

#[abi(frame)]
pub fn lean_byte_array_copy_slice(
    src: Borrowed<'_>,
    o_src_off: Owned,
    dest: Owned,
    o_dest_off: Owned,
    o_len: Owned,
    exact: bool,
) -> Owned {
    src.byte_array_copy_slice(o_src_off, dest, o_dest_off, o_len, exact)
}

#[abi(frame)]
pub fn lean_float_array_push(a: Owned, d: f64) -> Owned {
    a.float_array_push(d)
}

#[abi(frame)]
pub fn lean_name_eq(n1: Borrowed<'_>, n2: Borrowed<'_>) -> u8 {
    n1.name_eq(n2)
}

#[abi(frame)]
pub fn lean_st_mk_ref(a: Owned) -> Owned {
    a.st_mk_ref()
}

/// A shared cell that a step reads or writes holds what others put there (spec 027 FR75).
///
/// # Safety
/// `r` is a live reference cell.
#[inline]
unsafe fn reached(r: b_lean_obj_arg) {
    // SAFETY: the caller's contract.
    let is_shared = || unsafe { ref_maybe_mt(r) };
    if slean_base::step::now() != 0 && is_shared() {
        slean_base::step::reaches(r as usize);
    }
    // (another thread may wait for what's put there, and look)
    if slean_base::goes::is_one() && is_shared() {
        slean_base::goes::now();
    }
}

#[abi(frame)]
pub fn lean_st_ref_get(r: Borrowed<'_>) -> Owned {
    // SAFETY: a live reference cell (the function's Lean signature).
    unsafe {
        reached(r.obj());
        crate::cell_reads::settle(r.obj());
        crate::cell_reads::read(r.obj());
        crate::states::leave(r.obj());
    }
    r.st_ref_get()
}

/// [`lean_st_ref_get`] for slean's own code: told to no one ([`crate::cell_reads`]).
///
/// # Safety
/// `r` is a live reference cell.
#[inline]
pub unsafe fn cell_get(r: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: a live cell (the caller's contract), borrowed for the call.
    unsafe { <Borrowed<'_> as crate::frame::FromC>::from_c(r) }
        .st_ref_get()
        .into_raw()
}

/// [`lean_st_ref_take`] for slean's own code.
///
/// # Safety
/// As [`cell_get`]; the cell's value is put back by [`cell_put`].
#[inline]
pub unsafe fn cell_take(r: b_lean_obj_arg) -> lean_obj_res {
    // SAFETY: a live cell (the caller's contract), borrowed for the call.
    unsafe { <Borrowed<'_> as crate::frame::FromC>::from_c(r) }
        .st_ref_take()
        .into_raw()
}

/// [`lean_st_ref_put`] for slean's own code: told ([`crate::cell_reads`]) when the cell is persistent,
/// a registry or a cache every command reaches.
///
/// # Safety
/// `r` is a live reference cell and `a` an owned object or scalar.
#[inline]
pub unsafe fn cell_put(r: b_lean_obj_arg, a: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the caller's contract.
    unsafe { crate::cell_reads::told_of(r, true, || st_ref_put_raw(r, a)) }
}

/// Whether this thread has taken the value of the cell `r` out of it, and hasn't put one back yet.
pub(crate) fn is_taken(r: *mut lean_object) -> bool {
    TAKEN.with_borrow(|t| t.contains(&(r as usize)))
}

/// What the cell `r` holds is taken out while `f` looks at it, so that nobody else reads or writes it meanwhile, and put back; or what `f` says instead, which is told of as a write
/// ([`crate::cell_reads`]). Where somebody else has it out right now this waits, or with `at_once` returns without having asked `f`: whoever holds one cell already mustn't wait for another.
///
/// # Safety
/// `r` is a live reference cell, and `f` gives an owned object or a scalar.
pub unsafe fn cell_exchange(
    r: b_lean_obj_arg,
    at_once: bool,
    f: impl FnOnce(b_lean_obj_arg) -> Option<lean_obj_res>,
) {
    // SAFETY: a live cell (the caller's contract), as the one the bound session has for it; the value taken out is ours until it's put back, or released once another one is there.
    unsafe {
        let cell = crate::session::cell_of(r);
        let was = match at_once && ref_maybe_mt(cell) {
            false => cell_take(r),
            true => {
                let was = mt_ref_val(cell).swap(core::ptr::null_mut(), Ordering::SeqCst);
                if was.is_null() {
                    return;
                }
                TAKEN
                    .with(|t| slean_base::mem::with_room(&mut *t.borrow_mut()).push(cell as usize));
                was
            }
        };
        match f(was) {
            None => {
                st_ref_put_raw(r, was);
            }
            Some(now) => {
                crate::cell_reads::takes(r);
                crate::cell_reads::told_of(r, false, || st_ref_put_raw(r, now));
                lean_dec(was);
            }
        }
    }
}

#[abi(frame)]
pub fn lean_st_ref_take(r: Borrowed<'_>) -> Owned {
    // SAFETY: a live reference cell (the function's Lean signature).
    unsafe {
        reached(r.obj());
        crate::cell_reads::settle(r.obj());
        crate::cell_reads::takes(r.obj());
        crate::states::leave(r.obj());
    }
    r.st_ref_take()
}

/// Lean's code puts `a` into the cell `r`, whatever is in it.
#[inline(always)]
fn put_by_lean(r: Borrowed<'_>, a: Owned) -> Owned {
    // SAFETY: a live reference cell (the callers' Lean signature).
    unsafe {
        reached(r.obj());
        crate::cell_reads::settle(r.obj());
    }
    let puts = || {
        let u = r.st_ref_put(a);
        // SAFETY: a live reference cell (the callers' Lean signature).
        unsafe { crate::states::written(r.obj()) };
        u
    };
    // SAFETY: a live reference cell (the callers' Lean signature), which that writes.
    unsafe { crate::cell_reads::told_of(r.obj(), false, puts) }
}

#[abi(frame)]
pub fn lean_st_ref_put(r: Borrowed<'_>, a: Owned) -> Owned {
    put_by_lean(r, a)
}

// spec 036 FR4: v4.33's and v4.34's `ST.Prim.Ref.set` is this extern (v4.35 defines `Ref.set` in
// terms of `Ref.swap` and introduces `lean_st_ref_put` for `modifyUnsafe`'s put-back; v4.34's
// `modifyUnsafe` calls `take` followed by `set`, so `lean_st_ref_set` must write into a taken
// (null) cell just like `lean_st_ref_put`).
#[abi(frame)]
pub fn lean_st_ref_set(r: Borrowed<'_>, a: Owned) -> Owned {
    put_by_lean(r, a)
}

#[abi(frame)]
pub fn lean_st_ref_swap(r: Borrowed<'_>, a: Owned) -> Owned {
    // SAFETY: a live reference cell (the function's Lean signature).
    unsafe {
        reached(r.obj());
        crate::cell_reads::settle(r.obj());
        crate::states::leave(r.obj());
    }
    // SAFETY: a live reference cell (the function's Lean signature), which that writes.
    unsafe { crate::cell_reads::told_of(r.obj(), false, || r.st_ref_swap(a)) }
}
