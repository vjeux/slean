//! The Lean runtime ABI that slean-ir uses, as in Lean v4.36.0's `lean.h`.
//!
//! The static-inline functions of `lean.h` are ported here with the same names and semantics
//! (release configuration: mimalloc, 64-bit). The exported runtime functions they rely on are
//! resolved at run time with `dlsym`, either from Lean's `libleanshared` (see [`load_toolchain`])
//! or from the running process when the runtime is linked in (see [`load_process`]).
//!
//! This module is temporary: once `slean-rt` provides `slean_rt::lean` with the same names, this
//! module becomes a re-export of it.

#![allow(non_camel_case_types, clippy::missing_safety_doc)]

use slean_base::sync::OnceLock;
use std::ffi::{CString, c_char, c_int, c_void};
use std::path::{Path, PathBuf};

/// `lean_object`: the header of every heap object.
#[repr(C)]
pub struct lean_object {
    pub m_rc: i32,
    pub m_cs_sz: u16,
    pub m_other: u8,
    pub m_tag: u8,
}

pub type Obj = *mut lean_object;

pub const LEAN_MAX_CTOR_TAG: u8 = 243;
pub const LEAN_PROMISE: u8 = 244;
pub const LEAN_CLOSURE: u8 = 245;
pub const LEAN_ARRAY: u8 = 246;
pub const LEAN_STRUCT_ARRAY: u8 = 247;
pub const LEAN_SCALAR_ARRAY: u8 = 248;
pub const LEAN_STRING: u8 = 249;
pub const LEAN_MPZ: u8 = 250;
pub const LEAN_THUNK: u8 = 251;
pub const LEAN_TASK: u8 = 252;
pub const LEAN_REF: u8 = 253;
pub const LEAN_EXTERNAL: u8 = 254;

pub const LEAN_CLOSURE_MAX_ARGS: usize = 16;
pub const LEAN_OBJECT_SIZE_DELTA: usize = 8;
/// spec 015 FR59: `LEAN_MAX_SMALL_OBJECT_SIZE`, the largest object slean-rt's small-object
/// allocator (`lean_alloc_small_object_core`) takes, which counts the allocation's heartbeat and
/// records its size; past it, `lean_alloc_object` (stock's mimalloc build split at mimalloc's
/// `MI_SMALL_SIZE_MAX`, 1 KiB).
pub const LEAN_MAX_SMALL_OBJECT_SIZE: usize = 4096;
pub const LEAN_MAX_SMALL_NAT: usize = usize::MAX >> 1;
pub const LEAN_RC_STICKY: i32 = i32::MIN + 0x1000_0000;
const LEAN_RC_INC_MAX: usize = 0x10000;

macro_rules! runtime_fns {
    ($($name:ident ( $($a:ident : $t:ty),* ) $(-> $r:ty)? ;)*) => {
        #[allow(non_snake_case)]
        struct Fns {
            $($name: unsafe extern "C-unwind" fn($($t),*) $(-> $r)?,)*
        }

        fn load_fns(lookup: &dyn Fn(&str) -> *mut c_void) -> Result<Fns, String> {
            Ok(Fns {
                $($name: {
                    let p = lookup(stringify!($name));
                    if p.is_null() {
                        return Err(format!("Lean runtime symbol `{}` not found", stringify!($name)));
                    }
                    // SAFETY: the symbol has this C signature in lean.h.
                    unsafe {
                        std::mem::transmute::<*mut c_void, unsafe extern "C-unwind" fn($($t),*) $(-> $r)?>(p)
                    }
                },)*
            })
        }

        $(
            #[inline]
            pub unsafe fn $name($($a: $t),*) $(-> $r)? {
                // SAFETY: the runtime function of this name, bound with lean.h's signature, on
                // arguments meeting its contract (the caller's).
                unsafe { (fns().$name)($($a),*) }
            }
        )*
    };
}

/// The Lean runtime's module initialization (`lean_initialize_runtime_module`) for a process that
/// runs Lean objects outside any Lean code's initialization (`slean build`'s AOT build, whose
/// compiler builds the literals' objects). Safe: slean's runtime makes it idempotent (slean-rt-core
/// `init.rs`), so a process that already initialized the runtime, or calls this twice, is not
/// initialized again.
pub fn initialize_runtime_module() -> Result<(), String> {
    load_process()?;
    // SAFETY: slean's runtime function of this name, idempotent; it takes no arguments.
    unsafe { lean_initialize_runtime_module() };
    Ok(())
}

runtime_fns! {
    lean_initialize_runtime_module();
    lean_initialize();
    lean_io_mark_end_initialization();
    lean_init_task_manager();
    lean_initialize_thread();
    lean_finalize_thread();
    lean_finalize_task_manager();
    lean_set_panic_messages(flag: bool);
    lean_inc_heartbeat();
    lean_alloc_small_object_core(sz: u32) -> Obj;
    lean_alloc_object(sz: usize) -> Obj;
    lean_free_object(o: Obj);
    lean_dec_ref_cold(o: Obj);
    lean_inc_ref_huge_n(o: Obj, n: usize);
    lean_mark_persistent(o: Obj);
    lean_mark_mt(o: Obj);
    lean_apply_n(f: Obj, n: u32, args: *mut Obj) -> Obj;
    lean_apply_m(f: Obj, n: u32, args: *mut Obj) -> Obj;
    lean_mk_string_unchecked(s: *const c_char, sz: usize, len: usize) -> Obj;
    lean_cstr_to_nat(s: *const c_char) -> Obj;
    lean_big_usize_to_nat(n: usize) -> Obj;
    lean_big_uint64_to_nat(n: u64) -> Obj;
    lean_usize_of_big_nat(a: Obj) -> usize;
    lean_uint64_of_big_nat(a: Obj) -> u64;
    lean_float_of_nat(a: Obj) -> f64;
    lean_float32_of_nat(a: Obj) -> f32;
    lean_io_result_show_error(r: Obj);
    lean_mk_io_user_error(s: Obj) -> Obj;
    lean_compacted_region_read(fname: Obj, deps: Obj, w: Obj) -> Obj;
    // `profileit` (library/time_task.cpp): `category` and `opts` borrowed, `f` and `decl` owned.
    lean_profileit(category: Obj, opts: Obj, f: Obj, decl: Obj) -> Obj;
}

/// spec 044: how the interpreter learns the session bound to the calling thread and hands a session
/// a reference to release when it ends (slean-rt-core's `session::bound_session_id`,
/// `session::hold` and `session::hold_init`), set by a process that runs sessions.
/// The binding that changes `id`'s answer calls `slean_base::session_cache::follow` with it, as
/// slean-rt-core's does, so that the interpreter's session caches start over (spec 003 FR22).
#[derive(Clone, Copy)]
pub struct SessionHooks {
    /// The bound session's number, 0 for none.
    pub id: fn() -> u64,
    /// The bound session takes an owned reference to an object (its address).
    pub hold: unsafe fn(usize),
    /// The same for the value of an `[init]` declaration: the session's threads share it, and its tasks
    /// are waited for.
    pub hold_init: unsafe fn(usize),
    /// spec 044 FR51: runs the function, whose allocations outlive the bound session
    /// (`alloc::persistent`).
    pub outliving: fn(&mut dyn FnMut()),
    /// spec 044 FR51: whether the live allocation of Rust's that holds an address, of this size, is a session's
    /// (`alloc::is_a_session_s`).
    pub is_sessions: unsafe fn(usize, usize) -> bool,
}

static SESSION_HOOKS: OnceLock<SessionHooks> = OnceLock::new();

/// spec 044 FR5: sets [`SessionHooks`], once, before any session runs.
pub fn set_session_hooks(hooks: SessionHooks) {
    let _ = SESSION_HOOKS.set(hooks);
    slean_aot_sessions.store(1, std::sync::atomic::Ordering::Release);
}

/// spec 015 FR4, spec 044 OQ1: 1 in a process running sessions ([`set_session_hooks`]), where an
/// ahead-of-time library's object code reads a package constant through
/// `slean_aot_session_const` rather than its module's variable, which a session shares with
/// every other; read by object code (a load and a branch), so exported by name (spec 015 FR15).
#[unsafe(no_mangle)]
#[allow(non_upper_case_globals)]
pub static slean_aot_sessions: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// spec 044 FR5: the number of the session bound to the calling thread, 0 for none or in a process
/// that runs no sessions.
pub fn session_id() -> u64 {
    SESSION_HOOKS.get().map_or(0, |h| (h.id)())
}

/// spec 044 FR51: `f`, which makes what the interpreter keeps for the whole process (codes, names,
/// compiled batches): in a session it is apart from the session's own memory, whose pages go back
/// when the session ends.
pub(crate) fn outliving<R>(f: impl FnOnce() -> R) -> R {
    let Some(hooks) = SESSION_HOOKS.get() else {
        return f();
    };
    let (mut f, mut r) = (Some(f), None);
    (hooks.outliving)(&mut || r = f.take().map(|f| f()));
    r.expect("the hook runs the function")
}

/// spec 044 FR51: whether the memory of `a` is a session's: what the whole process keeps must not hold it, but a
/// copy made in [`outliving`].
pub(crate) fn is_a_session_s<T>(a: &std::sync::Arc<[T]>) -> bool {
    let at = std::sync::Arc::as_ptr(a).cast::<u8>() as usize;
    // (its two counts before it)
    let size = 2 * std::mem::size_of::<usize>() + std::mem::size_of_val(&**a);
    // SAFETY: the allocation of a live `Arc`, which is Rust's allocator's: that of a process that sets the hooks
    // is slean's.
    SESSION_HOOKS
        .get()
        .is_some_and(|h| unsafe { (h.is_sessions)(at, size) })
}

/// The hooks a process running sessions set ([`set_session_hooks`]).
pub fn session_hooks() -> Option<SessionHooks> {
    SESSION_HOOKS.get().copied()
}

static FNS: OnceLock<Fns> = OnceLock::new();

#[inline]
fn fns() -> &'static Fns {
    match FNS.get() {
        Some(f) => f,
        None => panic!("the Lean runtime is not loaded (call slean_ir::abi::load_toolchain)"),
    }
}

unsafe extern "C" {
    #[cfg(unix)]
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    #[cfg(unix)]
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    #[cfg(unix)]
    fn dlerror() -> *mut c_char;
    fn fflush(stream: *mut c_void) -> c_int;
}

#[cfg(windows)]
unsafe fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void {
    use windows_sys::Win32::System::LibraryLoader::{
        GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
        GetModuleHandleExW, GetModuleHandleW, GetProcAddress,
    };
    use windows_sys::Win32::System::ProcessStatus::EnumProcessModules;
    use windows_sys::Win32::System::Threading::GetCurrentProcess;
    type WinSymtabLookup = unsafe extern "C" fn(*const c_char) -> *mut c_void;
    static SYMTAB: OnceLock<Option<WinSymtabLookup>> = OnceLock::new();
    // SAFETY: queries Win32 module handle(s) and slean's in-process PE symbol table (spec 035 FR11)
    // for the NUL-terminated ASCII symbol name `symbol`; the table's module is found from an
    // address in its image (FROM_ADDRESS), without a reference to release (UNCHANGED_REFCOUNT).
    unsafe {
        if !handle.is_null() {
            return GetProcAddress(handle, symbol.cast())
                .map_or(std::ptr::null_mut(), |p| p as *mut c_void);
        }
        let lookup = *SYMTAB.get_or_init(|| {
            // the table is in the image that holds this code: the executable, or slean's
            // libleanshared.dll in a program that imports Lean (spec 035 FR10)
            let mut own = std::ptr::null_mut();
            let at = dlsym as *const ();
            let flags = GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT;
            if GetModuleHandleExW(flags, at.cast(), &mut own) == 0 || own.is_null() {
                return None;
            }
            GetProcAddress(own, c"slean_win_symtab_lookup".as_ptr().cast())
                .map(|p| std::mem::transmute::<_, WinSymtabLookup>(p))
        });
        if let Some(f) = lookup {
            let p = f(symbol);
            if !p.is_null() {
                return p;
            }
        }
        let main = GetModuleHandleW(std::ptr::null());
        if !main.is_null()
            && let Some(p) = GetProcAddress(main, symbol.cast())
        {
            return p as *mut c_void;
        }
        let proc = GetCurrentProcess();
        let mut mods = [std::ptr::null_mut(); 256];
        let mut needed: u32 = 0;
        if EnumProcessModules(
            proc,
            mods.as_mut_ptr(),
            std::mem::size_of_val(&mods) as u32,
            &mut needed,
        ) != 0
        {
            let count = (needed as usize / std::mem::size_of::<*mut c_void>()).min(mods.len());
            for &m in &mods[..count] {
                if !m.is_null()
                    && let Some(p) = GetProcAddress(m, symbol.cast())
                {
                    return p as *mut c_void;
                }
            }
        }
        std::ptr::null_mut()
    }
}

/// Prints an error message on stderr as Lean's C++ code does (`std::cerr << msg`): `std::cerr` is
/// tied to `std::cout`, which flushes the C `stdout` that Lean's `IO` writes to, so output printed
/// before the error appears before it.
pub fn print_error(msg: &str) {
    // SAFETY: `fflush(NULL)` flushes every output stream.
    unsafe { fflush(std::ptr::null_mut()) };
    slean_base::eprintln!("{msg}");
}

type GetHeartbeats = unsafe extern "C" fn() -> u64;
type SetHeartbeats = unsafe extern "C" fn(u64);
/// `void lean::register_thread_finalizer(void (*)(void *), void *)`: no precondition.
type RegisterThreadFinalizer = extern "C" fn(extern "C" fn(*mut c_void), *mut c_void);

/// Lean's `lean::get_num_heartbeats`, `lean::set_heartbeats` and
/// `lean::register_thread_finalizer` (C++ symbols of the runtime, which slean-rt exports too),
/// each `None` when the process has no such symbol (unit tests link no runtime).
fn cxx_fns() -> (
    Option<GetHeartbeats>,
    Option<SetHeartbeats>,
    Option<RegisterThreadFinalizer>,
) {
    static F: slean_base::sync::OnceLock<(usize, usize, usize)> = slean_base::sync::OnceLock::new();
    let &(g, s, r) = F.get_or_init(|| {
        // `uint64_t` is `unsigned long` (`m`) on Linux, `unsigned long long` (`y`) on macOS and
        // Windows (LLP64, spec 035 FR7, FR11).
        #[cfg(any(target_vendor = "apple", target_os = "windows"))]
        let set = lookup_symbol("_ZN4lean14set_heartbeatsEy") as usize;
        #[cfg(not(any(target_vendor = "apple", target_os = "windows")))]
        let set = lookup_symbol("_ZN4lean14set_heartbeatsEm") as usize;
        (
            lookup_symbol("_ZN4lean18get_num_heartbeatsEv") as usize,
            set,
            lookup_symbol("_ZN4lean25register_thread_finalizerEPFvPvES0_") as usize,
        )
    });
    // SAFETY: each address is 0 (`None`: function pointers have the null niche) or the C++
    // function `uint64_t get_num_heartbeats()`, `void set_heartbeats(uint64_t)` or
    // `void register_thread_finalizer(void (*)(void *), void *)`.
    unsafe {
        (
            std::mem::transmute::<usize, Option<GetHeartbeats>>(g),
            std::mem::transmute::<usize, Option<SetHeartbeats>>(s),
            std::mem::transmute::<usize, Option<RegisterThreadFinalizer>>(r),
        )
    }
}

/// Lean's `lean::get_num_heartbeats` and `lean::set_heartbeats`: the only way to read and restore
/// the count without allocating. A runtime without them is an error, not a silent change of every
/// command's heartbeats.
fn heartbeat_fns() -> (GetHeartbeats, SetHeartbeats) {
    match cxx_fns() {
        (Some(get), Some(set), _) => (get, set),
        _ => panic!(
            "slean-ir: the Lean runtime of this process does not export lean::get_num_heartbeats and lean::set_heartbeats; heartbeats would not match Lean's"
        ),
    }
}

/// Runs `f(p)` when this thread ends its Lean code (`lean_finalize_thread`, the end of a task
/// manager thread): Lean's `register_thread_finalizer`, for per-thread state that must be freed
/// while the runtime is alive. Nothing without a runtime (unit tests).
pub fn register_thread_finalizer(f: extern "C" fn(*mut c_void), p: *mut c_void) {
    if let (_, _, Some(register)) = cxx_fns() {
        register(f, p);
    }
}

/// This thread's heartbeats.
pub fn heartbeats() -> u64 {
    // SAFETY: reading this thread's count.
    unsafe { heartbeat_fns().0() }
}

/// Runs `f` without counting its allocations in this thread's heartbeats. For Lean objects
/// slean-ir allocates where Lean's C++ interpreter allocates none (names for lookups, literal
/// values), so that heartbeat limits behave exactly as with Lean.
pub fn without_heartbeats<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(SetHeartbeats, u64);
    impl Drop for Restore {
        fn drop(&mut self) {
            // SAFETY: restoring the count read below.
            unsafe { (self.0)(self.1) }
        }
    }
    let (get, set) = heartbeat_fns();
    // SAFETY: reading this thread's count.
    let _restore = Restore(set, unsafe { get() });
    f()
}

const RTLD_NOW: c_int = 2;
/// `RTLD_GLOBAL`: glibc's 0x100, macOS's 0x8.
#[cfg(not(target_os = "macos"))]
const RTLD_GLOBAL: c_int = 0x100;
/// `RTLD_GLOBAL`: glibc's 0x100, macOS's 0x8.
#[cfg(target_os = "macos")]
const RTLD_GLOBAL: c_int = 0x8;
/// `RTLD_NOLOAD`: only a handle of a library already loaded (glibc's 4, macOS's 0x10).
#[cfg(not(target_os = "macos"))]
const RTLD_NOLOAD: c_int = 4;
#[cfg(target_os = "macos")]
const RTLD_NOLOAD: c_int = 0x10;
/// `RTLD_DEFAULT`: null with glibc, `(void *)-2` on macOS.
#[cfg(not(target_os = "macos"))]
const RTLD_DEFAULT: *mut c_void = std::ptr::null_mut();
/// `RTLD_DEFAULT`: null with glibc, `(void *)-2` on macOS.
#[cfg(target_os = "macos")]
const RTLD_DEFAULT: *mut c_void = std::ptr::without_provenance_mut(usize::MAX - 1);

/// Whether a shared library named `name` (its SONAME, or the name it was loaded under) is loaded
/// in this process. The handle `RTLD_NOLOAD` gives stays open: a loaded library stays loaded.
pub fn is_loaded(name: &str) -> bool {
    let Ok(c) = CString::new(name) else {
        return false;
    };
    // RTLD_NOLOAD loads nothing.
    dl_open(&c, RTLD_NOW | RTLD_NOLOAD).is_ok()
}

/// Runs the module initializer `sym` (`lean_object* sym(uint8_t builtin)`, as `runModInit`
/// does) if this process has it: `None` when it has not; else whether it succeeded, an error
/// shown on stderr as Lean shows it.
pub fn run_initializer(sym: &str, builtin: bool) -> Option<bool> {
    let p = lookup_symbol(sym);
    if p.is_null() {
        return None;
    }
    if !runs_initializer(p as usize) {
        return None;
    }
    // SAFETY: `p` is a module initializer, `lean_object *(uint8_t)` returning an owned `IO`
    // result; the runtime is initialized.
    unsafe {
        let f = std::mem::transmute::<*mut c_void, unsafe extern "C-unwind" fn(u8) -> Obj>(p);
        let r = f(u8::from(builtin));
        let ok = lean_io_result_is_ok(r);
        if ok {
            note_initializer_run(p as usize);
        } else {
            lean_io_result_show_error(r);
        }
        lean_dec(r);
        Some(ok)
    }
}

/// Opens the shared library `path` globally (`RTLD_NOW | RTLD_GLOBAL`), and only that: no
/// heartbeat switch, no listing among the ahead-of-time libraries ([`load_library`]).
pub fn open_library(path: &Path) -> Result<(), String> {
    open_global(path).map(|_| ())
}

/// Symbols defined at run time (code compiled by `slean-ir`), consulted before the process's own
/// (FxHash: SipHash on every symbol lookup cost more than the map's work, spec 015 FR34).
fn registered_symbols() -> &'static slean_base::sync::RwLock<crate::code::FxMap<String, usize>> {
    static S: slean_base::sync::OnceLock<
        slean_base::sync::RwLock<crate::code::FxMap<String, usize>>,
    > = slean_base::sync::OnceLock::new();
    S.get_or_init(Default::default)
}

/// Makes `lookup_symbol(name)` find `addr`.
pub fn register_symbol(name: &str, addr: usize) {
    registered_symbols()
        .write()
        .unwrap()
        .insert(name.to_string(), addr);
    if name.starts_with("initialize_") {
        note_initializers_changed();
    }
}

/// A library was loaded, or a module initializer registered: a module found without a native
/// initializer may have one now (spec 044 FR18: `slean_base::natives`).
pub fn note_initializers_changed() {
    slean_base::natives::note_initializers_changed();
}

/// The compiled code this process does not resolve by name (spec 004 FR26): `(exact names,
/// prefixes)`. The multi-call binary running as one tool hides the packages of the other tools,
/// which that tool's own executable did not link: their initializers would make the interpreter
/// and `runModInit` treat those modules as native here (spec 015 FR16) and run their code with
/// their `builtin_initialize` state never set up.
static HIDDEN: OnceLock<Hidden> = OnceLock::new();

/// [`HIDDEN`]'s names and prefixes as a trie of their bytes: a name walks it only as far as it
/// shares bytes with one of them (spec 015 FR34: comparing every symbol looked up with all of
/// them, twenty for `lean`, cost each module initializer's lookup about 650 instructions).
struct Hidden {
    /// The trie's nodes, the root first.
    nodes: Vec<HiddenNode>,
}

/// A node of [`Hidden`]: the bytes that continue it (sorted, with their nodes), and whether a
/// hidden name or a hidden prefix ends here.
#[derive(Default)]
struct HiddenNode {
    next: Vec<(u8, u32)>,
    exact: bool,
    prefix: bool,
}

impl Hidden {
    fn new(exact: Vec<String>, prefixes: Vec<String>) -> Hidden {
        let mut nodes = vec![HiddenNode::default()];
        let entries = exact.iter().map(|s| (s, false));
        for (s, is_prefix) in entries.chain(prefixes.iter().map(|s| (s, true))) {
            let mut n = 0;
            for &b in s.as_bytes() {
                n = match nodes[n].next.binary_search_by_key(&b, |e| e.0) {
                    Ok(i) => nodes[n].next[i].1 as usize,
                    Err(i) => {
                        nodes.push(HiddenNode::default());
                        let id = nodes.len() - 1;
                        nodes[n].next.insert(i, (b, id as u32));
                        id
                    }
                };
            }
            if is_prefix {
                nodes[n].prefix = true;
            } else {
                nodes[n].exact = true;
            }
        }
        Hidden { nodes }
    }

    /// Whether `name` is one of the names or starts with one of the prefixes ([`hidden_by`]).
    fn hides(&self, name: &str) -> bool {
        let mut n = &self.nodes[0];
        for &b in name.as_bytes() {
            if n.prefix {
                return true;
            }
            match n.next.binary_search_by_key(&b, |e| e.0) {
                Ok(i) => n = &self.nodes[n.next[i].1 as usize],
                Err(_) => return false,
            }
        }
        n.prefix || n.exact
    }
}

/// Hides `exact` names and names starting with one of `prefixes` from [`lookup_symbol`] (see
/// [`HIDDEN`]); the first call wins.
pub fn hide_symbols(exact: Vec<String>, prefixes: Vec<String>) {
    let _ = HIDDEN.set(Hidden::new(exact, prefixes));
}

/// spec 044 FR45: in the process of a tool that runs modules beside its own code (`lake build`'s), the
/// packages whose compiled code `lean` has not, as [`HIDDEN`], and whether the calling thread's
/// code is such a module's run.
static FROM_RUNS: OnceLock<(Hidden, fn() -> bool)> = OnceLock::new();

/// Hides the names [`hide_symbols`] would from a module's run alone: where `in_a_run` says that the
/// calling thread's code is one's ([`FROM_RUNS`]).
pub fn hide_from_runs(exact: Vec<String>, prefixes: Vec<String>, in_a_run: fn() -> bool) {
    let _ = FROM_RUNS.set((Hidden::new(exact, prefixes), in_a_run));
}

/// spec 044 FR45: whether the calling thread's code finds compiled code of this process that is hidden from
/// other code of it ([`hide_from_runs`]).
pub fn shows_only_here() -> bool {
    FROM_RUNS.get().is_some_and(|(_, in_a_run)| !in_a_run())
}

/// Whether `name` is one of `exact` or starts with one of `prefixes`.
pub fn hidden_by(exact: &[String], prefixes: &[String], name: &str) -> bool {
    exact.iter().any(|e| e == name) || prefixes.iter().any(|p| name.starts_with(p.as_str()))
}

/// Whether [`hide_symbols`] hides `name` (and no [`reveal_package`] revealed it since), or
/// [`hide_from_runs`] from the code running here.
pub fn is_hidden(name: &str) -> bool {
    HIDDEN.get().is_some_and(|h| h.hides(name))
        && !REVEALED
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .any(|(exact, prefixes)| hidden_by(exact, prefixes, name))
        || FROM_RUNS
            .get()
            .is_some_and(|(h, in_a_run)| in_a_run() && h.hides(name))
}

/// The names of package `p`'s compiled code that a tool hides (spec 004 FR26): its modules'
/// initializers (`initialize_P`, `initialize_P_…`, in every phase) and its declarations
/// (`l_P_…`, `l___private_P_…`), as exact names and prefixes for [`hide_symbols`].
pub fn package_symbols(p: &str) -> (Vec<String>, Vec<String>) {
    let mut exact = Vec::new();
    let mut prefixes = Vec::new();
    for phase in ["", "runtime_", "meta_"] {
        exact.push(format!("{phase}initialize_{p}"));
        prefixes.push(format!("{phase}initialize_{p}_"));
    }
    prefixes.push(format!("l_{p}_"));
    prefixes.push(format!("l___private_{p}_"));
    (exact, prefixes)
}

/// The packages [`reveal_package`] revealed, as [`package_symbols`].
static REVEALED: slean_base::sync::RwLock<Vec<(Vec<String>, Vec<String>)>> =
    slean_base::sync::RwLock::new(Vec::new());

/// spec 035 FR10: package `p`'s compiled code is visible to [`lookup_symbol`] again, whatever
/// [`hide_symbols`] hid: the program loaded slean's own library under the package's name (Lake
/// names the toolchain's `lib/lean/libLake_shared.so`, a link to slean's `libleanshared`, as the
/// plugin of modules that import Lake). Stock Lean's process then has the package's code linked
/// and initialized by the plugin; slean's has it in its own executable, which `runModInit` now
/// initializes module by module (v4.37 treats a module whose initializer it does not find as
/// having no native code, and every module importing it too: Verso's plugin modules then ran
/// their `[init]` declarations twice, "Option already exists").
pub fn reveal_package(p: &str) {
    let mut revealed = REVEALED.write().unwrap_or_else(|e| e.into_inner());
    let symbols = package_symbols(p);
    if !revealed.contains(&symbols) {
        revealed.push(symbols);
    }
}

/// Looks a symbol up among the registered ones, then in the running process and every library it
/// loaded globally; a name [`hide_symbols`] or [`hide_from_runs`] hides is not found.
pub fn lookup_symbol(name: &str) -> *mut c_void {
    if is_hidden(name) {
        return std::ptr::null_mut();
    }
    if let Some(&p) = registered_symbols().read().unwrap().get(name) {
        return p as *mut c_void;
    }
    dynamic_symbol(name)
}

/// The dynamic linker's process-wide definition of `name` (`dlsym(RTLD_DEFAULT)`), null when none.
/// The name is made a C string on the stack when it fits (every Lean symbol in practice), so that
/// a lookup allocates nothing (spec 015 FR34).
fn dynamic_symbol(name: &str) -> *mut c_void {
    let b = name.as_bytes();
    if b.contains(&0) {
        return std::ptr::null_mut();
    }
    let mut buf = [0u8; 512];
    let heap: CString;
    let p: *const c_char = if b.len() < buf.len() {
        buf[..b.len()].copy_from_slice(b);
        buf.as_ptr().cast()
    } else {
        heap = CString::new(name).expect("no NUL (checked above)");
        heap.as_ptr()
    };
    // SAFETY: dlsym with a NUL-terminated string: `buf` past the name is zeroed, and `heap` is
    // a `CString`; both outlive the call.
    unsafe { dlsym(RTLD_DEFAULT, p) }
}

/// spec 015 FR18: whether a library loaded now can bind `name`: the dynamic linker's definition
/// (`dlsym(RTLD_DEFAULT)`), whatever [`lookup_symbol`] answers from the functions slean-ir
/// compiled and registered in this process, which are in no symbol table a library sees.
pub fn bindable(name: &str) -> bool {
    !dynamic_symbol(name).is_null()
}

/// Opens the shared library `path` globally (`RTLD_NOW | RTLD_GLOBAL`), noted among the objects
/// whose functions may implement declarations ([`lookup_native`]).
fn open_global(path: &Path) -> Result<*mut c_void, String> {
    let c = CString::new(path.to_string_lossy().as_bytes()).map_err(|e| e.to_string())?;
    let h = dl_open(&c, RTLD_NOW | RTLD_GLOBAL)
        .map_err(|e| format!("cannot load {}: {e}", path.display()))?;
    allow_native_object(path);
    note_initializers_changed();
    Ok(h)
}

/// The objects besides the executable whose functions may implement declarations by name
/// ([`lookup_native`]), by canonical path: the libraries slean-ir opened (sealed ahead-of-time
/// libraries and shims, the toolchain's runtime library) and those the user named (`--plugin`,
/// `--load-dynlib`, `Lean.loadDynlib`).
fn native_objects() -> &'static slean_base::sync::RwLock<crate::code::FxSet<PathBuf>> {
    static S: slean_base::sync::OnceLock<slean_base::sync::RwLock<crate::code::FxSet<PathBuf>>> =
        slean_base::sync::OnceLock::new();
    S.get_or_init(Default::default)
}

/// Notes the shared library `path` (one the user named, about to be loaded) among the objects
/// whose functions may implement declarations.
pub fn allow_native_object(path: &Path) {
    let p = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    native_objects().write().unwrap().insert(p);
}

/// spec 015 FR4, spec 044 OQ1: takes the loaded ahead-of-time library `path` out of the objects
/// whose functions implement declarations, for good: an import found one of its modules changed
/// since it was built (rebuilt while the process ran), so no later lookup ([`lookup_native`])
/// returns its code, which may call the module's old version. Returns whether it was among them.
/// The code stays mapped: what found it before keeps it (an older environment's compiled code,
/// for whose imports it is current), and so do the values its initializers set
/// ([`retired_variable`]).
pub fn retire_native_object(path: &Path) -> bool {
    let p = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    native_objects().write().unwrap().remove(&p)
}

/// The ahead-of-time library `addr` is in, when it was retired ([`retire_native_object`]).
fn in_retired_library(addr: usize) -> bool {
    let file = || {
        mapped_file(addr, false).or_else(|| {
            let (file, _) = object_of(addr as *const c_void)?;
            Some(std::fs::canonicalize(&file).unwrap_or(file))
        })
    };
    in_aot_library(addr) && file().is_some_and(|f| !native_objects().read().unwrap().contains(&f))
}

/// spec 015 FR72: the variable `name` of a retired library ([`retire_native_object`]) whose
/// module's initializer (`init`: `initialize_…`, or one of its phases') ran before, null when there
/// is none. A module's `[init]` declarations run once in a process, whatever version of the module
/// it imports later (Lean's `interpretedModInits`): their values stay where they were set.
pub fn retired_variable(name: &str, init: &str) -> *mut c_void {
    let ran = |phase: &&str| {
        let p = lookup_symbol(&format!("{phase}{init}")) as usize;
        p != 0 && INITIALIZERS_RUN.lock().unwrap().contains(&p)
    };
    let p = lookup_symbol(name);
    if p.is_null() || !in_retired_library(p as usize) || !["", "runtime_", "meta_"].iter().any(ran)
    {
        return std::ptr::null_mut();
    }
    p
}

/// The module initializers of ahead-of-time libraries that ran in this process, by address.
static INITIALIZERS_RUN: slean_base::sync::Mutex<std::collections::BTreeSet<usize>> =
    slean_base::sync::Mutex::new(std::collections::BTreeSet::new());

/// Whether the module initializer at `p` is this process's to run; else its module counts as
/// having no native one, and its `[init]` declarations are interpreted.
///
/// spec 015 FR72, spec 044 OQ1: in a process running sessions, a package module's initializer in an
/// ahead-of-time library would set its `[init]` values and its initialized flag in the library's
/// variables, for every session: each runs the module's `[init]` declarations itself, which keeps
/// each session's values, calling the library's code for them. A retired library's initializers
/// are an older version's, but those that ran before it was retired: their modules are
/// initialized (running one again does nothing).
pub fn runs_initializer(p: usize) -> bool {
    !in_aot_library(p)
        || session_hooks().is_none()
            && (INITIALIZERS_RUN.lock().unwrap().contains(&p) || !in_retired_library(p))
}

/// Notes that the module initializer at `p` ran ([`runs_initializer`]).
pub fn note_initializer_run(p: usize) {
    if in_aot_library(p) {
        INITIALIZERS_RUN.lock().unwrap().insert(p);
    }
}

/// The file (canonical path) of the object holding `addr`, from `/proc/self/maps` (`None`
/// without it: macOS, Windows).
pub fn object_file_of(addr: usize) -> Option<PathBuf> {
    mapped_file(addr, false)
}

/// The math functions of the C library that Lean's own `@[extern]` declarations name (`Float` and
/// `Float32`: `Init/Data/Float.lean`, `Init/Data/Float32.lean`): functions of floating-point
/// values only, which may implement a declaration wherever they are defined.
pub const LIBM_NATIVES: &[&str] = &[
    "acos", "acosf", "acosh", "acoshf", "asin", "asinf", "asinh", "asinhf", "atan", "atan2",
    "atan2f", "atanf", "atanh", "atanhf", "cbrt", "cbrtf", "ceil", "ceilf", "cos", "cosf", "cosh",
    "coshf", "exp", "exp2", "exp2f", "expf", "fabs", "fabsf", "floor", "floorf", "fma", "fmaf",
    "log", "log10", "log10f", "log2", "log2f", "logf", "pow", "powf", "round", "roundf", "sin",
    "sinf", "sinh", "sinhf", "sqrt", "sqrtf", "tan", "tanf", "tanh", "tanhf",
];

/// spec 015 FR34: whether no object [`lookup_native`] accepts can define `name`, known without
/// the dynamic linker: slean's own object is the executable and its GNU hash table
/// (`lean_obj::dynsym`) lacks `name`, no other object may implement declarations (none opened or
/// named), and `name` is neither registered nor one of [`LIBM_NATIVES`] (nor asked about by the
/// probe log, which names the object of a refused definition). A `dlsym` miss scans every loaded
/// object and formats an error message, about 2,100 instructions: a no-image `import Lean` missed
/// 3,800 constants' symbols so. Without slean-ir-capi's lookup (registered with the C entry
/// points, [`set_own_symbols_lack`]), always false.
fn surely_not_native(name: &str) -> bool {
    let own_lacks = || OWN_SYMBOLS_LACK.get().is_some_and(|lacks| lacks(name));
    surely_not_native_given(name, own_lacks)
}

/// Whether the executable's own symbol table surely lacks a symbol: slean-ir-capi's, over
/// lean-obj's `dynsym` (spec 004 FR36: slean-ir does not depend on lean-obj or the Lean crate).
static OWN_SYMBOLS_LACK: slean_base::sync::OnceLock<fn(&str) -> bool> =
    slean_base::sync::OnceLock::new();

/// Registers [`OWN_SYMBOLS_LACK`] (slean-ir-capi's `install`).
pub fn set_own_symbols_lack(lacks: fn(&str) -> bool) {
    let _ = OWN_SYMBOLS_LACK.set(lacks);
}

/// spec 015 FR65: whether a native object's own symbol table ([`native_objects`], by its file)
/// surely lacks a symbol: slean-ir-capi's, over lean-obj's `dynsym` (spec 004 FR36).
static NATIVE_SYMBOLS_LACK: slean_base::sync::OnceLock<fn(&Path, &str) -> bool> =
    slean_base::sync::OnceLock::new();

/// Registers [`NATIVE_SYMBOLS_LACK`] (slean-ir-capi's `install`).
pub fn set_native_symbols_lack(lacks: fn(&Path, &str) -> bool) {
    let _ = NATIVE_SYMBOLS_LACK.set(lacks);
}

/// spec 015 FR65: whether every native object surely lacks `name` (none opened, or each one's
/// table says so): a lookup with ahead-of-time libraries loaded asked the dynamic linker for every
/// declaration they do not define, each miss building its error message (6,121 misses importing
/// `Mathlib.Data.Set.Basic`).
fn natives_lack(name: &str) -> bool {
    let objects = native_objects().read().unwrap();
    objects.is_empty()
        || NATIVE_SYMBOLS_LACK
            .get()
            .is_some_and(|lacks| objects.iter().all(|o| lacks(o, name)))
}

/// [`surely_not_native`], given whether the executable's symbol table surely lacks `name`.
fn surely_not_native_given(name: &str, own_lacks: impl FnOnce() -> bool) -> bool {
    static OWN_IS_EXE: slean_base::sync::OnceLock<bool> = slean_base::sync::OnceLock::new();
    *OWN_IS_EXE.get_or_init(|| in_executable(lookup_symbol as *const () as usize))
        && !LIBM_NATIVES.contains(&name)
        && !crate::probe::enabled()
        && !registered_symbols().read().unwrap().contains_key(name)
        && own_lacks()
        && natives_lack(name)
}

/// spec 015 FR74: the address of `name` as the native implementation of a function of Lean's own
/// library: slean's own definition (or the math library's), else null. A user's library may define
/// the symbol too (a function `@[export l_Std_Http_Status_reasonPhrase___boxed]`); stock Lean never
/// calls that one, its own library, which has them all, coming first.
pub fn lookup_library(name: &str) -> *mut c_void {
    let p = lookup_native(name);
    let base = |p: *const c_void| object_of(p).map(|(_, base)| base);
    if p.is_null()
        || LIBM_NATIVES.contains(&name)
        || in_executable(p as usize)
        || base(p) == base(lookup_symbol as *const c_void)
    {
        return p;
    }
    std::ptr::null_mut()
}

/// spec 003 FR14 (gap 6): the address of `name` as the native implementation of a declaration
/// (an `@[extern]` C function, an `@[export]` name, a compiled declaration's symbol), all names
/// that files on disk (`.ir`, `.olean`) choose. Null unless it is defined by slean's own
/// executable, by a library slean-ir opened or the user named ([`allow_native_object`]), by
/// slean-ir at run time, or is one of [`LIBM_NATIVES`]: never another function of the C library or
/// the system's other libraries (`system`, `execve`, `memcpy`, `dlsym`, ...), which IR from a
/// file must not reach. A refusal is noted in the probe log (`native-refused`).
pub fn lookup_native(name: &str) -> *mut c_void {
    if surely_not_native(name) {
        return std::ptr::null_mut();
    }
    let p = lookup_symbol(name);
    if p.is_null()
        || LIBM_NATIVES.contains(&name)
        || registered_symbols().read().unwrap().contains_key(name)
        || in_executable(p as usize)
    {
        return p;
    }
    // The object that defines it: from `/proc/self/maps` (the kernel's canonical paths), else
    // (no `/proc`: macOS) from `dladdr`, which scans the object's whole symbol table.
    let file = match mapped_file(p as usize, false) {
        Some(file) => file,
        None => {
            static EXE: slean_base::sync::OnceLock<usize> = slean_base::sync::OnceLock::new();
            let exe =
                *EXE.get_or_init(|| object_of(lookup_symbol as *const c_void).map_or(0, |o| o.1));
            let Some((file, base)) = object_of(p) else {
                return std::ptr::null_mut();
            };
            if base == exe {
                return p;
            }
            std::fs::canonicalize(&file).unwrap_or(file)
        }
    };
    // The object holding slean's own code is as trusted as the executable: under a thin launcher
    // (`bin/lean` a small program over `lib/lean/libleanshared.so`, slean's shared library), the
    // declarations' compiled code is that library's, not the executable's.
    static OWN: slean_base::sync::OnceLock<Option<PathBuf>> = slean_base::sync::OnceLock::new();
    if OWN
        .get_or_init(|| mapped_file(lookup_symbol as *const () as usize, false))
        .as_ref()
        == Some(&file)
    {
        return p;
    }
    if native_objects().read().unwrap().contains(&file) {
        return p;
    }
    // The mappings read before may be stale: a file mapped then unmapped since (an `.olean` or `.ir`
    // file read to compile a shim) leaves its addresses to a library loaded later. Read them again
    // before refusing.
    if let Some(fresh) = mapped_file(p as usize, true)
        && fresh != file
        && native_objects().read().unwrap().contains(&fresh)
    {
        return p;
    }
    if crate::probe::enabled() {
        crate::probe::line(&format!("native-refused\t{name}\t{}", file.display()));
    }
    std::ptr::null_mut()
}

/// The names stock Lean's `lean` and its libraries define, one to a line and sorted, without its compiled
/// library's (`l_…`, `initialize_…`): written by `cargo xtask stock-names`. Every process has them, `leanc`
/// and `lake` too: which symbol a function has in object code depends on them ([`crate::jit`]'s `c_name`).
fn stock_names() -> &'static [&'static str] {
    static NAMES: slean_base::sync::OnceLock<Vec<&'static str>> = slean_base::sync::OnceLock::new();
    NAMES.get_or_init(|| {
        let names = include_str!("../data/stock_names.txt").lines();
        names.filter(|n| !n.starts_with('#')).collect()
    })
}

/// Whether stock Lean's process has a definition of `name`, one slean's own program has. `l_…` is a
/// function of Lean's library, whose names slean's are (`xtask abi-verify`) but for `l_Slean…`
/// and `l_slean_…`, its own;
/// `initialize_…` the initializer of one of its modules.
pub fn stock_defines(name: &str) -> bool {
    if let Some(n) = name.strip_prefix("l_") {
        return !n.starts_with("Slean") && !n.starts_with("slean_");
    }
    let phase = ["runtime_", "meta_"]
        .iter()
        .find_map(|p| name.strip_prefix(p));
    if let Some(m) = phase.unwrap_or(name).strip_prefix("initialize_") {
        // (`Lean_Meta` is in the package `Lean`; `Lean__Meta` is one component, `Lean_Meta`)
        return ["Init", "Std", "Lean", "Lake"].iter().any(|root| {
            m.strip_prefix(root)
                .is_some_and(|m| m.is_empty() || m.starts_with('_') && !m.starts_with("__"))
        });
    }
    stock_names().binary_search(&name).is_ok()
}

/// Whether `p` is in slean's own program: `lean`, or `libleanshared`, which a user's program that evaluates
/// Lean code links (the executable is the user's there, and what it defines counts).
fn is_own(p: *const c_void) -> bool {
    let here = lookup_symbol as *const () as *const c_void;
    let base = |p: *const c_void| object_of(p).map(|(_, base)| base);
    match in_executable(here as usize) {
        true => in_executable(p as usize),
        false => base(p).is_some_and(|b| base(here) == Some(b)),
    }
}

/// `p`, found under `name`, unless it is slean's own and stock Lean has nothing of that name.
fn unless_only_sleans(name: &str, p: *mut c_void) -> *mut c_void {
    let registered = || registered_symbols().read().unwrap().contains_key(name);
    if p.is_null() || stock_defines(name) || registered() || !is_own(p) {
        return p;
    }
    if crate::probe::enabled() {
        crate::probe::line(&format!("native-refused\t{name}\tslean's own"));
    }
    std::ptr::null_mut()
}

/// spec 003 FR25: the address of `name` as the native code of a declaration by a symbol of its own: its
/// `@[export]` name, its mangled one, its boxed version's. Anyone can choose that name, so a definition in
/// slean's own program counts only where stock Lean's process has one of that name: slean defines
/// `lean_nat_lxor`, which is an inline function of `lean.h` in stock Lean. For an extern's boxed wrapper;
/// any other declaration of the user's is its own module's ([`Object`]). A C function an `@[extern]` names
/// is [`lookup_native`]'s: stock Lean's C compiler finds the inline ones too.
pub fn lookup_declared(name: &str) -> *mut c_void {
    unless_only_sleans(name, lookup_native(name))
}

/// Where the object that has the address `p` is loaded, 0 for the running executable; `None` for one of
/// no object.
fn base_of(p: *const c_void) -> Option<usize> {
    match in_executable(p as usize) {
        true => Some(0),
        false => object_of(p).map(|(_, base)| base),
    }
}

/// spec 003 FR25: an object of this process with the native code of some modules: its program, or a library
/// slean-ir opened or the user named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Object {
    /// The library's handle, 0 for the program.
    handle: usize,
    base: usize,
}

impl Object {
    /// The objects that define `init`, the initializer of a module. The first is the one whose initializer
    /// this process runs ([`lookup_initializer`]).
    pub fn with(init: &str) -> Vec<Object> {
        if surely_not_native(init) {
            return Vec::new();
        }
        let first = lookup_initializer(init);
        let here = (!first.is_null()).then(|| base_of(first)).flatten();
        let mut objects = Vec::new();
        if let Some(base) = here
            && (base == 0 || is_own(first))
        {
            objects.push(Object { handle: 0, base });
        }
        let files: Vec<PathBuf> = native_objects().read().unwrap().iter().cloned().collect();
        for file in files {
            let lacks = NATIVE_SYMBOLS_LACK.get();
            if !lacks.is_some_and(|lacks| lacks(&file, init)) {
                objects.extend(Object::library(&file, init));
            }
        }
        if let Some(i) = objects.iter().position(|o| Some(o.base) == here) {
            objects.swap(0, i);
        }
        // (an ahead-of-time library is slean's own work, a later version's before an older one's)
        if in_aot_library(first as usize) {
            objects.truncate(1);
        }
        objects
    }

    /// The loaded library `file`, when it defines `init` itself.
    fn library(file: &Path, init: &str) -> Option<Object> {
        let c = CString::new(file.to_string_lossy().as_bytes()).ok()?;
        // (the handle stays open: a loaded library stays loaded)
        let handle = dl_open(&c, RTLD_NOW | RTLD_NOLOAD).ok()? as usize;
        let init = CString::new(init).ok()?;
        // SAFETY: dlsym with a handle dlopen returned (never closed) and a valid C string.
        let p = unsafe { dlsym(handle as *mut c_void, init.as_ptr()) };
        // (the lookup goes on in the libraries that this one needs)
        let (its, base) = object_of(p)?;
        let its = std::fs::canonicalize(&its).unwrap_or(its);
        (its == file).then_some(Object { handle, base })
    }

    /// What the object defines itself under `name`: null when it defines none, whatever the other objects
    /// of the process have.
    pub fn symbol(self, name: &str) -> *mut c_void {
        let p = match (self.handle, CString::new(name)) {
            (0, _) => lookup_symbol(name),
            // SAFETY: dlsym with a handle dlopen returned (never closed) and a valid C string.
            (handle, Ok(c)) => unsafe { dlsym(handle as *mut c_void, c.as_ptr()) },
            _ => std::ptr::null_mut(),
        };
        match !p.is_null() && base_of(p) == Some(self.base) {
            true => p,
            false => std::ptr::null_mut(),
        }
    }

    /// Whether this process runs the initializer `init` of this object, and not one that another has.
    pub fn runs(self, init: &str) -> bool {
        let p = lookup_initializer(init);
        !p.is_null() && base_of(p) == Some(self.base)
    }

    /// Whether it is this process's program, not a library.
    pub fn is_program(self) -> bool {
        self.handle == 0
    }
}

/// spec 003 FR25: the initializer `name` of a module, by the same rule: the module `cadical` has the name
/// of CaDiCaL's initializer.
pub fn lookup_initializer(name: &str) -> *mut c_void {
    unless_only_sleans(name, lookup_symbol(name))
}

/// The process's file mappings as `/proc/self/maps` last gave them ([`mapped_file`]).
static MAPPINGS: slean_base::sync::RwLock<Vec<(usize, usize, PathBuf)>> =
    slean_base::sync::RwLock::new(Vec::new());

/// The file mapped at `addr` (its zero-initialized data included), from `/proc/self/maps`, read
/// again when `addr` is in no mapping read before (a library loaded since); `None` without
/// `/proc`, or for an address of no file (the heap, compiled code), whose path is empty.
fn mapped_file(addr: usize, fresh: bool) -> Option<PathBuf> {
    let find = |maps: &[(usize, usize, PathBuf)]| {
        let i = maps.partition_point(|m| m.1 <= addr);
        maps.get(i).filter(|m| m.0 <= addr).map(|m| m.2.clone())
    };
    if !fresh && let Some(f) = find(&MAPPINGS.read().unwrap()) {
        return (!f.as_os_str().is_empty()).then_some(f);
    }
    let text = std::fs::read_to_string("/proc/self/maps").ok()?;
    let mut maps = MAPPINGS.write().unwrap();
    *maps = file_mappings(&text);
    find(&maps).filter(|f| !f.as_os_str().is_empty())
}

/// The mappings of `maps` (`/proc/self/maps`' text) by address, with their files' paths (empty
/// for an anonymous mapping, but one that starts where a file's ends: its `.bss`, given that
/// file). A file replaced since it was mapped is named with ` (deleted)`, dropped here.
fn file_mappings(maps: &str) -> Vec<(usize, usize, PathBuf)> {
    let mut out: Vec<(usize, usize, PathBuf)> = Vec::new();
    for line in maps.lines() {
        // `start-end perms offset dev inode` then the path, which may hold spaces.
        let mut rest = line;
        let mut fields = Vec::with_capacity(5);
        for _ in 0..5 {
            rest = rest.trim_start();
            let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
            fields.push(&rest[..end]);
            rest = &rest[end..];
        }
        let path = rest.trim().trim_end_matches(" (deleted)");
        let Some((start, end)) = fields[0].split_once('-').and_then(|(s, e)| {
            Some((
                usize::from_str_radix(s, 16).ok()?,
                usize::from_str_radix(e, 16).ok()?,
            ))
        }) else {
            continue;
        };
        let path = if path.is_empty()
            && let Some(last) = out.last()
            && last.1 == start
            && !last.2.as_os_str().is_empty()
        {
            last.2.clone()
        } else if path.starts_with('/') {
            PathBuf::from(path)
        } else {
            // anonymous, or a kernel name (`[heap]`, `[stack]`, `[vdso]`)
            PathBuf::new()
        };
        out.push((start, end, path));
    }
    out.sort_by_key(|m| m.0);
    out
}

/// Whether `addr` is in the running executable's own segments (its file's, and the
/// zero-initialized data that follows them), computed once: from its ELF program headers on
/// Linux ([`auxv_executable_ranges`]), its Mach-O load commands on macOS. A fast test before
/// `dladdr`, which scans the executable's whole symbol table (hundreds of thousands of exported
/// symbols in slean's binary: 6% of `core/interpreter`'s cycles when every native lookup asked
/// it). Where neither applies, always false, and `dladdr` decides.
pub(crate) fn in_executable(addr: usize) -> bool {
    static RANGES: slean_base::sync::OnceLock<Vec<(usize, usize)>> =
        slean_base::sync::OnceLock::new();
    RANGES
        .get_or_init(|| {
            auxv_executable_ranges()
                .or_else(pe_executable_ranges)
                .unwrap_or_else(mach_o_executable_ranges)
        })
        .iter()
        .any(|&(start, end)| start <= addr && addr < end)
}

/// On Windows: the running executable's loaded PE image range via `GetModuleHandleW(NULL)` +
/// `GetModuleInformation` (spec 035 FR11).
fn pe_executable_ranges() -> Option<Vec<(usize, usize)>> {
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::GetModuleHandleW;
        use windows_sys::Win32::System::ProcessStatus::{GetModuleInformation, MODULEINFO};
        use windows_sys::Win32::System::Threading::GetCurrentProcess;
        // SAFETY: queries the main executable's own base address and image size.
        unsafe {
            let hmod = GetModuleHandleW(std::ptr::null());
            if hmod.is_null() {
                return None;
            }
            let mut info: MODULEINFO = std::mem::zeroed();
            if GetModuleInformation(
                GetCurrentProcess(),
                hmod,
                &mut info,
                std::mem::size_of::<MODULEINFO>() as u32,
            ) == 0
                || info.SizeOfImage == 0
            {
                return None;
            }
            let start = info.lpBaseOfDll as usize;
            return Some(vec![(start, start + info.SizeOfImage as usize)]);
        }
    }
    #[allow(unreachable_code)]
    None
}

/// Without `/proc` (macOS): the executable's segments from its Mach-O load commands (read through
/// a cache: only the header's pages), slid to where its `__TEXT` landed (`dladdr` once, on a
/// function of slean-ir's own); `__PAGEZERO`, which maps nothing, left out. Empty elsewhere, or
/// when the file cannot be read, and `dladdr` decides.
fn mach_o_executable_ranges() -> Vec<(usize, usize)> {
    #[cfg(target_vendor = "apple")]
    {
        use object::read::{Object, ObjectSegment};
        let Some((_, base)) = object_of(lookup_symbol as *const c_void) else {
            return Vec::new();
        };
        let Some(file) = std::env::current_exe()
            .ok()
            .and_then(|p| std::fs::File::open(p).ok())
        else {
            return Vec::new();
        };
        let cache = object::read::ReadCache::new(file);
        let Ok(exe) = object::File::parse(&cache) else {
            return Vec::new();
        };
        let segments: Vec<_> = exe
            .segments()
            .filter(|s| s.size() > 0 && s.name().ok().flatten() != Some("__PAGEZERO"))
            .collect();
        let Some(text) = segments
            .iter()
            .find(|s| s.file_range().0 == 0 && s.file_range().1 > 0)
        else {
            return Vec::new();
        };
        let slide = base.wrapping_sub(text.address() as usize);
        return segments
            .iter()
            .map(|s| {
                let start = (s.address() as usize).wrapping_add(slide);
                (start, start + s.size() as usize)
            })
            .collect();
    }
    #[allow(unreachable_code)]
    Vec::new()
}

/// The executable's loaded segments on Linux: its program headers, read from the file, slid by
/// where the dynamic loader put them (`AT_PHDR` in `/proc/self/auxv`). Not `/proc/self/maps`,
/// which holds a line per mapped file: 55k lines (~10 ms to read) once `import Mathlib` mapped its
/// `.olean` files. `None` without `/proc` or for a file that is not a 64-bit little-endian ELF.
fn auxv_executable_ranges() -> Option<Vec<(usize, usize)>> {
    use std::io::{Read, Seek, SeekFrom};
    let auxv = std::fs::read("/proc/self/auxv").ok()?;
    // (type, value) pairs of words, ending with AT_NULL; AT_PHDR = 3
    let phdr = auxv
        .chunks_exact(16)
        .map(|kv| {
            (
                u64::from_le_bytes(kv[..8].try_into().unwrap()),
                u64::from_le_bytes(kv[8..].try_into().unwrap()),
            )
        })
        .take_while(|&(k, _)| k != 0)
        .find(|&(k, _)| k == 3)?
        .1 as usize;
    let mut f = std::fs::File::open("/proc/self/exe").ok()?;
    let mut header = [0u8; 64];
    f.read_exact(&mut header).ok()?;
    let phoff = u64::from_le_bytes(header[0x20..0x28].try_into().unwrap());
    let size = u16::from_le_bytes(header[0x36..0x38].try_into().unwrap()) as usize
        * u16::from_le_bytes(header[0x38..0x3a].try_into().unwrap()) as usize;
    let mut phdrs = vec![0u8; size];
    f.seek(SeekFrom::Start(phoff)).ok()?;
    f.read_exact(&mut phdrs).ok()?;
    elf_load_ranges(phdr, &header, &phdrs)
}

/// The `PT_LOAD` segments' address ranges (`p_vaddr` to `p_vaddr + p_memsz`, so the
/// zero-initialized data included) of the ELF file whose 64-byte `header` and program headers
/// `phdrs` were read from it, once loaded with its program headers at address `phdr`: slid by
/// `phdr` less `PT_PHDR`'s `p_vaddr` (or, without one, less the address of the file's
/// `e_phoff`).
fn elf_load_ranges(phdr: usize, header: &[u8], phdrs: &[u8]) -> Option<Vec<(usize, usize)>> {
    if header.len() < 64 || &header[..4] != b"\x7fELF" || header[4] != 2 || header[5] != 1 {
        return None;
    }
    let u32_at = |b: &[u8], o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap());
    let u64_at = |b: &[u8], o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) as usize;
    let entsize = u16::from_le_bytes(header[0x36..0x38].try_into().unwrap()) as usize;
    if entsize < 56 {
        return None;
    }
    let phoff = u64_at(header, 0x20);
    // (type, offset, vaddr, memsz) of each program header
    let segments: Vec<(u32, usize, usize, usize)> = phdrs
        .chunks_exact(entsize)
        .map(|p| (u32_at(p, 0), u64_at(p, 8), u64_at(p, 16), u64_at(p, 40)))
        .collect();
    let phdr_vaddr = segments
        .iter()
        .find(|s| s.0 == 6)
        .map(|s| s.2)
        .or_else(|| {
            // the PT_LOAD segment holding the program headers
            segments
                .iter()
                .find(|s| s.0 == 1 && s.1 <= phoff && phoff < s.1 + s.3)
                .map(|s| s.2 + (phoff - s.1))
        })?;
    let base = phdr.wrapping_sub(phdr_vaddr);
    Some(
        segments
            .iter()
            .filter(|s| s.0 == 1 && s.3 > 0)
            .map(|s| (base.wrapping_add(s.2), base.wrapping_add(s.2 + s.3)))
            .collect(),
    )
}

/// `dlopen(name, flags)`: the handle, or `dlerror`'s message (on Windows, `GetModuleHandleW` for
/// `RTLD_NOLOAD` or `LoadLibraryW` otherwise).
fn dl_open(name: &std::ffi::CStr, flags: c_int) -> Result<*mut c_void, String> {
    #[cfg(unix)]
    {
        // SAFETY: dlopen with a valid C string; dlerror returns a C string, or null when nothing
        // failed (a `RTLD_NOLOAD` miss sets no error).
        let (h, err) = unsafe {
            let h = dlopen(name.as_ptr(), flags);
            let err = h.is_null().then(|| {
                let e = dlerror();
                if e.is_null() {
                    "not loaded".to_string()
                } else {
                    std::ffi::CStr::from_ptr(e).to_string_lossy().into_owned()
                }
            });
            (h, err)
        };
        match err {
            Some(e) => Err(e),
            None => Ok(h),
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Foundation::GetLastError;
        use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleW, LoadLibraryW};
        let s = name.to_string_lossy();
        let wide: Vec<u16> = std::ffi::OsStr::new(s.as_ref())
            .encode_wide()
            .chain(std::iter::once(0))
            .collect();
        // SAFETY: `wide` is a NUL-terminated UTF-16 module path/name.
        let h = unsafe {
            if flags & RTLD_NOLOAD != 0 {
                GetModuleHandleW(wide.as_ptr())
            } else {
                LoadLibraryW(wide.as_ptr())
            }
        };
        if h.is_null() {
            // SAFETY: reads thread-local Win32 error code.
            let code = unsafe { GetLastError() };
            Err(format!("Win32 error {code}"))
        } else {
            Ok(h)
        }
    }
}

/// The handles of the libraries [`load_library`] loaded, in load order.
fn loaded_libraries() -> &'static slean_base::sync::RwLock<Vec<usize>> {
    static L: slean_base::sync::RwLock<Vec<usize>> = slean_base::sync::RwLock::new(Vec::new());
    &L
}

/// spec 015 FR13: the symbol `name` from the libraries [`load_library`] loaded, the first loaded
/// first (an overlay, then its base: each handle's lookup covers its dependencies), else from the
/// whole process: the binding the dynamic loader would give a symbol only those libraries
/// define, without searching the executable's table first.
pub fn lookup_loaded_symbol(name: &std::ffi::CStr) -> *mut c_void {
    let libs = loaded_libraries().read().unwrap_or_else(|e| e.into_inner());
    // SAFETY: dlsym with handles dlopen returned (never closed) and a valid C string.
    unsafe {
        for &h in libs.iter() {
            let p = dlsym(h as *mut c_void, name.as_ptr());
            if !p.is_null() {
                return p;
            }
        }
        dlsym(RTLD_DEFAULT, name.as_ptr())
    }
}

/// Set in the environment of the `lean --print-prefix` that [`toolchain_dir`] runs: that process
/// does not run one in turn.
const PRINT_PREFIX_PROBE: &str = "SLEAN_INTERNAL_PRINT_PREFIX_PROBE";

/// The directory of the reference Lean toolchain: `$LEAN_SYSROOT`, else the toolchain this
/// executable is in ([`toolchain_of_exe`]), else `lean --print-prefix`. That last one is never run
/// from a process it started ([`PRINT_PREFIX_PROBE`]): slean's initializers can need the
/// toolchain (an `init!` constant computed from IR, spec 002 FR5), and when the `lean` on `PATH`
/// is this binary, or elan's proxy for it, each `lean --print-prefix` started another one while
/// initializing, without end (a release's `lean --version` started 13,900 processes).
pub fn toolchain_dir() -> Result<PathBuf, String> {
    toolchain_dir_from(
        std::env::var_os("LEAN_SYSROOT"),
        std::env::current_exe().ok(),
        std::env::var_os(PRINT_PREFIX_PROBE).is_some(),
    )
}

/// [`toolchain_dir`] without its last resort: `$LEAN_SYSROOT`, else the toolchain this executable
/// is in; `None` where only `lean --print-prefix` could tell.
pub fn toolchain_dir_known() -> Option<PathBuf> {
    toolchain_dir_from(
        std::env::var_os("LEAN_SYSROOT"),
        std::env::current_exe().ok(),
        true,
    )
    .ok()
}

/// [`toolchain_dir`] given `$LEAN_SYSROOT`, the executable's path and whether this process is a
/// `lean --print-prefix` that [`toolchain_dir`] started.
fn toolchain_dir_from(
    sysroot: Option<std::ffi::OsString>,
    exe: Option<PathBuf>,
    in_probe: bool,
) -> Result<PathBuf, String> {
    if let Some(p) = sysroot {
        return Ok(PathBuf::from(p));
    }
    if let Some(p) = exe.as_deref().and_then(toolchain_of_exe) {
        return Ok(p);
    }
    if in_probe {
        return Err(
            "Lean toolchain not found: set LEAN_SYSROOT (a `lean --print-prefix` does not run another)"
                .to_string(),
        );
    }
    let out = std::process::Command::new("lean")
        .arg("--print-prefix")
        .env(PRINT_PREFIX_PROBE, "1")
        .output()
        .map_err(|e| {
            format!("Lean toolchain not found: set LEAN_SYSROOT or put `lean` on PATH ({e})")
        })?;
    if !out.status.success() {
        return Err("`lean --print-prefix` failed".to_string());
    }
    Ok(PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

/// The toolchain an executable at `exe` belongs to: `<prefix>` of `<prefix>/bin/<exe>` when
/// `<prefix>/lib/lean` is a directory (Lean's own `--print-prefix` is the executable's directory's
/// parent).
pub fn toolchain_of_exe(exe: &Path) -> Option<PathBuf> {
    let prefix = exe.parent()?.parent()?;
    prefix
        .join("lib")
        .join("lean")
        .is_dir()
        .then(|| prefix.to_path_buf())
}

/// Loads the Lean runtime (and all of Lean's compiled code) from `libleanshared` of the toolchain
/// in `dir`, globally, so that native symbols can be found with [`lookup_symbol`]. Idempotent.
pub fn load_toolchain(dir: &Path) -> Result<(), String> {
    if FNS.get().is_some() {
        return Ok(());
    }
    // `libleanshared.so`, `.dylib` on macOS.
    let lib = dir
        .join("lib")
        .join("lean")
        .join(format!("libleanshared{}", std::env::consts::DLL_SUFFIX));
    open_global(&lib)?;
    load_process()
}

/// spec 035 FR10: whether `path` is slean's own shared library (it exports the multi-call binary's
/// entry point, `slean_lib_main`): the toolchain's `libleanshared.so` under any of its names, which
/// a slean process never loads (it would bring a second runtime). Read once per file.
pub fn is_slean_library(path: &Path) -> bool {
    use object::read::{Object, ObjectSymbol};
    static SEEN: slean_base::sync::Mutex<Vec<(PathBuf, bool)>> =
        slean_base::sync::Mutex::new(Vec::new());
    let Ok(real) = std::fs::canonicalize(path) else {
        return false;
    };
    if let Some(&(_, own)) = SEEN.lock().unwrap().iter().find(|(p, _)| *p == real) {
        return own;
    }
    let own = std::fs::File::open(&real).is_ok_and(|file| {
        let cache = object::read::ReadCache::new(file);
        object::File::parse(&cache).is_ok_and(|f| {
            // A Mach-O library's exports are in its symbol table, named with a leading underscore;
            // a PE DLL's exports are in its export table (`f.exports()`).
            if f.format() == object::BinaryFormat::MachO {
                f.symbols()
                    .any(|s| s.is_definition() && s.name().is_ok_and(|n| n == "_slean_lib_main"))
            } else if f.format() == object::BinaryFormat::Pe {
                f.exports().is_ok_and(|mut ex| {
                    ex.any(|e| {
                        e.is_ok_and(|e| {
                            matches!(e.name(), object::NameOrOrdinal::Name(b"slean_lib_main"))
                        })
                    })
                })
            } else {
                f.dynamic_symbols()
                    .any(|s| s.is_definition() && s.name().is_ok_and(|n| n == "slean_lib_main"))
            }
        })
    });
    SEEN.lock().unwrap().push((real, own));
    own
}

/// Loads the shared library `path` globally (`RTLD_NOW | RTLD_GLOBAL`, as Lean's
/// `loadDynlib`), so that [`lookup_symbol`] finds its symbols.
pub fn load_library(path: &Path) -> Result<(), String> {
    let h = open_global(path)?;
    loaded_libraries()
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .push(h as usize);
    Ok(())
}

#[cfg(unix)]
#[repr(C)]
struct DlInfo {
    dli_fname: *const std::ffi::c_char,
    dli_fbase: *mut c_void,
    dli_sname: *const std::ffi::c_char,
    dli_saddr: *mut c_void,
}

#[cfg(unix)]
unsafe extern "C" {
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> std::ffi::c_int;
}

/// The object (its file, as the dynamic loader names it, and its load address) that defines the
/// address `addr`.
fn object_of(addr: *const c_void) -> Option<(PathBuf, usize)> {
    #[cfg(unix)]
    {
        let mut info = DlInfo {
            dli_fname: std::ptr::null(),
            dli_fbase: std::ptr::null_mut(),
            dli_sname: std::ptr::null(),
            dli_saddr: std::ptr::null_mut(),
        };
        // SAFETY: dladdr fills `info` for an address of the process; its file name is a C string
        // owned by the dynamic loader, copied here.
        unsafe {
            if dladdr(addr, &mut info) == 0 || info.dli_fname.is_null() {
                return None;
            }
            let file = std::ffi::CStr::from_ptr(info.dli_fname).to_string_lossy();
            Some((PathBuf::from(file.as_ref()), info.dli_fbase as usize))
        }
    }
    #[cfg(windows)]
    {
        use windows_sys::Win32::System::LibraryLoader::{
            GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
            GetModuleFileNameW, GetModuleHandleExW,
        };
        // SAFETY: queries the loaded PE module containing `addr` and copies its UTF-16 path.
        unsafe {
            let mut hmod = std::ptr::null_mut();
            if GetModuleHandleExW(
                GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                    | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                addr as *const u16,
                &mut hmod,
            ) == 0
                || hmod.is_null()
            {
                return None;
            }
            let mut buf = vec![0u16; 1024];
            let n = GetModuleFileNameW(hmod, buf.as_mut_ptr(), buf.len() as u32) as usize;
            if n == 0 || n >= buf.len() {
                return None;
            }
            Some((
                PathBuf::from(String::from_utf16_lossy(&buf[..n])),
                hmod as usize,
            ))
        }
    }
}

/// spec 015 FR75: whether `a` and `b` are addresses in one library: in one file, or in a package's
/// ahead-of-time library and its overlay (spec 015 FR7).
pub fn same_library(a: usize, b: usize) -> bool {
    let library = |addr: usize| {
        let file = object_file_of(addr)?;
        let name = file.file_name()?.to_str()?;
        let suffix = format!(".slean{}", std::env::consts::DLL_SUFFIX);
        match name.strip_suffix(&format!(".overlay{suffix}")) {
            Some(package) => Some(file.with_file_name(format!("{package}{suffix}"))),
            None => Some(file),
        }
    };
    library(a).is_some_and(|l| library(b) == Some(l))
}

/// Whether `addr` is code of an ahead-of-time library slean built (`*.slean.so`, `.slean.dylib` on
/// macOS).
pub fn in_aot_library(addr: usize) -> bool {
    let is_library = |file: &Path| {
        file.as_os_str()
            .as_encoded_bytes()
            .ends_with(format!(".slean{}", std::env::consts::DLL_SUFFIX).as_bytes())
    };
    if in_executable(addr) {
        return false;
    }
    // The process's mappings, searched by address (`dladdr` scans the object's symbols: 14% of a
    // session's work when sessions asked it of every constant they loaded, spec 044 OQ1).
    if let Some(file) = mapped_file(addr, false) {
        return is_library(&file);
    }
    object_of(addr as *const c_void).is_some_and(|(file, _)| is_library(&file))
}

/// Binds the runtime functions from the running process (the runtime is linked in or was loaded
/// globally). Idempotent.
pub fn load_process() -> Result<(), String> {
    if FNS.get().is_some() {
        return Ok(());
    }
    let f = load_fns(&lookup_symbol)?;
    let _ = FNS.set(f);
    Ok(())
}

// --- lean.h static-inline functions ---

#[inline]
pub fn lean_is_scalar(o: Obj) -> bool {
    (o as usize) & 1 == 1
}

#[inline]
pub fn lean_box(n: usize) -> Obj {
    ((n << 1) | 1) as Obj
}

#[inline]
pub fn lean_unbox(o: Obj) -> usize {
    (o as usize) >> 1
}

#[inline]
fn lean_align(v: usize, a: usize) -> usize {
    v.div_ceil(a) * a
}

pub fn lean_io_mk_world() -> Obj {
    lean_box(0)
}

#[cfg(feature = "memcheck")]
unsafe extern "C" {
    fn slean_memcheck_bad(o: Obj, op: *const c_char) -> !;
}

/// `lean_closure_object`.
#[repr(C)]
pub struct lean_closure_object {
    pub m_header: lean_object,
    pub m_fun: *mut c_void,
    pub m_arity: u16,
    pub m_num_fixed: u16,
}

/// Defines lean.h's static-inline functions, ported with their names and semantics (release
/// configuration: mimalloc, 64-bit) over the runtime functions bound above: one audited definition
/// for all of them. Each body is a transliteration of the lean.h function of the same name, and
/// its contract is lean.h's: the caller passes valid objects of the kinds the C signature names
/// (owned or borrowed as there), with indices and offsets inside the object.
macro_rules! lean_h {
    ($(
        $(#[$m:meta])*
        $vis:vis fn $name:ident $(<$($lt:lifetime),*>)? ($($a:ident: $t:ty),* $(,)?) $(-> $r:ty)?
        $body:block
    )*) => {
        $(
            $(#[$m])*
            #[inline]
            #[allow(unused_unsafe)]
            $vis unsafe fn $name $(<$($lt),*>)? ($($a: $t),*) $(-> $r)? {
                // SAFETY: lean.h's function of this name, on arguments meeting its contract (the
                // caller's).
                unsafe { $body }
            }
        )*
    };
}

lean_h! {
    pub fn lean_ptr_tag(o: Obj) -> u8 {
        (*o).m_tag
    }

    pub fn lean_ptr_other(o: Obj) -> u8 {
        (*o).m_other
    }

    pub fn lean_obj_tag(o: Obj) -> usize {
        if lean_is_scalar(o) {
            lean_unbox(o)
        } else {
            lean_ptr_tag(o) as usize
        }
    }

    fn rc_atomic(o: Obj) -> &'static std::sync::atomic::AtomicI32 {
        std::sync::atomic::AtomicI32::from_ptr(&raw mut (*o).m_rc)
    }

    fn get_rc(o: Obj) -> i32 {
        rc_atomic(o).load(std::sync::atomic::Ordering::Relaxed)
    }

    pub fn lean_is_st(o: Obj) -> bool {
        get_rc(o) > 0
    }

    pub fn lean_is_persistent(o: Obj) -> bool {
        get_rc(o) == 0
    }

    /// With `memcheck`, aborts with slean-rt's report if `o` was freed (poisoned: slean-rt's
    /// `memcheck::POISON_RC` and tag 255).
    fn memcheck(o: Obj, op: &std::ffi::CStr) {
        #[cfg(feature = "memcheck")]
        {
            if (*o).m_rc == 0x0DB0_DEAD && (*o).m_tag == 255 && (*o).m_other == 0xDB {
                slean_memcheck_bad(o, op.as_ptr());
            }
        }
        let _ = (o, op);
    }

    pub fn lean_inc_ref_n(o: Obj, n: usize) {
        memcheck(o, c"inc");
        if n > LEAN_RC_INC_MAX {
            lean_inc_ref_huge_n(o, n);
            return;
        }
        let rc = get_rc(o);
        if rc > 0 {
            (*o).m_rc = (rc as u32).wrapping_add(n as u32) as i32;
        } else if (rc as u32) > (LEAN_RC_STICKY as u32) {
            rc_atomic(o).fetch_sub(n as i32, std::sync::atomic::Ordering::Relaxed);
        }
    }

    pub fn lean_inc_ref(o: Obj) {
        lean_inc_ref_n(o, 1)
    }

    pub fn lean_dec_ref(o: Obj) {
        memcheck(o, c"dec");
        let rc = get_rc(o);
        if rc > 1 {
            (*o).m_rc = rc - 1;
        } else if rc != 0 {
            lean_dec_ref_cold(o);
        }
    }

    pub fn lean_inc(o: Obj) {
        if !lean_is_scalar(o) {
            lean_inc_ref(o)
        }
    }

    pub fn lean_inc_n(o: Obj, n: usize) {
        if !lean_is_scalar(o) {
            lean_inc_ref_n(o, n)
        }
    }

    pub fn lean_dec(o: Obj) {
        if !lean_is_scalar(o) {
            lean_dec_ref(o)
        }
    }

    pub fn lean_is_exclusive(o: Obj) -> bool {
        get_rc(o) == 1
    }

    pub fn lean_del_object(o: Obj) {
        if !lean_is_scalar(o) {
            lean_free_object(o)
        }
    }

    pub fn lean_alloc_small_object(sz: usize) -> Obj {
        let sz = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
        if sz <= LEAN_MAX_SMALL_OBJECT_SIZE {
            return lean_alloc_small_object_core(sz as u32);
        }
        lean_inc_heartbeat();
        // `lean_alloc_object` is `mi_malloc` plus `m_cs_sz = 0`; a small object records its size.
        let o = lean_alloc_object(sz);
        (*o).m_cs_sz = sz as u16;
        o
    }

    pub fn lean_alloc_ctor_memory(sz: usize) -> Obj {
        let sz1 = lean_align(sz, LEAN_OBJECT_SIZE_DELTA);
        let r = lean_alloc_small_object(sz);
        if sz1 > sz {
            *((r as *mut u8).add(sz1) as *mut usize).sub(1) = 0;
        }
        r
    }

    fn lean_set_st_header(o: Obj, tag: u8, other: u8) {
        (*o).m_rc = 1;
        (*o).m_tag = tag;
        (*o).m_other = other;
    }

    pub fn lean_alloc_ctor(tag: u32, num_objs: u32, scalar_sz: u32) -> Obj {
        debug_assert!(tag <= LEAN_MAX_CTOR_TAG as u32 && num_objs <= 255 && scalar_sz <= 1023);
        let o = lean_alloc_ctor_memory(8 + 8 * num_objs as usize + scalar_sz as usize);
        lean_set_st_header(o, tag as u8, num_objs as u8);
        o
    }

    pub fn lean_ctor_num_objs(o: Obj) -> usize {
        lean_ptr_other(o) as usize
    }

    pub fn lean_ctor_obj_cptr(o: Obj) -> *mut Obj {
        (o as *mut u8).add(8) as *mut Obj
    }

    pub fn lean_ctor_get(o: Obj, i: usize) -> Obj {
        *lean_ctor_obj_cptr(o).add(i)
    }

    pub fn lean_ctor_set(o: Obj, i: usize, v: Obj) {
        *lean_ctor_obj_cptr(o).add(i) = v
    }

    pub fn lean_ctor_set_tag(o: Obj, tag: u8) {
        (*o).m_tag = tag
    }

    /// `lean_ctor_release`, the field cleared before its value is released (spec 015 FR45).
    pub fn lean_ctor_release(o: Obj, i: usize) {
        let p = lean_ctor_obj_cptr(o).add(i);
        let old = *p;
        *p = lean_box(0);
        lean_dec(old);
    }

    pub fn lean_ctor_get_usize(o: Obj, i: usize) -> usize {
        *(lean_ctor_obj_cptr(o).add(i) as *const usize)
    }

    pub fn lean_ctor_set_usize(o: Obj, i: usize, v: usize) {
        *(lean_ctor_obj_cptr(o).add(i) as *mut usize) = v
    }

    pub fn lean_alloc_closure(fun: *mut c_void, arity: u32, num_fixed: u32) -> Obj {
        debug_assert!(arity > 0 && num_fixed < arity);
        let o = lean_alloc_object(24 + 8 * num_fixed as usize);
        lean_set_st_header(o, LEAN_CLOSURE, 0);
        let c = o as *mut lean_closure_object;
        (*c).m_fun = fun;
        (*c).m_arity = arity as u16;
        (*c).m_num_fixed = num_fixed as u16;
        o
    }

    pub fn lean_closure_arg_cptr(o: Obj) -> *mut Obj {
        (o as *mut u8).add(24) as *mut Obj
    }

    pub fn lean_closure_set(o: Obj, i: usize, a: Obj) {
        *lean_closure_arg_cptr(o).add(i) = a
    }

    pub fn lean_closure_get(o: Obj, i: usize) -> Obj {
        *lean_closure_arg_cptr(o).add(i)
    }

    pub fn lean_box_uint32(v: u32) -> Obj {
        lean_box(v as usize)
    }

    pub fn lean_unbox_uint32(o: Obj) -> u32 {
        lean_unbox(o) as u32
    }

    pub fn lean_box_uint64(v: u64) -> Obj {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_uint64(r, 0, v);
        r
    }

    pub fn lean_unbox_uint64(o: Obj) -> u64 {
        lean_ctor_get_uint64(o, 0)
    }

    pub fn lean_box_usize(v: usize) -> Obj {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(r, 0, v);
        r
    }

    pub fn lean_unbox_usize(o: Obj) -> usize {
        lean_ctor_get_usize(o, 0)
    }

    pub fn lean_box_float(v: f64) -> Obj {
        let r = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_float(r, 0, v);
        r
    }

    pub fn lean_unbox_float(o: Obj) -> f64 {
        lean_ctor_get_float(o, 0)
    }

    pub fn lean_box_float32(v: f32) -> Obj {
        let r = lean_alloc_ctor(0, 0, 4);
        lean_ctor_set_float32(r, 0, v);
        r
    }

    pub fn lean_unbox_float32(o: Obj) -> f32 {
        lean_ctor_get_float32(o, 0)
    }

    /// `lean_string_object`: header, byte size including the NUL, capacity, UTF-8 length, bytes.
    pub fn lean_string_size(o: Obj) -> usize {
        *((o as *const u8).add(8) as *const usize)
    }

    pub fn lean_string_cstr(o: Obj) -> *const u8 {
        (o as *const u8).add(32)
    }

    /// The bytes of a Lean string, without the NUL terminator.
    pub fn lean_string_bytes<'a>(o: Obj) -> &'a [u8] {
        std::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o) - 1)
    }

    /// A new Lean string with the given contents.
    pub fn mk_string(s: &str) -> Obj {
        lean_mk_string_unchecked(s.as_ptr() as *const c_char, s.len(), s.chars().count())
    }

    pub fn lean_array_size(o: Obj) -> usize {
        *((o as *const u8).add(8) as *const usize)
    }

    pub fn lean_alloc_array(size: usize, capacity: usize) -> Obj {
        let o = lean_alloc_object(24 + 8 * capacity);
        lean_set_st_header(o, LEAN_ARRAY, 0);
        *((o as *mut u8).add(8) as *mut usize) = size;
        *((o as *mut u8).add(16) as *mut usize) = capacity;
        o
    }

    pub fn lean_array_cptr(o: Obj) -> *mut Obj {
        (o as *mut u8).add(24) as *mut Obj
    }

    pub fn lean_usize_to_nat(n: usize) -> Obj {
        if n <= LEAN_MAX_SMALL_NAT {
            lean_box(n)
        } else {
            lean_big_usize_to_nat(n)
        }
    }

    pub fn lean_uint64_to_nat(n: u64) -> Obj {
        if n as usize <= LEAN_MAX_SMALL_NAT {
            lean_box(n as usize)
        } else {
            lean_big_uint64_to_nat(n)
        }
    }

    pub fn lean_usize_of_nat(a: Obj) -> usize {
        if lean_is_scalar(a) {
            lean_unbox(a)
        } else {
            lean_usize_of_big_nat(a)
        }
    }

    pub fn lean_uint64_of_nat(a: Obj) -> u64 {
        if lean_is_scalar(a) {
            lean_unbox(a) as u64
        } else {
            lean_uint64_of_big_nat(a)
        }
    }

    /// The limbs of a GMP-backed `Nat` object (`mpz_object`: header, `_mp_alloc`, `_mp_size`,
    /// `_mp_d`).
    pub fn mpz_limbs<'a>(o: Obj) -> &'a [u64] {
        let size = *((o as *const u8).add(12) as *const i32);
        let d = *((o as *const u8).add(16) as *const *const u64);
        std::slice::from_raw_parts(d, size.unsigned_abs() as usize)
    }

    pub fn lean_io_result_is_ok(r: Obj) -> bool {
        lean_ptr_tag(r) == 0
    }

    pub fn lean_io_result_get_value(r: Obj) -> Obj {
        lean_ctor_get(r, 0)
    }

    pub fn lean_io_result_mk_ok(a: Obj) -> Obj {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, a);
        r
    }

    pub fn lean_io_result_mk_error(e: Obj) -> Obj {
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, e);
        r
    }
}

/// The scalar field accessors of constructor objects, as `lean_h!` entries: `lean_ctor_get_*` and
/// `lean_ctor_set_*` at a byte offset from the start of the object fields.
macro_rules! scalar_accessors {
    ($($get:ident, $set:ident: $t:ty;)*) => {
        lean_h! {
            $(
                pub fn $get(o: Obj, offset: usize) -> $t {
                    ((lean_ctor_obj_cptr(o) as *const u8).add(offset) as *const $t).read_unaligned()
                }
                pub fn $set(o: Obj, offset: usize, v: $t) {
                    ((lean_ctor_obj_cptr(o) as *mut u8).add(offset) as *mut $t).write_unaligned(v)
                }
            )*
        }
    };
}

scalar_accessors! {
    lean_ctor_get_uint8, lean_ctor_set_uint8: u8;
    lean_ctor_get_uint16, lean_ctor_set_uint16: u16;
    lean_ctor_get_uint32, lean_ctor_set_uint32: u32;
    lean_ctor_get_uint64, lean_ctor_set_uint64: u64;
    lean_ctor_get_float, lean_ctor_set_float: f64;
    lean_ctor_get_float32, lean_ctor_set_float32: f32;
}

#[cfg(test)]
mod native_tests {
    /// spec 003 FR14 (gap 6): a name chosen by IR reaches no function of the C library but the
    /// math functions Lean's own `Float` externs use, nor one of the dynamic loader: the process
    /// has `system`, `execve`, `memcpy` and `dlsym`, and `lookup_native` gives none of them.
    #[test]
    fn natives_from_the_system_libraries_are_refused_but_libm_math() {
        #[cfg(unix)]
        let refused = ["system", "execve", "memcpy", "dlsym", "mprotect"];
        #[cfg(windows)]
        let refused = ["system", "_execve", "memcpy", "VirtualProtect"];
        for name in refused {
            assert!(
                !super::lookup_symbol(name).is_null(),
                "{name}: in the process"
            );
            assert!(super::lookup_native(name).is_null(), "{name}: refused");
        }
        // The C library's math functions, loaded here as slean's binary links them (and not
        // among the libraries slean-ir opened).
        #[cfg(unix)]
        let _ = super::dl_open(c"libm.so.6", super::RTLD_NOW | super::RTLD_GLOBAL);
        for name in ["sqrt", "sin", "atan2f", "fma"] {
            assert!(
                !super::lookup_native(name).is_null(),
                "{name}: a Float extern"
            );
        }
    }

    /// spec 003 FR25: a definition in slean's own program is no declaration's by its name alone, nor a module's
    /// initializer: only where stock Lean's process defines that name too. One of another object is.
    #[test]
    fn a_name_only_sleans_program_has_is_no_declarations_code() {
        let own = super::lookup_symbol as *const () as *mut std::ffi::c_void;
        for name in [
            "lean_nat_gcd",
            "l_Nat_add___boxed",
            "l_Lean_Meta_inferType",
            "initialize_Init",
            "initialize_Lean_Meta_Basic",
            "runtime_initialize_Std_Data",
        ] {
            assert_eq!(super::unless_only_sleans(name, own), own, "{name}");
        }
        let system = super::lookup_symbol("malloc");
        for name in [
            "lean_nat_lxor",
            "lean_nat",
            "# a comment",
            "",
            "l_SleanAbi_nativeHalf___boxed",
            "l_slean_ir_stub_n",
            "initialize_cadical",
            "initialize_Lean__Meta",
            "initialize_Leanx",
            "meta_initialize_cadical",
            "blake3_hasher_init",
        ] {
            assert!(super::unless_only_sleans(name, own).is_null(), "{name}");
            assert_eq!(super::unless_only_sleans(name, system), system, "{name}");
        }
    }

    /// spec 003 FR14 (gap 6): a native object's function is not refused because the mappings read
    /// before name another file at its address: they are read again first. A file mapped and
    /// unmapped earlier (the `.ir` files a shim is compiled from) left a stale mapping where a
    /// shim loaded later sat, and its functions were refused (`plugin_shim`'s two tests, run
    /// together, failed 1 run in 3).
    #[test]
    #[cfg(target_os = "linux")]
    fn a_stale_mapping_does_not_refuse_a_native() {
        let _ = super::dl_open(c"libm.so.6", super::RTLD_NOW | super::RTLD_GLOBAL);
        let p = super::lookup_symbol("lgamma");
        assert!(!p.is_null(), "lgamma: in the process");
        let lib = super::mapped_file(p as usize, true).expect("libm's mapping");
        super::allow_native_object(&lib);
        assert_eq!(super::lookup_native("lgamma"), p);
        {
            let mut maps = super::MAPPINGS.write().unwrap();
            let i = maps
                .iter()
                .position(|m| m.0 <= p as usize && (p as usize) < m.1)
                .expect("the mapping of lgamma");
            maps[i].2 = std::path::PathBuf::from("/nonexistent/Stale.ir");
        }
        assert_eq!(
            super::lookup_native("lgamma"),
            p,
            "refused on a stale mapping"
        );
    }

    /// spec 003 FR14 (gap 6): a function slean-ir registered at run time (compiled code) is a
    /// native implementation.
    #[test]
    fn registered_symbols_are_natives() {
        super::register_symbol("slean_fr14_registered_probe", 0x1000);
        assert_eq!(
            super::lookup_native("slean_fr14_registered_probe") as usize,
            0x1000
        );
    }

    /// spec 015 FR18: a function slean-ir compiled and registered is no definition a loaded library
    /// can bind (the plugin shim must provide it), while the process's own symbols are.
    #[test]
    fn registered_symbols_are_not_bindable() {
        super::register_symbol("slean_fr18_registered_probe", 0x1000);
        assert!(!super::lookup_symbol("slean_fr18_registered_probe").is_null());
        assert!(!super::bindable("slean_fr18_registered_probe"));
        assert!(super::bindable("malloc"));
    }
}

#[cfg(test)]
mod executable_tests {
    /// spec 003 FR14 (gap 6): the executable's segments come from its program headers, slid by
    /// where its `PT_PHDR` was loaded; zero-initialized data (`p_memsz` past `p_filesz`) is
    /// included, and a file that is not a 64-bit little-endian ELF gives none.
    #[test]
    fn elf_load_ranges_slide_the_load_segments() {
        let mut header = [0u8; 64];
        header[..4].copy_from_slice(b"\x7fELF");
        header[4] = 2;
        header[5] = 1;
        header[0x20..0x28].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        header[0x36..0x38].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        header[0x38..0x3a].copy_from_slice(&3u16.to_le_bytes()); // e_phnum
        let ph = |ty: u32, off: u64, vaddr: u64, memsz: u64| {
            let mut p = [0u8; 56];
            p[..4].copy_from_slice(&ty.to_le_bytes());
            p[8..16].copy_from_slice(&off.to_le_bytes());
            p[16..24].copy_from_slice(&vaddr.to_le_bytes());
            p[40..48].copy_from_slice(&memsz.to_le_bytes());
            p
        };
        let phdrs = [
            ph(6, 64, 64, 168),            // PT_PHDR
            ph(1, 0, 0, 0x5000),           // text
            ph(1, 0x5000, 0x6000, 0x3000), // data + bss
        ]
        .concat();
        let base = 0x55d0_0000_0000usize;
        assert_eq!(
            super::elf_load_ranges(base + 64, &header, &phdrs),
            Some(vec![(base, base + 0x5000), (base + 0x6000, base + 0x9000)])
        );
        let mut not_elf = header;
        not_elf[0] = 0;
        assert_eq!(super::elf_load_ranges(base + 64, &not_elf, &phdrs), None);
    }

    /// spec 003 FR14 (gap 6): this process's own code is in its executable, the C library's is
    /// not.
    #[test]
    fn this_code_is_in_the_executable() {
        assert!(super::in_executable(
            super::lookup_native as *const () as usize
        ));
        assert!(!super::in_executable(
            super::lookup_symbol("memcpy") as usize
        ));
    }
}

#[cfg(test)]
mod mapping_tests {
    use std::path::PathBuf;

    /// spec 003 FR14 (gap 6): `/proc/self/maps` gives each mapping its file, the `.bss` after a
    /// file included; the heap, the stack and anonymous memory have none.
    #[test]
    fn file_mappings_name_each_mapping_s_file() {
        let maps = "\
7f0000100000-7f0000101000 rw-p 00000000 00:00 0
7f0000000000-7f0000100000 r-xp 00000000 00:2a 456 /opt/a lib/libx.so (deleted)
55d000100000-55d000200000 rw-p 00000000 00:00 0                          [heap]
7ffd00000000-7ffd00021000 rw-p 00000000 00:00 0                          [stack]
";
        let m = super::file_mappings(maps);
        assert_eq!(m.len(), 4);
        assert_eq!(m[0], (0x55d000100000, 0x55d000200000, PathBuf::new()));
        assert_eq!(
            m[1],
            (
                0x7f0000000000,
                0x7f0000100000,
                PathBuf::from("/opt/a lib/libx.so")
            )
        );
        assert_eq!(m[3], (0x7ffd00000000, 0x7ffd00021000, PathBuf::new()));
        // sorted after reading: the anonymous mapping came first in the text, so it is not .bss
        assert_eq!(m[2].2, PathBuf::new());
        let bss = "\
7f0000000000-7f0000100000 r-xp 00000000 00:2a 456 /opt/libx.so
7f0000100000-7f0000101000 rw-p 00000000 00:00 0
";
        assert_eq!(
            super::file_mappings(bss)[1].2,
            PathBuf::from("/opt/libx.so")
        );
    }

    /// spec 003 FR14 (gap 6): the C library's functions are mapped from its file, which is
    /// found without `dladdr`.
    #[test]
    #[cfg(target_os = "linux")]
    fn the_c_library_s_functions_are_mapped_from_its_file() {
        let f = super::mapped_file(super::lookup_symbol("memcpy") as usize, false).expect("a file");
        assert!(f.to_string_lossy().contains("libc"), "{}", f.display());
    }
}

#[cfg(test)]
mod hidden_tests {
    /// spec 004 FR26: the multi-call binary running as `lean` hides the other tools' packages
    /// from by-name lookups: Lake's module initializers (the package's own and its modules', by
    /// prefix) and declarations, but not a user module whose name merely starts with `Lake`, nor
    /// Lean's own code.
    #[test]
    fn other_tools_packages_are_hidden() {
        let exact = vec!["initialize_Lake".to_string()];
        let prefixes = vec!["initialize_Lake_".to_string(), "l_Lake_".to_string()];
        let hidden = |n: &str| super::hidden_by(&exact, &prefixes, n);
        assert!(hidden("initialize_Lake"));
        assert!(hidden("initialize_Lake_Config_Env"));
        assert!(hidden("l_Lake_cli"));
        assert!(!hidden("initialize_Lakefile"));
        assert!(!hidden("initialize_Lean"));
        assert!(!hidden("l_Lean_Elab_Command_elabCommand"));
    }

    /// spec 044 FR45: in a program that runs modules beside its own code, a module's run finds none of
    /// its own packages' code, function or initializer, and the program's code finds all of it.
    #[test]
    fn a_module_s_run_finds_no_code_of_the_program_it_runs_in() {
        use std::cell::Cell;
        thread_local! {
            static IN_A_RUN: Cell<bool> = const { Cell::new(false) };
        }
        let (exact, prefixes) = super::package_symbols("Fr45Tool");
        super::hide_from_runs(exact, prefixes, || IN_A_RUN.with(Cell::get));
        let (its, others) = (
            ["l_Fr45Tool_f", "initialize_Fr45Tool"],
            ["l_Fr45Other_f", "initialize_Fr45Toolbox"],
        );
        for (at, name) in its.iter().chain(&others).enumerate() {
            super::register_symbol(name, 0x1000 * (at + 1));
        }
        let finds = |name: &str| !super::lookup_symbol(name).is_null();
        assert!(super::shows_only_here());
        assert!(its.iter().chain(&others).all(|n| finds(n)));
        IN_A_RUN.with(|r| r.set(true));
        assert!(!super::shows_only_here());
        assert!(!its.iter().any(|n| finds(n)) && others.iter().all(|n| finds(n)));
        assert!(super::lookup_declared("l_Fr45Tool_f").is_null());
        assert!(super::lookup_initializer("initialize_Fr45Tool").is_null());
    }

    /// spec 015 FR34: the trie of the hidden names and prefixes hides exactly what comparing a name
    /// with every one of them hides (`lean` hides four packages: twenty comparisons each symbol
    /// lookup made), for names sharing a hidden one's first bytes or shorter than it, nested
    /// prefixes and names, and a hidden set with an empty prefix.
    #[test]
    fn the_hidden_trie_hides_what_the_full_test_hides() {
        let mut exact = Vec::new();
        let mut prefixes = Vec::new();
        for p in ["Lake", "LakeMain", "LeanExport", "LeanChecker"] {
            let (e, pre) = super::package_symbols(p);
            exact.extend(e);
            prefixes.extend(pre);
        }
        let names = [
            "initialize_Lake",
            "initialize_Lake_Build",
            "initialize_LakeMain",
            "initialize_LakeM",
            "meta_initialize_LakeMain",
            "runtime_initialize_LeanChecker_Replay",
            "l_Lake_cli",
            "l_Lake_",
            "l_Lake",
            "l___private_LeanExport_0__x",
            "l___private_Lean_Parser_0__y",
            "l_Lean_Parser_Term_app",
            "l_Lakefile",
            "initialize_Lean",
            "initialize_Lean_Parser_Term",
            "l_",
            "",
            "lp_mathlib_Mathlib_x",
        ];
        let h = super::Hidden::new(exact.clone(), prefixes.clone());
        for n in names {
            assert_eq!(h.hides(n), super::hidden_by(&exact, &prefixes, n), "{n}");
        }
        assert!(h.hides("l_Lake_cli") && !h.hides("l_Lean_Parser_Term_app"));
        // A prefix inside another, and a name that is a prefix of a prefix.
        let (e, p) = (
            vec!["l_A".to_string()],
            vec!["l_A_".to_string(), "l_A_B_".to_string()],
        );
        let nested = super::Hidden::new(e.clone(), p.clone());
        for n in ["l_A", "l_A_", "l_A_C", "l_A_B", "l_A_B_x", "l_", "l_AB"] {
            assert_eq!(nested.hides(n), super::hidden_by(&e, &p, n), "{n}");
        }
        let all = super::Hidden::new(Vec::new(), vec![String::new()]);
        assert!(names.iter().all(|n| all.hides(n)));
        let none = super::Hidden::new(Vec::new(), Vec::new());
        assert!(!names.iter().any(|n| none.hides(n)));
    }
}

#[cfg(test)]
mod toolchain_dir_tests {
    use super::{toolchain_dir_from, toolchain_of_exe};
    use std::path::PathBuf;

    /// spec 015 FR22: the toolchain is found without starting a process: from `$LEAN_SYSROOT`,
    /// else from the executable's own toolchain (`<prefix>/bin/lean` beside `<prefix>/lib/lean`),
    /// and a `lean --print-prefix` that slean started never starts another (a release's `lean`
    /// on `PATH` started itself from its initializers without end).
    #[test]
    fn the_toolchain_is_found_without_running_lean_again() {
        let root = std::env::temp_dir().join(format!("slean-tc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("bin")).unwrap();
        std::fs::create_dir_all(root.join("lib").join("lean")).unwrap();
        let exe = root.join("bin").join("lean");
        assert_eq!(toolchain_of_exe(&exe), Some(root.clone()));
        assert_eq!(
            toolchain_dir_from(None, Some(exe.clone()), true),
            Ok(root.clone())
        );
        assert_eq!(
            toolchain_dir_from(Some("/sysroot".into()), Some(exe), true),
            Ok(PathBuf::from("/sysroot"))
        );
        // Outside a toolchain, inside a probe: an error, and no process started.
        let stray = root.join("lib").join("lean").join("lean");
        assert_eq!(toolchain_of_exe(&stray), None);
        assert!(toolchain_dir_from(None, Some(stray), true).is_err());
        let _ = std::fs::remove_dir_all(&root);
    }
}

/// Runs the test `name` in a process of its own, and whether this is that process: what the test asks is
/// asked of every library the process has open, and the tests beside it open some.
#[cfg(test)]
fn in_its_own_process(name: &str) -> bool {
    const CHILD: &str = "SLEAN_INTERNAL_NATIVE_OBJECT_CHILD";
    if std::env::var_os(CHILD).is_some() {
        return true;
    }
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
        .env(CHILD, "1")
        .output()
        .unwrap();
    let said = [out.stdout, out.stderr].concat();
    let said = String::from_utf8_lossy(&said);
    assert!(out.status.success() && said.contains("1 passed"), "{said}");
    false
}

#[cfg(test)]
mod native_shortcut_tests {
    /// spec 015 FR34: the lookup that skips the dynamic linker does so only for a name the
    /// executable lacks, and never hides a definition `lookup_native` accepts elsewhere: a symbol
    /// registered at run time or a C math function.
    #[test]
    fn skipping_the_dynamic_linker_hides_no_accepted_definition() {
        if !super::in_its_own_process(
            "abi::native_shortcut_tests::skipping_the_dynamic_linker_hides_no_accepted_definition",
        ) {
            return;
        }
        let lacks = || true;
        super::register_symbol("fr34_registered_symbol", 0x1234);
        assert!(!super::surely_not_native_given(
            "fr34_registered_symbol",
            lacks
        ));
        assert_eq!(
            super::lookup_native("fr34_registered_symbol") as usize,
            0x1234
        );
        assert!(!super::surely_not_native_given("sin", lacks));
        assert!(!super::surely_not_native_given(
            "fr34_no_such_symbol",
            || false
        ));
        // The test is an executable, with no library opened: a name its table lacks is skipped.
        assert!(super::surely_not_native_given("fr34_no_such_symbol", lacks));
        assert!(super::lookup_native("fr34_no_such_symbol").is_null());
    }
}

#[cfg(test)]
mod native_object_shortcut_tests {
    /// spec 015 FR65: with a native object opened, the lookup skips the dynamic linker only for a
    /// name the object's own table lacks too: one it defines (`cos`, libm's) is still looked up,
    /// and found.
    #[test]
    fn an_opened_object_s_symbols_are_still_found() {
        let libm = std::path::Path::new("/lib64/libm.so.6");
        let found = std::fs::metadata(libm).map_err(|e| format!("{}: {e}", libm.display()));
        if slean_test_env::need("glibc's libm", found).is_none() {
            return;
        }
        if !super::in_its_own_process(
            "abi::native_object_shortcut_tests::an_opened_object_s_symbols_are_still_found",
        ) {
            return;
        }
        super::set_native_symbols_lack(|o, name| {
            o.ends_with("libm.so.6") && name != "cos" && name != "fr65_both"
        });
        let lacks = || true;
        unsafe extern "C" {
            fn dlopen(
                file: *const std::ffi::c_char,
                mode: std::ffi::c_int,
            ) -> *mut std::ffi::c_void;
        }
        // RTLD_NOW | RTLD_GLOBAL, as an ahead-of-time library is opened
        // SAFETY: a NUL-terminated path; the library stays loaded.
        assert!(!unsafe { dlopen(c"/lib64/libm.so.6".as_ptr(), 0x2 | 0x100) }.is_null());
        super::allow_native_object(libm);
        assert!(super::surely_not_native_given("fr65_no_such_symbol", lacks));
        assert!(!super::surely_not_native_given("fr65_both", lacks));
        assert!(!super::lookup_native("cos").is_null(), "libm's own cos");
        assert!(super::lookup_native("fr65_no_such_symbol").is_null());
        assert!(super::retire_native_object(libm));
    }
}
