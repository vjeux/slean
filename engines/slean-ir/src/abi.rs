//! The Lean runtime ABI that slean-ir uses, as in Lean v4.36.0's `lean.h`.
//!
//! `lean.h`'s inline functions are the runtime's own, one text that both crates compile (`lean_inline.rs`), over the same
//! objects (`slean_rt_core::layout`). The functions that they and slean-ir call out of line are bound another way: slean-ir
//! links with no runtime. It resolves them when it starts, by `dlsym`, either from Lean's `libleanshared` (see
//! [`load_toolchain`]) or from the running process when the runtime is linked in (see [`load_process`]).

#![allow(clippy::missing_safety_doc)]

use crate::name::{IrPhases, Name, initialized_by, module_init_fn_name};
use slean_base::sync::OnceLock;
use slean_base::toolchain::Toolchain;
use slean_os::objects;
pub use slean_rt_core::layout::*;
use std::ffi::{CStr, CString, c_char, c_void};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, Ordering};

pub type Obj = *mut lean_object;

/// spec 015 FR15, spec 035 FR51: the runtime's functions that slean-ir calls and that the code which it compiles calls, each once, for the macro
/// `$to`. This is the only list of them. [`Runtime`] is made of it, so that no other name can be called; and so is slean-ir-capi's table of their
/// addresses, for a program that slean's library is linked into and that has no names.
#[macro_export]
macro_rules! of_the_runtime {
    ($to:ident) => {
        $to! {
            // (each has a name of slean's own besides: spec 010 FR25)
            own {
                lean_add_heartbeats,
                lean_alloc_object,
                lean_alloc_small_object_core,
                lean_apply_1,
                lean_apply_2,
                lean_apply_3,
                lean_apply_4,
                lean_apply_5,
                lean_apply_6,
                lean_apply_7,
                lean_apply_8,
                lean_apply_9,
                lean_apply_10,
                lean_apply_11,
                lean_apply_12,
                lean_apply_13,
                lean_apply_14,
                lean_apply_15,
                lean_apply_16,
                lean_apply_m,
                lean_apply_n,
                lean_array_get_panic,
                lean_array_push,
                lean_array_set_panic,
                lean_big_int64_to_int,
                lean_big_int_to_nat,
                lean_big_size_t_to_int,
                lean_big_uint64_to_nat,
                lean_big_usize_to_nat,
                lean_byte_array_push,
                lean_copy_byte_array,
                lean_copy_expand_array_nonlinear,
                lean_copy_float_array,
                lean_cstr_to_nat,
                lean_dec_ref_cold,
                lean_float32_once_cold,
                lean_float_array_push,
                lean_float_once_cold,
                lean_free_object,
                lean_inc_heartbeat,
                lean_inc_ref_huge_n,
                lean_initialize_runtime_module,
                lean_int16_of_big_int,
                lean_int32_of_big_int,
                lean_int64_of_big_int,
                lean_int8_of_big_int,
                lean_int_big_add,
                lean_int_big_div,
                lean_int_big_ediv,
                lean_int_big_emod,
                lean_int_big_eq,
                lean_int_big_le,
                lean_int_big_lt,
                lean_int_big_mod,
                lean_int_big_mul,
                lean_int_big_neg,
                lean_int_big_nonneg,
                lean_int_big_sub,
                lean_internal_panic,
                lean_internal_panic_overflow,
                lean_io_result_show_error,
                lean_isize_of_big_int,
                lean_mark_mt,
                lean_mark_persistent,
                lean_mk_string_unchecked,
                lean_nat_big_add,
                lean_nat_big_div,
                lean_nat_big_eq,
                lean_nat_big_land,
                lean_nat_big_le,
                lean_nat_big_lor,
                lean_nat_big_lt,
                lean_nat_big_mod,
                lean_nat_big_mul,
                lean_nat_big_shiftr,
                lean_nat_big_sub,
                lean_nat_big_xor,
                lean_nat_overflow_mul,
                lean_obj_once_cold,
                lean_profileit,
                lean_set_panic_messages,
                lean_string_eq_cold,
                lean_string_utf8_get_fast_cold,
                lean_string_utf8_next_fast_cold,
                lean_uint16_of_big_nat,
                lean_uint16_once_cold,
                lean_uint32_of_big_nat,
                lean_uint32_once_cold,
                lean_uint64_of_big_nat,
                lean_uint64_once_cold,
                lean_uint8_of_big_nat,
                lean_uint8_once_cold,
                lean_usize_of_big_nat,
                lean_usize_once_cold,
            }
            // (and these don't: what Lean's library exports, what another crate has, and C++'s functions. `uint64_t` is `unsigned long` (`m`) on Linux, `unsigned long long` (`y`) on macOS and Windows (LLP64,
            // spec 035 FR7, FR11))
            others {
                #[cfg(any(target_vendor = "apple", target_os = "windows"))]
                _ZN4lean14set_heartbeatsEy,
                #[cfg(not(any(target_vendor = "apple", target_os = "windows")))]
                _ZN4lean14set_heartbeatsEm,
                _ZN4lean18get_num_heartbeatsEv,
                _ZN4lean25register_thread_finalizerEPFvPvES0_,
                lean_compacted_region_read,
                lean_float32_of_nat,
                lean_float_of_nat,
                lean_mk_io_user_error,
            }
        }
    };
}

macro_rules! runtime {
    (own { $($own:ident,)* } others { $($(#[$on:meta])* $other:ident,)* }) => {
        /// A function of the runtime's that slean-ir or the code which it compiles calls ([`of_the_runtime!`]), by its name in C.
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Runtime {
            $($own,)*
            $($(#[$on])* $other,)*
        }

        impl Runtime {
            /// All of them.
            pub const ALL: &[Runtime] = &[$(Runtime::$own,)* $($(#[$on])* Runtime::$other,)*];

            /// Its name in C.
            pub const fn name(self) -> &'static str {
                match self {
                    $(Runtime::$own => stringify!($own),)*
                    $($(#[$on])* Runtime::$other => stringify!($other),)*
                }
            }
        }
    };
}
of_the_runtime!(runtime);

impl Runtime {
    /// `lean_apply_<n>`, which calls a closure with `n` arguments, where there is one. (`lean_apply_n` does it for more.)
    pub(crate) fn apply(n: usize) -> Option<Runtime> {
        use Runtime::*;
        let of = [
            lean_apply_1,
            lean_apply_2,
            lean_apply_3,
            lean_apply_4,
            lean_apply_5,
            lean_apply_6,
            lean_apply_7,
            lean_apply_8,
            lean_apply_9,
            lean_apply_10,
            lean_apply_11,
            lean_apply_12,
            lean_apply_13,
            lean_apply_14,
            lean_apply_15,
            lean_apply_16,
        ];
        of.get(n.checked_sub(1)?).copied()
    }
}

/// The runtime's functions that code here calls: those whose arguments have to be right, then those that anyone may call.
macro_rules! runtime_fns {
    (with_a_contract { $($name:ident ( $($a:ident : $t:ty),* ) $(-> $r:ty)? ;)* }
     without { $($safe:ident () -> $never:ty ;)* }) => {
        #[allow(non_snake_case)]
        struct Fns {
            $($name: unsafe extern "C-unwind" fn($($t),*) $(-> $r)?,)*
            $($safe: extern "C-unwind" fn() -> $never,)*
        }

        fn load_fns(lookup: &dyn Fn(&str) -> *mut c_void) -> Result<Fns, String> {
            let find = |f: Runtime| match lookup(f.name()) {
                p if p.is_null() => Err(format!("Lean runtime symbol `{}` not found", f.name())),
                p => Ok(p),
            };
            // SAFETY: each symbol has this C signature in lean.h.
            unsafe {
                Ok(Fns {
                    $($name: std::mem::transmute::<
                        *mut c_void,
                        unsafe extern "C-unwind" fn($($t),*) $(-> $r)?,
                    >(find(Runtime::$name)?),)*
                    $($safe: std::mem::transmute::<*mut c_void, extern "C-unwind" fn() -> $never>(
                        find(Runtime::$safe)?,
                    ),)*
                })
            }
        }

        $(
            #[inline]
            pub unsafe fn $name($($a: $t),*) $(-> $r)? {
                // SAFETY: the runtime function of this name, bound with lean.h's signature, on
                // arguments meeting its contract (the caller's).
                unsafe { (fns().$name)($($a),*) }
            }
        )*
        $(
            #[inline]
            pub fn $safe() -> $never {
                (fns().$safe)()
            }
        )*
    };
}

runtime_fns! {
    with_a_contract {
        lean_initialize_runtime_module();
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
        lean_nat_big_add(a: Obj, b: Obj) -> Obj;
        lean_nat_big_sub(a: Obj, b: Obj) -> Obj;
        lean_nat_big_mul(a: Obj, b: Obj) -> Obj;
        lean_nat_overflow_mul(a: usize, b: usize) -> Obj;
        lean_nat_big_eq(a: Obj, b: Obj) -> bool;
        lean_nat_big_le(a: Obj, b: Obj) -> bool;
        lean_nat_big_lt(a: Obj, b: Obj) -> bool;
        lean_copy_expand_array_nonlinear(a: Obj, expand: bool) -> Obj;
        lean_array_get_panic(default: Obj) -> Obj;
        lean_array_set_panic(a: Obj, v: Obj) -> Obj;
        lean_array_push(a: Obj, v: Obj) -> Obj;
        lean_string_eq_cold(s: Obj, t: Obj) -> bool;
        lean_io_result_show_error(r: Obj);
        lean_mk_io_user_error(s: Obj) -> Obj;
        lean_compacted_region_read(fname: Obj, deps: Obj, w: Obj) -> Obj;
        // `profileit` (library/time_task.cpp): `category` and `opts` borrowed, `f` and `decl` owned.
        lean_profileit(category: Obj, opts: Obj, f: Obj, decl: Obj) -> Obj;
    }
    without {
        lean_internal_panic_overflow() -> !;
    }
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
    /// The code running here does something for which it needs something of a process of its own, by what each is called: the error where
    /// its session shares the process with others (slean-rt-core's `runs::own_process`).
    pub own_process: fn(&'static str, &str) -> Result<(), String>,
    /// Another thread frees this soon (slean-rt-core's `session::free_elsewhere`).
    pub free_elsewhere: fn(std::sync::Arc<dyn std::any::Any + Send + Sync>),
}

static SESSION_HOOKS: OnceLock<SessionHooks> = OnceLock::new();

/// spec 044 FR5: sets [`SessionHooks`], once, before any session runs.
pub fn set_session_hooks(hooks: SessionHooks) {
    let _ = SESSION_HOOKS.set(hooks);
}

/// spec 044 FR5: the number of the session bound to the calling thread, 0 for none or in a process
/// that runs no sessions.
pub fn session_id() -> u64 {
    SESSION_HOOKS.get().map_or(0, |h| (h.id)())
}

/// The hooks a process running sessions set ([`set_session_hooks`]).
pub fn session_hooks() -> Option<SessionHooks> {
    SESSION_HOOKS.get().copied()
}

static FNS: OnceLock<Fns> = OnceLock::new();

/// The runtime's functions, bound when the first of them is asked for (spec 015 FR28): whatever a process does first with a
/// Lean object, nobody has to have come by an entry point that binds them.
#[inline]
fn fns() -> &'static Fns {
    #[cold]
    fn bind() -> &'static Fns {
        load_process().expect("the Lean runtime, which slean_ir::abi::load_toolchain loads");
        FNS.get().expect("bound just now")
    }
    FNS.get().unwrap_or_else(bind)
}

/// Prints an error message on stderr as Lean's C++ code does (`std::cerr << msg`): `std::cerr` is
/// tied to `std::cout`, which flushes the C `stdout` that Lean's `IO` writes to, so output printed
/// before the error appears before it. (No other stream: one that a thread is reading from would hold this up.)
pub fn print_error(msg: &str) {
    slean_os::flush_stdout();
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
    let find = || {
        #[cfg(any(target_vendor = "apple", target_os = "windows"))]
        let set = Runtime::_ZN4lean14set_heartbeatsEy;
        #[cfg(not(any(target_vendor = "apple", target_os = "windows")))]
        let set = Runtime::_ZN4lean14set_heartbeatsEm;
        let at = |f: Runtime| of_the_runtime(f.name()) as usize;
        (
            at(Runtime::_ZN4lean18get_num_heartbeatsEv),
            at(set),
            at(Runtime::_ZN4lean25register_thread_finalizerEPFvPvES0_),
        )
    };
    let (g, s, r) = F.get().copied().unwrap_or_else(|| {
        let found = find();
        // (a process without a runtime may load one yet: [`load_toolchain`])
        if found.0 != 0 {
            let _ = F.set(found);
        }
        found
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

/// Sets this thread's heartbeats.
pub fn set_heartbeats(n: u64) {
    // SAFETY: setting this thread's count.
    unsafe { heartbeat_fns().1(n) }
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

/// Whether a shared library named `name` (its SONAME, or the name it was loaded under) is loaded in this process.
pub fn is_loaded(name: &str) -> bool {
    CString::new(name).is_ok_and(|name| objects::loaded_from(&name).is_some())
}

/// Runs `initializer`, a module's (`lean_object* initialize_M(uint8_t builtin)`), as `Dynlib.Symbol.runAsInit` does. The (owned) `IO.Error`
/// where it fails.
///
/// # Safety
/// It is one.
pub unsafe fn initialize(initializer: *mut c_void) -> Result<(), Obj> {
    // SAFETY: a module's initializer (the caller's contract), which returns an owned IO result.
    unsafe {
        let f =
            std::mem::transmute::<*mut c_void, unsafe extern "C-unwind" fn(u8) -> Obj>(initializer);
        let r = f(1);
        // (it may have taken a signal's handler: spec 017 FR83)
        slean_os::late::ran();
        if lean_io_result_is_ok(r) {
            lean_dec(r);
            return Ok(());
        }
        let e = lean_ctor_get(r, 0);
        lean_inc(e);
        lean_dec_ref(r);
        Err(e)
    }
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
    if of_initializer(name).is_some() {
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
    HIDDEN.get().is_some_and(|h| h.hides(name)) && !is_revealed(name)
        || FROM_RUNS
            .get()
            .is_some_and(|(h, in_a_run)| in_a_run() && h.hides(name))
}

/// spec 002 FR36: whether `symbol` is of a package that this tool hides ([`hide_symbols`]), revealed or not: an initializer,
/// a function or a constant of it, or what the compiler made for one of these of another package's function
/// (`Array.map._at_.Lake.f.spec_0`).
pub fn is_a_tools(symbol: &str) -> bool {
    const MADE_FOR: &str = "___at___00";
    HIDDEN.get().is_some_and(|hidden| {
        let made_for = |(at, _): (usize, &str)| {
            let whom = &symbol[at + MADE_FOR.len()..];
            hidden.hides(&format!("l_{whom}"))
        };
        hidden.hides(symbol) || symbol.match_indices(MADE_FOR).any(made_for)
    })
}

/// Whether `name` is of a package that [`reveal_package`] revealed.
fn is_revealed(name: &str) -> bool {
    let revealed = REVEALED.read().unwrap_or_else(|e| e.into_inner());
    let of = |(exact, prefixes): &(Vec<_>, Vec<_>)| hidden_by(exact, prefixes, name);
    revealed.iter().any(of)
}

/// The names of package `p`'s compiled code that a tool hides (spec 004 FR26): its modules'
/// initializers (`initialize_P`, `initialize_P_…`, in every phase) and its declarations
/// (`l_P_…`, `l___private_P_…`), as exact names and prefixes for [`hide_symbols`].
pub fn package_symbols(p: &str) -> (Vec<String>, Vec<String>) {
    let mut exact = Vec::new();
    let mut prefixes = Vec::new();
    let name = Name::from_dotted(p);
    for phases in [IrPhases::All, IrPhases::Runtime, IrPhases::Comptime] {
        let initializer = module_init_fn_name(&name, None, phases);
        prefixes.push(format!("{initializer}_"));
        exact.push(initializer);
    }
    let private = Name::from_dotted("_private").str(p);
    prefixes.extend([name, private].map(|n| format!("{}_", n.mangle("l_"))));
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
        // (a module of the package that was found without an initializer has one from here on)
        note_initializers_changed();
    }
}

/// [`reveal_package`] of the package that the module `m` of Lean's own library is in.
pub fn reveal_package_of(m: &Name) {
    if let Some(package) = m.parts().next().and_then(|p| p.as_str()) {
        reveal_package(package);
    }
}

/// A function's address, by its name in C.
pub struct Given(pub &'static str, pub *const ());

// SAFETY: a function's address, which nothing here writes to or reads from.
unsafe impl Sync for Given {}
// SAFETY: as `Sync`'s.
unsafe impl Send for Given {}

/// The runtime's functions that slean-ir calls, of a process whose program is linked with them.
static RUNTIME: OnceLock<crate::code::FxMap<&'static str, usize>> = OnceLock::new();

/// spec 035 FR51: gives slean-ir the runtime's `functions` that it calls and that compiled code calls. (A program that slean's library
/// is linked into has no names that they could be found by.) slean-ir-capi's `install` does, once a process.
pub fn give_the_runtime(functions: &'static [Given]) {
    let by_name = functions.iter().map(|f| (f.0, f.1.expose_provenance()));
    let _ = RUNTIME.set(by_name.collect());
}

/// The runtime's function `name`: the one that was given ([`give_the_runtime`]), else the process's, null if it has none.
pub(crate) fn of_the_runtime(name: &str) -> *mut c_void {
    match RUNTIME.get().and_then(|given| given.get(name)) {
        Some(at) => std::ptr::with_exposed_provenance_mut(*at),
        None => lookup_symbol(name),
    }
}

/// spec 010 FR25: slean's own name for the runtime's function `name`, and where the function is. None where slean's runtime has no function of that name, nor of any other where Lean's runtime is this process's.
pub(crate) fn by_its_own_name(name: &str) -> Option<(Arc<str>, *mut c_void)> {
    /// What was found: no more than the program has of them.
    type Known = crate::code::FxMap<String, (Arc<str>, usize)>;
    static KNOWN: OnceLock<slean_base::sync::RwLock<Known>> = OnceLock::new();
    let known = KNOWN.get_or_init(Default::default);
    let there =
        |(own, at): &(Arc<str>, usize)| (own.clone(), std::ptr::with_exposed_provenance_mut(*at));
    if let Some(found) = known.read().unwrap().get(name) {
        return Some(there(found));
    }
    let own = slean_base::symbol::of_sleans_own(name);
    let at = objects::symbol_of_own(&CString::new(own.as_str()).ok()?).expose_provenance();
    let found = (at != 0).then(|| (Arc::from(own), at))?;
    let given = there(&found);
    known.write().unwrap().insert(name.to_string(), found);
    Some(given)
}

/// Whether an object that slean compiles asks for the C function `name` by slean's own name for it, which no C code has. (Of Lean's runtime, which tests run on and which has no such names, it's what `lean.h` has.)
pub(crate) fn is_asked_for_apart(name: &str) -> bool {
    let runs_on_sleans = by_its_own_name(Runtime::lean_add_heartbeats.name()).is_some();
    match runs_on_sleans {
        true => by_its_own_name(name).is_some(),
        false => crate::c_types::in_header(name).is_some(),
    }
}

/// Looks a symbol up among the registered ones, then in the running process and every library it
/// loaded globally. What slean's own program has under a name that [`hide_symbols`] or [`hide_from_runs`] hides is not found:
/// then it's the next object's.
pub fn lookup_symbol(name: &str) -> *mut c_void {
    let hidden = is_hidden(name);
    if !hidden && let Some(&p) = registered_symbols().read().unwrap().get(name) {
        return p as *mut c_void;
    }
    let p = dynamic_symbol(name);
    // Two things are in the way of a library that was loaded after them: what is hidden, slean's own, though a module of the user's may have the name of one of its tools';
    // and one that has all of Lean's names, and nothing by them (spec 015 FR18).
    if !(hidden && is_own(p)) && !crate::jit::plugin::is_in_a_door(p.addr()) {
        return p;
    }
    // (The loader says it on Linux alone. It stays loaded, as one does in which the loader has found something for everybody.)
    let others = native_objects();
    let mut found = others.iter().filter(|o| !o.is_program());
    let found = found.find_map(|o| Some(o.code(name)).filter(|p| !p.is_null()));
    found.unwrap_or(std::ptr::null_mut())
}

/// The dynamic linker's process-wide definition of `name`, null when none.
/// The name is made a C string on the stack when it fits (every Lean symbol in practice), so that
/// a lookup allocates nothing (spec 015 FR34).
fn dynamic_symbol(name: &str) -> *mut c_void {
    let b = name.as_bytes();
    if b.contains(&0) {
        return std::ptr::null_mut();
    }
    let mut buf = [0u8; 512];
    let heap: CString;
    let name = if b.len() < buf.len() {
        buf[..b.len()].copy_from_slice(b);
        CStr::from_bytes_until_nul(&buf).expect("zeroed past the name")
    } else {
        heap = CString::new(name).expect("no NUL (checked above)");
        &heap
    };
    objects::symbol(name)
}

/// spec 015 FR18: whether a library loaded now can bind `name`: the dynamic linker's definition
/// (`dlsym(RTLD_DEFAULT)`), whatever [`lookup_symbol`] answers from the functions slean-ir
/// compiled and registered in this process, which are in no symbol table a library sees.
pub fn bindable(name: &str) -> bool {
    !dynamic_symbol(name).is_null()
}

/// Loads the shared library `path` globally (`RTLD_NOW | RTLD_GLOBAL`, as Lean's `loadDynlib`).
pub fn load_library(path: &Path) -> Result<(), String> {
    let c = CString::new(path.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    slean_base::natives::note_library(&path.to_string_lossy());
    let loaded = objects::load(&c, true);
    loaded.map_err(|e| format!("cannot load {}: {e}", path.display()))?;
    note_initializers_changed();
    Ok(())
}

/// Loads the library `path`, which has nothing but names (`jit::plugin`), for all that are loaded after it.
pub(crate) fn load_names(path: &Path) -> Result<(), String> {
    let c = CString::new(path.as_os_str().as_encoded_bytes()).map_err(|e| e.to_string())?;
    objects::load(&c, true)?;
    note_initializers_changed();
    Ok(())
}

/// An object of this process that a declaration's native code may be in ([`lookup_native`]): its program, slean's own
/// library where that isn't the program, and each one that didn't come with slean's own: a library that the user named, and
/// what that needs, and what `LD_PRELOAD` has added.
#[derive(Clone, Debug)]
pub struct Object(Arc<Loaded>);

#[derive(Debug)]
struct Loaded {
    at: objects::Object,
    /// Whether it is the process's program or has slean's own code, which are never unloaded.
    is_program: bool,
    /// What says of most names that it does not define them, read where one is first asked for; `None` where nothing does.
    filter: OnceLock<Option<objects::Filter>>,
    /// Whether it is loaded for good, once its code was asked for ([`Object::code`]).
    stays: OnceLock<bool>,
    /// Set for one that slean has opened ([`Object::opened`]), or that the program is linked with.
    opened: OnceLock<()>,
}

/// What a library's code gets by a name in C: this, null if nothing. `None` where nothing says it.
pub type Got = Option<*mut c_void>;

fn swap<A, B>((a, b): (A, B)) -> (B, A) {
    (b, a)
}

/// The process's objects that native code may be in, in the loader's order, as of so many changes to them.
type Snapshot = ((u64, u64), Arc<[Object]>);

/// The process's objects that native code may be in, as the loader has them now.
fn native_objects() -> Arc<[Object]> {
    static LAST: slean_base::sync::RwLock<Option<Snapshot>> = slean_base::sync::RwLock::new(None);
    let last = LAST.read().unwrap().clone();
    let now = objects::changes();
    if let Some((then, objects)) = &last
        && now == *then
    {
        return objects.clone();
    }
    // (asked for after `now`: with what was loaded since, an answer is made again, never too late)
    let all = objects::objects();
    let came_with_slean = objects::came_with_this(&all);
    let here = native_objects as *const () as usize;
    // (slean's library in a user's program: what that is linked with besides)
    let of_users = !all.first().is_some_and(|program| program.has(here));
    let came_with_program = match of_users {
        true => objects::came_with(&all, Some(0)),
        false => vec![false; all.len()],
    };
    // (what is known of one stays, as long as none was unloaded: another one can be where that was. One that is loaded for good
    // is the one it was)
    let same = |then: &(u64, u64)| now.1 == then.1;
    let stays = |o: &&Object| o.0.stays.get() == Some(&true);
    let known: Vec<Object> = match &last {
        Some((then, all)) if same(then) => all.to_vec(),
        Some((_, all)) => all.iter().filter(stays).cloned().collect(),
        None => Vec::new(),
    };
    let object = |(i, at): (usize, objects::Object)| {
        let is_program = i == 0 || at.has(here);
        let came_with_slean = came_with_slean[i];
        // (one without code has nobody's, and one of the toolchain's that has only names: `jit::plugin`'s)
        let has_names_alone = || at.code.is_empty() || crate::jit::plugin::is_a_door(&at);
        if !is_program && (came_with_slean || has_names_alone()) {
            return None;
        }
        let mut known = known.iter();
        Some(known.find(|o| o.0.at == at).cloned().unwrap_or_else(|| {
            Object(Arc::new(Loaded {
                at,
                is_program,
                filter: OnceLock::new(),
                stays: OnceLock::new(),
                opened: match came_with_program[i] {
                    true => OnceLock::from(()),
                    false => OnceLock::new(),
                },
            }))
        }))
    };
    let objects: Arc<[Object]> = all.into_iter().enumerate().filter_map(object).collect();
    *LAST.write().unwrap() = Some((now, objects.clone()));
    objects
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

/// spec 015 FR34, FR65: whether no object that [`lookup_native`] accepts can define `name`, known without the dynamic
/// linker, whose miss scans every loaded object and formats an error message (about 2,100 instructions; importing
/// `Mathlib.Data.Set.Basic` with a library loaded missed 6,121 times): slean's own table lacks it, the others' filters stop
/// it, and it is neither registered nor one of [`LIBM_NATIVES`], nor asked about by the probe log, which names the object of
/// a refused definition. False where slean's own object doesn't say which names it has.
fn surely_not_native(name: &str) -> bool {
    let Some(own) = objects::Table::own() else {
        return false;
    };
    own.find(name.as_bytes()).is_none()
        && !LIBM_NATIVES.contains(&name)
        && !crate::probe::enabled()
        && !registered_symbols().read().unwrap().contains_key(name)
        && native_objects()
            .iter()
            .all(|o| o.is_own() || o.surely_lacks(name))
}

/// spec 003 FR14 (gap 6): the address of `name` as the native implementation of a declaration
/// (an `@[extern]` C function, an `@[export]` name, a compiled declaration's symbol), all names
/// that files on disk (`.ir`, `.olean`) choose. Null where the C library defines it or another one that slean itself is
/// linked with (`system`, `execve`, `memcpy`, `dlsym`, ...), which IR from a file must not reach, but for [`LIBM_NATIVES`]. A
/// refusal is noted in the probe log (`native-refused`).
pub fn lookup_native(name: &str) -> *mut c_void {
    if surely_not_native(name) {
        return std::ptr::null_mut();
    }
    let p = lookup_symbol(name);
    if p.is_null()
        || LIBM_NATIVES.contains(&name)
        || registered_symbols().read().unwrap().contains_key(name)
        || native_objects().iter().any(|o| o.has(p))
    {
        return p;
    }
    if crate::probe::enabled() {
        let file = file_of(p).unwrap_or_default();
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

/// What follows `initialize_` in the name of a module's initializer, for whichever phase.
fn of_initializer(name: &str) -> Option<&str> {
    let mut phases = ["runtime_", "meta_"].iter();
    let phase = phases.find_map(|p| name.strip_prefix(p));
    phase.unwrap_or(name).strip_prefix("initialize_")
}

/// Whether stock Lean's process has a definition of `name`, one slean's own program has. `l_…` is a
/// function of Lean's library, whose names slean's are (`xtask abi-verify`) but for `l_Slean…`
/// and `l_slean_…`, its own, and those of `LeanExport`, which this Lean does not have (v4.36.0 is the first);
/// `initialize_…` the initializer of one of its modules.
pub fn stock_defines(name: &str) -> bool {
    if let Some(n) = name.strip_prefix("l_") {
        let n = n.strip_prefix("__private_").unwrap_or(n);
        return !["Slean", "slean_", "LeanExport_"]
            .iter()
            .any(|own| n.starts_with(own));
    }
    if let Some(m) = of_initializer(name) {
        // (`Lean_Meta` is in the package `Lean`; `Lean__Meta` is one component, `Lean_Meta`)
        return crate::name::LEANS.iter().any(|root| {
            m.strip_prefix(root.text())
                .is_some_and(|m| m.is_empty() || m.starts_with('_') && !m.starts_with("__"))
        });
    }
    stock_names().binary_search(&name).is_ok()
}

/// Whether a declaration of Lean's own library may have the name `name` in C: its symbol, or a name that it's exported under. (The
/// runtime's functions are named so too.)
pub fn may_be_leans(name: &str) -> bool {
    let is_exports = |name: &str| name.starts_with("lean_") || name.starts_with("lake_");
    name.starts_with("l_") || is_exports(name) && stock_defines(name)
}

/// Whether `p` is in slean's own program: `lean`, or `libleanshared`, which a user's program that evaluates
/// Lean code links (the executable is the user's there, and what it defines counts).
pub fn is_own(p: *const c_void) -> bool {
    static OWN: OnceLock<Vec<std::ops::Range<usize>>> = OnceLock::new();
    let own = OWN.get_or_init(|| {
        let here = is_own as *const () as usize;
        let own = objects::objects().into_iter().find(|o| o.has(here));
        own.map(|o| o.parts).unwrap_or_default()
    });
    own.iter().any(|part| part.contains(&(p as usize)))
}

/// Whether `addr` is in the running executable, its zero-initialized data included.
pub(crate) fn in_executable(addr: usize) -> bool {
    static PROGRAM: OnceLock<Vec<std::ops::Range<usize>>> = OnceLock::new();
    let program = PROGRAM.get_or_init(|| {
        let program = objects::objects().into_iter().next();
        program.map(|o| o.parts).unwrap_or_default()
    });
    program.iter().any(|part| part.contains(&addr))
}

/// Whether `p`, which a library's code gets by the name in C of a function or constant of Lean's own library, is that one: it's in
/// slean's own program, or slean has given it that name, or leads that name to it ([`crate::jit::plugin`]). (Or it's in the program that runs, which a user
/// has linked with Lean's library: there that one's counts, as in stock Lean.)
pub fn is_leans(p: *const c_void) -> bool {
    use crate::jit::plugin::{has_given, is_in_a_door};
    let at = p.addr();
    is_own(p) || in_executable(at) || has_given(at) || is_in_a_door(at)
}

/// Whether slean's own program defines `name`.
pub fn is_sleans(name: &str) -> bool {
    let p = lookup_symbol(name);
    !p.is_null() && is_own(p)
}

/// Whether `sym` is a C function that code calls without a declaration of Lean's naming it.
pub fn is_called_anywhere(sym: &str) -> bool {
    crate::c_types::in_header(sym).is_some()
        || LIBM_NATIVES.contains(&sym)
        || ["memcpy", "memmove", "memset", "memcmp"].contains(&sym)
}

/// Whether `sym` is a function of a library that slean's own program is linked with, the C library before
/// all, or a name that C keeps for its compiler and library, which begins with `__`.
fn is_the_systems(sym: &str) -> bool {
    let found = || !lookup_symbol(sym).is_null() && lookup_native(sym).is_null();
    sym.starts_with("__") || found()
}

/// spec 003 FR25: whether any code may call something else by the name `sym` than the definition that is
/// exported under it: a function of Lean's runtime or library, a module's initializer, or a function of the C
/// library's other than [`LIBM_NATIVES`]. (A C compiler makes calls of those that no source has: gcc one of
/// `sincos` of `sin x` and `cos x`, clang one of `ldexp` of `exp2` of an integer.)
pub fn is_called_by_any(sym: &str) -> bool {
    let c = is_called_anywhere(sym) || stock_defines(sym) || is_sleans(sym) || is_the_systems(sym);
    c && !LIBM_NATIVES.contains(&sym) || sym.starts_with("l_") || sym.contains("initialize_")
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

impl PartialEq for Object {
    fn eq(&self, other: &Object) -> bool {
        self.0.at == other.0.at
    }
}

impl Eq for Object {}

impl Object {
    /// The objects that define `init`, the initializer of a module. The first is the one whose initializer
    /// this process runs ([`lookup_initializer`]).
    pub fn with(init: &str) -> Vec<Object> {
        if surely_not_native(init) {
            return Vec::new();
        }
        let first = lookup_initializer(init);
        let defines = |o: &&Object| match o.is_program() {
            true => !first.is_null() && o.has(first),
            false => !o.symbol(init).is_null(),
        };
        let all = native_objects();
        let mut objects: Vec<Object> = all.iter().filter(defines).cloned().collect();
        if let Some(i) = objects.iter().position(|o| o.has(first)) {
            objects.swap(0, i);
        }
        objects
    }

    /// The libraries of this process that native code may be in, but for slean's own.
    pub fn libraries() -> Vec<Object> {
        let all = native_objects();
        all.iter().filter(|o| !o.is_program()).cloned().collect()
    }

    /// Whether it is what the loader has of `file`: loaded from there, or from the same file by another path.
    pub fn is_of(&self, file: &Path) -> bool {
        let file = CString::new(file.as_os_str().as_encoded_bytes());
        file.is_ok_and(|file| objects::loaded_from(&file) == Some(self.0.at.base))
    }

    /// The file it was loaded from, as the loader was told.
    pub fn file(&self) -> PathBuf {
        self.0.at.path()
    }

    /// What the object defines itself under `name`: null when it defines none, whatever the other objects
    /// of the process have.
    pub fn symbol(&self, name: &str) -> *mut c_void {
        let none = std::ptr::null_mut();
        let p = match self.is_program() {
            true => lookup_symbol(name),
            false if self.surely_lacks(name) => none,
            false => match (self.0.at.hold(), CString::new(name)) {
                (Some(held), Ok(name)) => held.symbol(&name),
                _ => none,
            },
        };
        // (the lookup goes on in the libraries that this one needs)
        if !p.is_null() && self.has(p) { p } else { none }
    }

    /// [`Object::symbol`], for whoever keeps the address and calls it later. The library stays loaded for good from now on, as
    /// one does in which stock Lean's lookup (`dlsym(RTLD_DEFAULT, …)`) has found something.
    pub fn code(&self, name: &str) -> *mut c_void {
        let p = self.symbol(name);
        let keep = || self.0.at.hold().map(objects::Held::for_good).is_some();
        match p.is_null() || self.is_program() || *self.0.stays.get_or_init(keep) {
            true => p,
            false => std::ptr::null_mut(),
        }
    }

    /// What the library's code gets by each of its names in C that `wanted` lets pass, sorted by the name, which stands there for
    /// each if that's more than one thing: by a name that it refers to, what the loader has led it to, or will at a function's first
    /// call; by any other one, what it has itself, which its own linker has bound. `None` where nothing says it: it is not loaded
    /// any more, or its file has to be asked (macOS, Windows) and can't be.
    pub fn gets(&self, wanted: impl Fn(&str) -> bool) -> Option<Vec<(String, Got)>> {
        // (a library that C code has opened by itself may look for what it calls in what it is linked with first, or alone)
        let is_opened = self.0.opened.get().is_some();
        let later = |name: &str| is_opened.then(|| dynamic_symbol(name));
        let held = self.0.at.hold()?;
        let mut gets: Vec<(String, Got)>;
        let mut own: Vec<(String, Got)>;
        if let (Some(defined), Some(bound)) = (held.defines(&self.0.at), held.bound(&self.0.at)) {
            let text = |name: CString| name.into_string().ok().filter(|name| wanted(name));
            let got = |(name, leads): (CString, objects::Leads)| {
                let name = text(name)?;
                let got = match leads {
                    objects::Leads::To(at) => Some(at as *mut c_void),
                    objects::Leads::AtFirstCall => later(&name),
                    objects::Leads::Unsaid => None,
                };
                Some((name, got))
            };
            gets = bound.into_iter().filter_map(got).collect();
            let its = |(name, at)| Some((text(name)?, Some(at as *mut c_void)));
            own = defined.into_iter().filter_map(its).collect();
        } else {
            use crate::jit::shim::{defined_symbols, undefined_symbols};
            let file = self.file();
            let calls = undefined_symbols(&file).ok()?.into_iter();
            let calls = calls.filter(|name| wanted(name));
            gets = calls.map(|name| (later(&name), name)).map(swap).collect();
            let defined = defined_symbols(&file, &wanted).ok()?.into_iter();
            let its = defined.map(|name| (Some(self.symbol(&name)), name));
            own = its.map(swap).collect();
        }
        gets.sort_unstable();
        gets.dedup();
        own.retain(|(name, _)| gets.binary_search_by(|(of, _)| of.cmp(name)).is_err());
        gets.append(&mut own);
        gets.sort_unstable();
        Some(gets)
    }

    /// Makes each name that `to` gives an address lead there, wherever the library's code calls or reads something by it
    /// ([`objects::Held::lead`]). Says whether that's done.
    ///
    /// # Safety
    /// As that one's.
    pub unsafe fn lead(&self, to: &dyn Fn(&std::ffi::CStr) -> Option<usize>) -> bool {
        // SAFETY: the caller's contract.
        let lead = |held: objects::Held| unsafe { held.lead(&self.0.at, to) };
        self.0.at.hold().is_some_and(lead)
    }

    /// slean has opened the library `file`, and the process has `new` since: it, what it is linked with, and what C code of these
    /// has opened by itself as they were loaded. What the first two call, the loader looks for among all that is loaded by then
    /// ([`Object::gets`]).
    pub fn opened(file: &Path, new: &[Object]) {
        let Some(its) = new.iter().find(|o| o.is_of(file)) else {
            return;
        };
        let all = objects::objects();
        let came = objects::came_with(&all, all.iter().position(|o| *o == its.0.at));
        for (o, _) in all.iter().zip(came).filter(|(_, came)| *came) {
            if let Some(o) = new.iter().find(|of| of.0.at == *o) {
                let _ = o.0.opened.set(());
            }
        }
        let _ = its.0.opened.set(());
    }

    /// Whether something says that it does not define `name`.
    fn surely_lacks(&self, name: &str) -> bool {
        let filter = || self.0.at.hold()?.filter(&self.0.at);
        let filter = self.0.filter.get_or_init(filter);
        filter.as_ref().is_some_and(|f| !f.lets(name.as_bytes()))
    }

    /// Whether it is the one with slean's own code.
    fn is_own(&self) -> bool {
        self.0.at.has(Object::is_own as *const () as usize)
    }

    /// Whether `p` is the object's.
    pub fn has(&self, p: *const c_void) -> bool {
        self.0.at.has(p as usize)
    }

    /// Whether this process runs the initializer `init` of this object, and not one that another has.
    pub fn runs(&self, init: &str) -> bool {
        let p = lookup_initializer(init);
        !p.is_null() && self.has(p)
    }

    /// Whether it is this process's program or slean's own library, not another one.
    pub fn is_program(&self) -> bool {
        self.0.is_program
    }
}

/// The file that the function at `p` is in.
pub fn file_of(p: *const c_void) -> Option<PathBuf> {
    let all = objects::objects();
    let of = all.iter().find(|o| o.has(p as usize));
    of.map(objects::Object::path)
}

/// spec 003 FR25: the initializer `name` of a module, by the same rule: the module `cadical` has the name
/// of CaDiCaL's initializer. None that slean's library alone has, of a module that the program isn't linked with (spec 035
/// FR33): then no code of that module is found either ([`Object::with`]).
pub fn lookup_initializer(name: &str) -> *mut c_void {
    let p = unless_only_sleans(name, lookup_symbol(name));
    match is_own(p) && is_of_no_module_here(name) && !is_revealed(name) {
        true => std::ptr::null_mut(),
        false => p,
    }
}

/// Whether slean's initializer `name` is of a module that this program isn't linked with
/// ([`slean_base::natives::note_initializers`]). (All of `Init` is part of a program that has initialized `Init` itself, and all of `Std`
/// alike: `lean_initialize` begins with both, and each of their constants has its value then, spec 035 FR50. One with a `lean_initialize`
/// of its own has what it imports.)
fn is_of_no_module_here(name: &str) -> bool {
    slean_base::natives::is_no_part_of_the_program(|| {
        let module = initialized_by(name)?.to_string();
        let is_of = |root: &&str| {
            module
                .strip_prefix(root)
                .is_some_and(|m| m.is_empty() || m.starts_with('.'))
        };
        let whole = ["Init", "Std"].into_iter().find(is_of);
        Some(whole.map_or(module.clone(), str::to_string))
    })
}

/// Loads the Lean runtime (and all of Lean's compiled code) from `libleanshared` of `toolchain`, globally, so
/// that native symbols can be found with [`lookup_symbol`]. Idempotent.
pub fn load_toolchain(toolchain: &Toolchain) -> Result<(), String> {
    if FNS.get().is_some() {
        return Ok(());
    }
    load_library(&toolchain.library("leanshared"))?;
    load_process()
}

/// spec 035 FR10: whether `path` is slean's own shared library (it exports the multi-call binary's
/// entry point, `slean_lib_main`): the toolchain's `libleanshared.so` under any of its names, which
/// a slean process never loads (it would bring a second runtime). Read once per file, from a mapping:
/// slean's own library has 170,000 dynamic symbols, and where its entry point stands among them is the
/// linker's choice.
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
    let own = slean_olean::archive::map_readonly(&real).is_some_and(|data| {
        object::File::parse(&*data).is_ok_and(|f| {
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

/// Binds the runtime functions from the running process (the runtime is linked in or was loaded
/// globally). Idempotent.
pub fn load_process() -> Result<(), String> {
    if FNS.get().is_some() {
        return Ok(());
    }
    if lookup_symbol(SMALL_OBJECT).is_null() {
        register_symbol(SMALL_OBJECT, small_object as *const () as usize);
    }
    let f = load_fns(&of_the_runtime)?;
    let _ = FNS.set(f);
    Ok(())
}

/// slean's runtime exports this function. Lean's own does from v4.35.0 on; before, `lean.h` has all of it inline.
const SMALL_OBJECT: &str = "lean_alloc_small_object_core";

/// [`SMALL_OBJECT`] on Lean's own runtime of this version, as its `lean_alloc_small_object` does it: a heartbeat, the memory, and
/// the object's size in its header. (Any of its blocks is freed alike, `mi_free`.)
unsafe extern "C-unwind" fn small_object(sz: u32) -> Obj {
    // SAFETY: the caller's contract, `lean.h`'s for this function: `sz` is that of a small object.
    unsafe {
        lean_inc_heartbeat();
        let o = lean_alloc_object(sz as usize);
        // fits: at most `LEAN_SMALL_OBJECT_CORE_MAX`
        (*o).m_cs_sz = sz as u16;
        o
    }
}

include!("../../slean-rt-core/src/lean_inline.rs");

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
        // The C library's math functions, loaded here as slean's binary links them. (The other two have them where the rest of it is.)
        #[cfg(target_os = "linux")]
        super::objects::load(c"libm.so.6", true).expect("the C library's libm");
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
            "l_LeanExport_Basic_dumpName",
            "l___private_LeanExport_Basic_0__M_run___boxed",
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
    /// can bind, while the process's own symbols are.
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
