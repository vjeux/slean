//! Building blocks for module ports that mirror Lean's compiled C (PORTING.md): persistent
//! static objects laid out like the compiled module's closed terms, exported object globals,
//! forwarding to the renamed originals, and module initializers.
//!
//! A port follows the λRC code Lean v4.36.0's compiler generated for the module (the C in
//! `lib/temp` of a stage-1 build is the reference): the same objects allocated in the same
//! order, the same `reset`/`reuse` of exclusive cells, the same borrowed and owned arguments, so
//! results, sharing and heartbeats are Lean's.

use slean_rt::lean::*;
use std::ffi::c_void;

/// A pointer in a `static` (Lean's `LEAN_EXPORT const lean_object*` globals and the fields of
/// static objects).
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Ptr(pub *const lean_object);

// SAFETY: points to a persistent (never written) object or is a boxed scalar.
unsafe impl Sync for Ptr {}

impl Ptr {
    /// `lean_box(n)`.
    pub const fn boxed(n: usize) -> Ptr {
        Ptr(((n << 1) | 1) as *const lean_object)
    }

    pub const fn to<T>(r: &'static T) -> Ptr {
        Ptr(r as *const T as *const lean_object)
    }

    pub fn get(self) -> *mut lean_object {
        self.0 as *mut lean_object
    }
}

const fn header(tag: u8, cs_sz: u16, other: u8) -> lean_object {
    lean_object {
        m_rc: 0,
        m_cs_sz: cs_sz,
        m_other: other,
        m_tag: tag,
    }
}

/// A persistent string object (`lean_string_object`): `N` bytes including the final NUL.
#[repr(C)]
pub struct Str<const N: usize> {
    header: lean_object,
    size: usize,
    capacity: usize,
    length: usize,
    data: [u8; N],
}

// SAFETY: never written.
unsafe impl<const N: usize> Sync for Str<N> {}

/// The persistent string of `s` (`b"text\0"`).
pub const fn str<const N: usize>(s: &[u8; N]) -> Str<N> {
    assert!(N > 0 && s[N - 1] == 0, "a string literal ends with NUL");
    // Code points: bytes that are not UTF-8 continuation bytes.
    let mut length = 0;
    let mut i = 0;
    while i + 1 < N {
        if s[i] & 0xC0 != 0x80 {
            length += 1;
        }
        i += 1;
    }
    Str {
        header: header(LeanString, 0, 0),
        size: N,
        capacity: N,
        length,
        data: *s,
    }
}

/// A persistent constructor object with `N` object fields and `S` scalar bytes.
#[repr(C)]
pub struct Ctor<const N: usize, const S: usize> {
    header: lean_object,
    objs: [Ptr; N],
    scalars: [u8; S],
}

// SAFETY: never written.
unsafe impl<const N: usize, const S: usize> Sync for Ctor<N, S> {}

/// The persistent constructor `tag` with fields `objs` and scalar bytes `scalars`.
pub const fn ctor<const N: usize, const S: usize>(
    tag: u8,
    objs: [Ptr; N],
    scalars: [u8; S],
) -> Ctor<N, S> {
    Ctor {
        header: header(tag, (8 + 8 * N + S) as u16, N as u8),
        objs,
        scalars,
    }
}

/// A persistent closure object with no fixed arguments (`lean_closure_object`).
#[repr(C)]
pub struct Closure {
    header: lean_object,
    fun: *const c_void,
    arity: u16,
    num_fixed: u16,
}

// SAFETY: never written.
unsafe impl Sync for Closure {}

/// The persistent closure of `fun` (a boxed entry point) taking `arity` arguments.
pub const fn closure(fun: *const c_void, arity: u16) -> Closure {
    Closure {
        header: header(LeanClosure, 24, 0),
        fun,
        arity,
        num_fixed: 0,
    }
}

/// A closed term computed on first use and then persistent (the compiled `lean_obj_once` with
/// its `lean_once_cell_t`): the same allocations, at the same first call, as Lean's.
pub struct Once {
    cell: lean_once_cell_t,
    loc: std::cell::UnsafeCell<*mut lean_object>,
}

// SAFETY: `loc` is written once, under the cell's lock, before `state` becomes 1.
unsafe impl Sync for Once {}

impl Once {
    pub const fn new() -> Once {
        Once {
            cell: lean_once_cell_t {
                state: std::sync::atomic::AtomicI32::new(0),
                lock: std::sync::atomic::AtomicI32::new(0),
            },
            loc: std::cell::UnsafeCell::new(std::ptr::null_mut()),
        }
    }

    /// `lean_obj_once(&loc, &tok, init)`.
    #[inline]
    pub fn get(&self, init: unsafe extern "C-unwind" fn() -> *mut lean_object) -> *mut lean_object {
        unsafe {
            lean_obj_once(
                self.loc.get(),
                &self.cell as *const lean_once_cell_t as *mut lean_once_cell_t,
                init,
            )
        }
    }
}

impl Default for Once {
    fn default() -> Self {
        Self::new()
    }
}

/// An exported object global that the compiled module sets in its initializer
/// (`LEAN_EXPORT lean_object* l_X;`): other modules read the pointer it holds.
#[repr(transparent)]
pub struct Global(std::cell::UnsafeCell<*mut lean_object>);

// SAFETY: written only by module initialization, before Lean code reads it.
unsafe impl Sync for Global {}

impl Global {
    pub const fn new() -> Global {
        Global(std::cell::UnsafeCell::new(std::ptr::null_mut()))
    }

    pub fn get(&self) -> *mut lean_object {
        unsafe { *self.0.get() }
    }

    /// Sets the global to `o` and marks it persistent, as the compiled initializer does.
    pub unsafe fn init(&self, o: *mut lean_object) {
        unsafe {
            *self.0.get() = o;
            lean_mark_persistent(o);
        }
    }

    /// Copies the global of the renamed original (`slean_lean_<sym>`), for a disabled port whose
    /// initializer ran the original's.
    pub unsafe fn copy_original(&self, sym: &str) {
        unsafe extern "C" {
            fn dlsym(handle: *mut c_void, symbol: *const std::ffi::c_char) -> *mut c_void;
        }
        let name = std::ffi::CString::new(format!("slean_lean_{sym}")).unwrap();
        let p = unsafe { dlsym(std::ptr::null_mut(), name.as_ptr()) } as *const *mut lean_object;
        if p.is_null() {
            eprintln!("slean: the original global {sym} (slean_lean_{sym}) is not linked");
            std::process::abort();
        }
        unsafe { *self.0.get() = *p };
    }
}

impl Default for Global {
    fn default() -> Self {
        Self::new()
    }
}

/// A persistent empty array (`lean_array_object` with no elements).
#[repr(C)]
pub struct EmptyArray {
    header: lean_object,
    size: usize,
    capacity: usize,
}

// SAFETY: never written.
unsafe impl Sync for EmptyArray {}

pub const fn empty_array() -> EmptyArray {
    EmptyArray {
        header: header(LeanArray, 24, 0),
        size: 0,
        capacity: 0,
    }
}

/// The compiled original of a ported entry point, `slean_lean_<symbol>` (resolved once per call
/// site, in an `unsafe` context): `original!(FnType, "l_...")`.
#[macro_export]
macro_rules! original {
    ($ty:ty, $sym:expr) => {{
        static F: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        $crate::lean::original_cached::<$ty>(&F, $sym)
    }};
}

/// [`original!`]'s lookup: `cell` caches the address of `slean_lean_<sym>`.
///
/// # Safety
/// `F` is the `extern "C"` function pointer type of the symbol.
pub unsafe fn original_cached<F: Copy>(cell: &std::sync::OnceLock<usize>, sym: &str) -> F {
    assert_eq!(size_of::<F>(), size_of::<usize>());
    let p = *cell.get_or_init(|| {
        let f: F = unsafe { slean_leanobj::port::original::<F>(sym) };
        unsafe { std::mem::transmute_copy::<F, usize>(&f) }
    });
    unsafe { std::mem::transmute_copy::<usize, F>(&p) }
}

/// Runs initializers in order, stopping at the first error (Lean's `res` chain).
pub unsafe fn run_inits(steps: &[&dyn Fn() -> *mut lean_object]) -> *mut lean_object {
    for step in steps {
        let res = step();
        if unsafe { lean_io_result_is_error(res) } {
            return res;
        }
        unsafe { lean_dec_ref(res) };
    }
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

/// `lean_io_result_mk_ok(lean_box(0))`.
pub fn io_ok_unit() -> *mut lean_object {
    unsafe { lean_io_result_mk_ok(lean_box(0)) }
}

static CHECK_CALLS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn digest(words: &[u64]) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for w in words {
        h = (h ^ w).wrapping_mul(0x0100_0000_01b3);
    }
    format!("{} words, digest {h:016x}", words.len())
}

/// An entry point returning an object, under `SLEAN_RUST_CHECK`: the port runs first, then the
/// original, each on a fresh reference to the `owned` arguments (the caller's are released after
/// both); results are compared by structure and sharing (slean-leanobj's `crosscheck_m`) and
/// heartbeats; mismatches are logged; the original's result and heartbeats are kept. Without
/// checking, the port runs alone on the caller's references.
pub fn object(
    module: &str,
    function: &str,
    owned: &[*mut lean_object],
    port: impl FnOnce() -> *mut lean_object,
    lean: impl FnOnce() -> *mut lean_object,
) -> *mut lean_object {
    use slean_leanobj::abi::{heartbeats, set_heartbeats};
    if !slean_leanobj::port::checked(module) {
        return port();
    }
    let call = CHECK_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    unsafe {
        let h0 = heartbeats();
        owned.iter().for_each(|&o| lean_inc(o));
        let r = port();
        let h1 = heartbeats();
        let words_port = slean_leanobj::crosscheck_m::serialize_value(r);
        lean_dec(r);
        let h2 = heartbeats();
        owned.iter().for_each(|&o| lean_inc(o));
        let l = lean();
        let h3 = heartbeats();
        let words_lean = slean_leanobj::crosscheck_m::serialize_value(l);
        owned.iter().for_each(|&o| lean_dec(o));
        if words_lean != words_port {
            slean_leanobj::port::log_mismatch(
                module,
                function,
                call,
                &digest(&words_lean),
                &digest(&words_port),
            );
        }
        if h3 - h2 != h1 - h0 && slean_leanobj::port::compares_heartbeats(module) {
            slean_leanobj::port::log_mismatch(
                module,
                function,
                call,
                &format!("{} heartbeats", h3 - h2),
                &format!("{} heartbeats", h1 - h0),
            );
        }
        set_heartbeats(h0 + (h3 - h2));
        l
    }
}

/// [`object`] for entry points returning a scalar (results compared by value).
pub fn scalar<T: PartialEq + std::fmt::Debug>(
    module: &str,
    function: &str,
    owned: &[*mut lean_object],
    port: impl FnOnce() -> T,
    lean: impl FnOnce() -> T,
) -> T {
    use slean_leanobj::abi::{heartbeats, set_heartbeats};
    if !slean_leanobj::port::checked(module) {
        return port();
    }
    let call = CHECK_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    unsafe {
        let h0 = heartbeats();
        owned.iter().for_each(|&o| lean_inc(o));
        let r = port();
        let h1 = heartbeats();
        owned.iter().for_each(|&o| lean_inc(o));
        let l = lean();
        let h2 = heartbeats();
        owned.iter().for_each(|&o| lean_dec(o));
        if l != r {
            slean_leanobj::port::log_mismatch(
                module,
                function,
                call,
                &format!("{l:?}"),
                &format!("{r:?}"),
            );
        }
        if h2 - h1 != h1 - h0 && slean_leanobj::port::compares_heartbeats(module) {
            slean_leanobj::port::log_mismatch(
                module,
                function,
                call,
                &format!("{} heartbeats", h2 - h1),
                &format!("{} heartbeats", h1 - h0),
            );
        }
        set_heartbeats(h0 + (h2 - h1));
        l
    }
}

/// The three initializers of a compiled module (`runtime_initialize_*`, `meta_initialize_*`,
/// `initialize_*`) run once each.
pub struct InitFlags {
    pub runtime: std::sync::atomic::AtomicBool,
    pub meta: std::sync::atomic::AtomicBool,
    pub all: std::sync::atomic::AtomicBool,
}

impl InitFlags {
    pub const fn new() -> InitFlags {
        InitFlags {
            runtime: std::sync::atomic::AtomicBool::new(false),
            meta: std::sync::atomic::AtomicBool::new(false),
            all: std::sync::atomic::AtomicBool::new(false),
        }
    }
}

impl Default for InitFlags {
    fn default() -> Self {
        Self::new()
    }
}

/// Sets `flag` and returns whether it was already set (the compiled `_G_*initialized` test).
pub fn once(flag: &std::sync::atomic::AtomicBool) -> bool {
    flag.swap(true, std::sync::atomic::Ordering::Relaxed)
}

pub type FnInit = unsafe extern "C" fn(u8) -> *mut lean_object;
pub type Fn1 = unsafe extern "C" fn(*mut lean_object) -> *mut lean_object;
pub type Fn2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
pub type Fn3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;
pub type Fn4 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
pub type Fn5 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;
pub type Fn6 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;

#[cfg(test)]
mod tests {
    use super::*;

    static S: Str<6> = str(b"h\xc3\xa9ll\0");
    static C: Ctor<1, 1> = ctor(6, [Ptr::boxed(0)], [0]);

    #[test]
    fn layouts() {
        assert_eq!(S.size, 6);
        assert_eq!(S.length, 4);
        assert_eq!(size_of::<Closure>(), 24);
        assert_eq!(size_of::<Ctor<2, 0>>(), 24);
        // `sizeof(lean_ctor_object) + sizeof(void*)*1 + 1`, as the compiled C writes it.
        assert_eq!(C.header.m_cs_sz, 17);
        assert_eq!(C.header.m_other, 1);
    }
}
