//! Persistent Lean objects in static memory (reference count 0), laid out like the closed terms
//! Lean's compiler emits as `static const lean_*_object` values, and the once-initialized closed
//! terms (`lean_obj_once`). Ports use them where the compiled module has a static object, so
//! they allocate exactly as the module does.

use slean_rt::lean::*;
use std::cell::UnsafeCell;
use std::ffi::c_void;
use std::sync::atomic::{AtomicI32, Ordering};

/// A pointer in a `static`, for Lean's `LEAN_EXPORT const lean_object*` globals and the
/// object fields of static objects.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct SyncPtr(pub *const lean_object);

// SAFETY: points to a persistent object or is a scalar.
unsafe impl Sync for SyncPtr {}

impl SyncPtr {
    /// A pointer to the static object `x`.
    pub const fn of<T>(x: &'static T) -> Self {
        SyncPtr(x as *const T as *const lean_object)
    }

    /// The boxed scalar `n` (`lean_box`).
    pub const fn boxed(n: usize) -> Self {
        SyncPtr(((n << 1) | 1) as *const lean_object)
    }

    pub fn get(self) -> *mut lean_object {
        self.0 as *mut lean_object
    }
}

const fn header(cs_sz: usize, other: u8, tag: u8) -> lean_object {
    lean_object {
        m_rc: 0,
        m_cs_sz: cs_sz as u16,
        m_other: other,
        m_tag: tag,
    }
}

/// A static `String`: `N` bytes including the terminating NUL.
#[repr(C)]
pub struct StaticString<const N: usize> {
    header: lean_object,
    size: usize,
    capacity: usize,
    length: usize,
    data: [u8; N],
}

impl<const N: usize> StaticString<N> {
    /// `bytes` is the UTF-8 text without its NUL.
    pub const fn new(bytes: &[u8]) -> Self {
        assert!(bytes.len() + 1 == N);
        let mut data = [0u8; N];
        let mut length = 0;
        let mut i = 0;
        while i < bytes.len() {
            data[i] = bytes[i];
            if bytes[i] & 0xc0 != 0x80 {
                length += 1;
            }
            i += 1;
        }
        StaticString {
            header: header(0, 0, LeanString as u8),
            size: N,
            capacity: N,
            length,
            data,
        }
    }

    pub fn get(&'static self) -> *mut lean_object {
        self as *const Self as *mut lean_object
    }
}

/// A static `String` object for a literal: `static_string!("text")` is a
/// [`StaticString`] value.
#[macro_export]
macro_rules! static_string {
    ($s:expr) => {
        $crate::statics::StaticString::<{ $s.len() + 1 }>::new($s.as_bytes())
    };
}

/// A static closure with no fixed arguments.
#[repr(C)]
pub struct StaticClosure<const N: usize = 0> {
    header: lean_object,
    fun: *const c_void,
    arity: u16,
    num_fixed: u16,
    fixed: [SyncPtr; N],
}

// SAFETY: never written.
unsafe impl<const N: usize> Sync for StaticClosure<N> {}

impl StaticClosure<0> {
    pub const fn new(fun: *const c_void, arity: u16) -> Self {
        StaticClosure::with_fixed(fun, arity, [])
    }
}

impl<const N: usize> StaticClosure<N> {
    /// A closure of `fun` (arity `arity`) with the first `N` arguments fixed.
    pub const fn with_fixed(fun: *const c_void, arity: u16, fixed: [SyncPtr; N]) -> Self {
        StaticClosure {
            header: header(
                size_of::<lean_closure_object>() + size_of::<*const lean_object>() * N,
                0,
                LeanClosure as u8,
            ),
            fun,
            arity,
            num_fixed: N as u16,
            fixed,
        }
    }

    pub fn get(&'static self) -> *mut lean_object {
        self as *const Self as *mut lean_object
    }
}

/// A static array of `N` objects.
#[repr(C)]
pub struct StaticArray<const N: usize> {
    header: lean_object,
    size: usize,
    capacity: usize,
    data: [SyncPtr; N],
}

impl<const N: usize> StaticArray<N> {
    pub const fn new(data: [SyncPtr; N]) -> Self {
        StaticArray {
            header: header(
                size_of::<lean_array_object>() + size_of::<*const lean_object>() * N,
                0,
                LeanArray as u8,
            ),
            size: N,
            capacity: N,
            data,
        }
    }

    pub fn get(&'static self) -> *mut lean_object {
        self as *const Self as *mut lean_object
    }
}

/// A static constructor object with `N` object fields and `S` bytes of scalars.
#[repr(C)]
pub struct StaticCtor<const N: usize, const S: usize> {
    header: lean_object,
    objs: [SyncPtr; N],
    scalars: [u8; S],
}

impl<const N: usize, const S: usize> StaticCtor<N, S> {
    pub const fn new(tag: u8, objs: [SyncPtr; N], scalars: [u8; S]) -> Self {
        StaticCtor {
            header: header(
                size_of::<lean_object>() + size_of::<*const lean_object>() * N + S,
                N as u8,
                tag,
            ),
            objs,
            scalars,
        }
    }

    pub fn get(&'static self) -> *mut lean_object {
        self as *const Self as *mut lean_object
    }
}

/// A closed term computed on first use and then persistent (`lean_obj_once`).
pub struct ObjOnce {
    cell: UnsafeCell<lean_once_cell_t>,
    value: UnsafeCell<*mut lean_object>,
    /// The original's cell for the same closed term, when [`ObjOnce::adopt`] made this one
    /// use it (checked ports: one identity for both implementations).
    alias: UnsafeCell<Option<OnceAlias>>,
}

/// A compiled module's `lean_obj_once` closed term: its value, its once cell, its `_init_`.
#[derive(Clone, Copy)]
struct OnceAlias {
    value: *mut *mut lean_object,
    cell: *mut lean_once_cell_t,
    init: unsafe extern "C-unwind" fn() -> *mut lean_object,
}

// SAFETY: `lean_obj_once_cold` serializes the initialization; the value is persistent.
unsafe impl Sync for ObjOnce {}

impl ObjOnce {
    pub const fn new() -> Self {
        ObjOnce {
            cell: UnsafeCell::new(lean_once_cell_t {
                state: AtomicI32::new(0),
                lock: AtomicI32::new(0),
            }),
            value: UnsafeCell::new(std::ptr::null_mut()),
            alias: UnsafeCell::new(None),
        }
    }

    /// Makes [`ObjOnce::get`] return the compiled original's value of the same closed term
    /// (computed by the original's `_init_` on first use): `value`, `cell` and `init` are the
    /// addresses of its `<closed>`, `<closed>_once` and `_init_<closed>`.
    ///
    /// # Safety
    /// Called during module initialization, before any `get`; the addresses are the original's.
    pub unsafe fn adopt(&'static self, value: *mut c_void, cell: *mut c_void, init: *mut c_void) {
        unsafe {
            *self.alias.get() = Some(OnceAlias {
                value: value as *mut *mut lean_object,
                cell: cell as *mut lean_once_cell_t,
                init: std::mem::transmute::<
                    *mut c_void,
                    unsafe extern "C-unwind" fn() -> *mut lean_object,
                >(init),
            });
        }
    }

    pub fn get(
        &'static self,
        init: unsafe extern "C-unwind" fn() -> *mut lean_object,
    ) -> *mut lean_object {
        // SAFETY: as `lean_obj_once`.
        unsafe {
            if let Some(a) = *self.alias.get() {
                if (*a.cell).state.load(Ordering::Acquire) == 1 {
                    return *a.value;
                }
                return lean_obj_once_cold(a.value, a.cell, a.init);
            }
            if (*self.cell.get()).state.load(Ordering::Acquire) == 1 {
                return *self.value.get();
            }
            lean_obj_once_cold(self.value.get(), self.cell.get(), init)
        }
    }
}

impl Default for ObjOnce {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> StaticString<N> {
    /// A string of fewer than `N - 1` bytes in a slot of `N` (its size and capacity are its own;
    /// the rest of the slot is padding Lean never reads).
    pub const fn padded(bytes: &[u8]) -> Self {
        assert!(bytes.len() < N);
        let mut data = [0u8; N];
        let mut length = 0;
        let mut i = 0;
        while i < bytes.len() {
            data[i] = bytes[i];
            if bytes[i] & 0xc0 != 0x80 {
                length += 1;
            }
            i += 1;
        }
        StaticString {
            header: header(0, 0, LeanString as u8),
            size: bytes.len() + 1,
            capacity: bytes.len() + 1,
            length,
            data,
        }
    }
}

/// MurmurHash64A, Lean's `String.hash` (seed 11), at compile time.
pub const fn string_hash(data: &[u8]) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    const R: u32 = 47;
    let len = data.len();
    let mut h = 11u64 ^ (len as u64).wrapping_mul(M);
    let mut i = 0;
    while i + 8 <= len {
        let mut k = 0u64;
        let mut j = 0;
        while j < 8 {
            k |= (data[i + j] as u64) << (8 * j);
            j += 1;
        }
        k = k.wrapping_mul(M);
        k ^= k >> R;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
        i += 8;
    }
    let rest = len - i;
    if rest > 0 {
        let mut j = rest;
        while j > 0 {
            j -= 1;
            h ^= (data[i + j] as u64) << (8 * j);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(M);
    h ^= h >> R;
    h
}

/// Lean's `mixHash` (`lean_uint64_mix_hash`), at compile time.
pub const fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

/// The components of a dotted name (`a.b.0.c`: a numeric component is a `Name.num`).
const fn name_parts(s: &str) -> usize {
    let b = s.as_bytes();
    let mut n = 1;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'.' {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The longest component of a dotted name, plus its NUL.
pub const fn name_slot(s: &str) -> usize {
    let b = s.as_bytes();
    let (mut best, mut cur, mut i) = (0, 0, 0);
    while i < b.len() {
        if b[i] == b'.' {
            cur = 0;
        } else {
            cur += 1;
            if cur > best {
                best = cur;
            }
        }
        i += 1;
    }
    best + 1
}

/// The number of components of a dotted name.
pub const fn name_len(s: &str) -> usize {
    name_parts(s)
}

/// A static `Name` (a chain of `Name.str` / `Name.num` objects with their cached hashes, as
/// the compiler's closed terms): `static_name!(X = "Lean.Meta.foo")`, then `X.get()`. A
/// numeric component (`_private.Lean.M.0.Lean.f`) is a `Name.num`.
#[repr(C)]
pub struct StaticName<const K: usize, const L: usize> {
    strings: [StaticString<L>; K],
    names: [StaticCtor<2, 8>; K],
}

impl<const K: usize, const L: usize> StaticName<K, L> {
    /// `this` is the static being defined (its components point at each other).
    pub const fn new(this: &'static Self, dotted: &str) -> Self {
        let b = dotted.as_bytes();
        let mut strings = [const { StaticString::<L>::padded(b"") }; K];
        let mut names =
            [const { StaticCtor::<2, 8>::new(0, [SyncPtr::boxed(0), SyncPtr::boxed(0)], [0; 8]) };
                K];
        let mut hash = 1723u64;
        let (mut k, mut start, mut i) = (0, 0, 0);
        while i <= b.len() {
            if i == b.len() || b[i] == b'.' {
                let part = b.split_at(start).1.split_at(i - start).0;
                let mut numeric = !part.is_empty();
                let mut value = 0u64;
                let mut j = 0;
                while j < part.len() {
                    if part[j] < b'0' || part[j] > b'9' {
                        numeric = false;
                    } else {
                        value = value * 10 + (part[j] - b'0') as u64;
                    }
                    j += 1;
                }
                let prefix = if k == 0 {
                    SyncPtr::boxed(0)
                } else {
                    SyncPtr::of(&this.names[k - 1])
                };
                if numeric {
                    hash = mix_hash(hash, value);
                    names[k] = StaticCtor::new(
                        2,
                        [prefix, SyncPtr::boxed(value as usize)],
                        hash.to_le_bytes(),
                    );
                } else {
                    strings[k] = StaticString::padded(part);
                    hash = mix_hash(hash, string_hash(part));
                    names[k] = StaticCtor::new(
                        1,
                        [prefix, SyncPtr::of(&this.strings[k])],
                        hash.to_le_bytes(),
                    );
                }
                k += 1;
                start = i + 1;
            }
            i += 1;
        }
        StaticName { strings, names }
    }

    pub fn get(&'static self) -> *mut lean_object {
        self.names[K - 1].get()
    }

    /// The object as a `SyncPtr`, for other statics and aliased globals.
    pub const fn ptr(&'static self) -> SyncPtr {
        SyncPtr::of(&self.names[K - 1])
    }
}

/// A static `Name` (`Name.str` nodes with their cached hashes), as the compiler lays out a closed
/// name, in one of two forms:
/// - `static_name!(X = "Lean.Meta.foo")`: the whole chain in one [`StaticName`] static, hashes
///   computed at compile time (a numeric component is a `Name.num`); `X.get()`.
/// - `static_name!(m; S0, H0; S1, H1; ...)` (one to six components) defines a module `m` whose
///   `pub static N` is the name. `Si` is a [`StaticString`] static and `Hi` the hash of the name
///   up to that component (the compiled node's 8 scalar bytes). The prefix nodes belong to this
///   name alone, as each compiled closed term has its own.
#[macro_export]
macro_rules! static_name {
    ($vis:vis $name:ident = $s:expr) => {
        $vis static $name: $crate::statics::StaticName<{ $crate::statics::name_len($s) }, { $crate::statics::name_slot($s) }> =
            $crate::statics::StaticName::new(&$name, $s);
    };
    ($m:ident; $($s:expr, $h:expr);+ $(;)?) => {
        #[allow(unused)]
        pub mod $m {
            use super::*;
            $crate::static_name!(@nodes [$crate::statics::SyncPtr::boxed(0)] [N0 N1 N2 N3 N4]; $($s, $h);+);
        }
    };
    (@nodes [$prev:expr] [$n:ident $($pool:ident)*]; $s:expr, $h:expr $(; $rs:expr, $rh:expr)+) => {
        static $n: $crate::statics::StaticCtor<2, 8> = $crate::static_name!(@node $prev, $s, $h);
        $crate::static_name!(@nodes [$crate::statics::SyncPtr::of(&$n)] [$($pool)*]; $($rs, $rh);+);
    };
    (@nodes [$prev:expr] [$($pool:ident)*]; $s:expr, $h:expr) => {
        pub static N: $crate::statics::StaticCtor<2, 8> = $crate::static_name!(@node $prev, $s, $h);
    };
    (@node $prev:expr, $s:expr, $h:expr) => {
        $crate::statics::StaticCtor::<2, 8>::new(1, [$prev, $crate::statics::SyncPtr::of(&$s)], $h)
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    static A: StaticString<2> = crate::static_string!("a");
    static B: StaticString<2> = crate::static_string!("b");
    crate::static_name!(ab; A, [1, 0, 0, 0, 0, 0, 0, 0]; B, [2, 0, 0, 0, 0, 0, 0, 0]);

    #[test]
    fn static_name_nodes() {
        let n = ab::N.get();
        // SAFETY: a static Lean object, valid for the process, read through the C ABI.
        unsafe {
            assert_eq!(lean_ptr_tag(n), 1);
            assert_eq!(lean_ctor_num_objs(n), 2);
            assert_eq!(lean_ctor_get(n, 1), B.get());
            assert_eq!(lean_ctor_get_uint64(n, 16), 2);
            let p = lean_ctor_get(n, 0);
            assert_eq!(lean_ctor_get(p, 1), A.get());
            assert_eq!(lean_ctor_get_uint64(p, 16), 1);
            assert_eq!(lean_ctor_get(p, 0), lean_box(0));
        }
    }
}

#[cfg(test)]
mod name_tests {
    use super::*;

    crate::static_name!(LEAN = "Lean");
    crate::static_name!(PRIVATE = "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt");

    #[test]
    fn hashes_match_lean() {
        // From the compiled closed terms of Lean v4.36.0 (`LEAN_SCALAR_PTR_LITERAL`).
        assert_eq!(
            mix_hash(1723, string_hash(b"Lean")),
            u64::from_le_bytes([70, 193, 83, 126, 233, 67, 208, 165])
        );
        let mut h = mix_hash(1723, string_hash(b"_private"));
        assert_eq!(h, u64::from_le_bytes([103, 214, 75, 80, 34, 198, 193, 153]));
        h = mix_hash(h, string_hash(b"Lean"));
        h = mix_hash(h, string_hash(b"OriginalConstKind"));
        assert_eq!(h, u64::from_le_bytes([38, 35, 30, 26, 3, 124, 68, 19]));
        h = mix_hash(h, 0);
        assert_eq!(h, u64::from_le_bytes([47, 229, 144, 138, 87, 216, 24, 80]));
        h = mix_hash(h, string_hash(b"Lean"));
        h = mix_hash(h, string_hash(b"privateConstKindsExt"));
        assert_eq!(h, u64::from_le_bytes([114, 164, 33, 147, 211, 59, 75, 212]));
    }

    #[test]
    fn static_names_are_chains() {
        // SAFETY: a static Lean object, valid for the process, read through the C ABI.
        unsafe {
            let n = PRIVATE.get();
            // `.str (.str (.num ..) "Lean") "privateConstKindsExt"`.
            assert_eq!(lean_ptr_tag(n), 1);
            assert_eq!(
                (*(n as *const StaticCtor<2, 8>)).scalars,
                [114, 164, 33, 147, 211, 59, 75, 212]
            );
            let num = lean_ctor_get(lean_ctor_get(n, 0), 0);
            assert_eq!(lean_ptr_tag(num), 2);
            assert_eq!(lean_ctor_get(num, 1), lean_box(0));
            let l = LEAN.get();
            assert_eq!(lean_ctor_get(l, 0), lean_box(0));
            assert_eq!(lean_string_size(lean_ctor_get(l, 1)), 5);
        }
    }
}
