//! The doors of the tier-2 FFI glue: raw-pointer conversions that only the glue macros
//! (`export!`, `import!`, `global!`, `trampoline!`, written with IR) use. Ports never call
//! these: they are `unsafe`, and tier-3 crates forbid `unsafe` code.

use crate::obj::{Obj, Value};

/// Takes ownership of one reference to `p` as a `T`.
///
/// # Safety
/// `p` is a valid Lean object or boxed scalar whose reference the caller gives up.
#[doc(hidden)]
pub unsafe fn from_raw<T: Value>(p: *mut lean_object) -> T {
    // SAFETY: the caller's contract.
    T::from_obj(unsafe { Obj::from_raw(p) })
}

/// A borrowed `p` as `&T` for the duration of the borrow of `slot`.
///
/// # Safety
/// `*slot` is a valid Lean object or boxed scalar that stays alive while the result is used.
#[doc(hidden)]
pub unsafe fn borrow<T: Value>(slot: &*mut lean_object) -> &T {
    // SAFETY: `Obj` is `repr(transparent)` over the pointer; the caller keeps it alive.
    T::cast_ref(unsafe { &*(slot as *const *mut lean_object as *const Obj) })
}

/// Gives up ownership of `v`'s reference, as a raw pointer for C.
#[doc(hidden)]
pub fn into_raw<T: Value>(v: T) -> *mut lean_object {
    v.into_obj().into_raw()
}

/// The raw pointer of a borrowed value, for passing it borrowed to C.
#[doc(hidden)]
pub fn as_raw<T: Value>(v: &T) -> *mut lean_object {
    v.as_obj().as_raw()
}

pub use slean_rt::lean::lean_object;

/// How an argument crosses the C ABI of compiled Lean (for the glue macros): an owned handle as
/// its pointer (ownership passed), a borrowed one (`&T`, `@&` in the IR) as its pointer, unboxed
/// scalars as themselves (`bool` as `u8`, `char` as `u32`).
#[doc(hidden)]
pub trait Arg {
    type C;
    fn arg(self) -> Self::C;
}

/// How a result comes back from compiled Lean: an owned handle from its pointer, scalars as
/// themselves.
#[doc(hidden)]
pub trait Ret {
    type C;
    /// # Safety
    /// `c` is a value of this type as compiled Lean returns it (an owned reference for objects).
    unsafe fn ret(c: Self::C) -> Self;
}

// Per handle type (blanket impls over `Value` would overlap with `&T`).
macro_rules! handle_abi {
    ($($t:ty $(, $g:ident: $b:path)?);*) => {$(
        impl$(<$g: $b>)? Arg for $t {
            type C = *mut lean_object;
            fn arg(self) -> *mut lean_object {
                Value::into_obj(self).into_raw()
            }
        }
        impl$(<$g: $b>)? Arg for &$t {
            type C = *mut lean_object;
            fn arg(self) -> *mut lean_object {
                Value::as_obj(self).as_raw()
            }
        }
        impl$(<$g: $b>)? Ret for $t {
            type C = *mut lean_object;
            unsafe fn ret(c: *mut lean_object) -> Self {
                // SAFETY: the caller's contract (an owned reference).
                <$t as Value>::from_obj(unsafe { Obj::from_raw(c) })
            }
        }
    )*};
}
handle_abi!(Obj; crate::LString; crate::Nat; crate::Int; crate::Lean<K>, K: crate::Kind; crate::LArray<T>, T: Value);

macro_rules! scalar_abi {
    ($($t:ty),*) => {$(
        impl Arg for $t {
            type C = $t;
            fn arg(self) -> $t { self }
        }
        impl Ret for $t {
            type C = $t;
            unsafe fn ret(c: $t) -> $t { c }
        }
    )*};
}
scalar_abi!(u8, u16, u32, u64, usize, f32, f64);

impl Arg for bool {
    type C = u8;
    fn arg(self) -> u8 {
        self as u8
    }
}
impl Ret for bool {
    type C = u8;
    unsafe fn ret(c: u8) -> bool {
        c != 0
    }
}
impl Arg for char {
    type C = u32;
    fn arg(self) -> u32 {
        self as u32
    }
}
impl Ret for char {
    type C = u32;
    unsafe fn ret(c: u32) -> char {
        char::from_u32(c).unwrap_or('\0')
    }
}

/// Calls into compiled Lean (tier-2 glue, SAFETY.md; syntax by IR). Each item gives a compiled
/// declaration's C symbol and its IR signature in Rust types: owned handles by value, borrowed
/// ones (`@&`) by `&T`, unboxed scalars by value; the expansion is the C declaration and a safe
/// wrapper. Generated from the IR, never written by hand.
///
/// ```ignore
/// lean_obj::import! {
///     /// `Lean.Expr.app._override`
///     pub fn expr_app(f: Expr, a: Expr) -> Expr = "l_Lean_Expr_app___override";
/// }
/// ```
#[macro_export]
macro_rules! import {
    ($( $(#[$m:meta])* pub fn $name:ident($($arg:ident: $t:ty),* $(,)?) -> $ret:ty = $sym:literal; )*) => {$(
        $(#[$m])*
        pub fn $name($($arg: $t),*) -> $ret {
            unsafe extern "C" {
                #[link_name = $sym]
                fn raw($($arg: <$t as $crate::ffi::Arg>::C),*) -> <$ret as $crate::ffi::Ret>::C;
            }
            // SAFETY: the declaration is the compiled function's C signature, generated from its
            // IR (owned arguments passed owned, borrowed ones borrowed, the result owned).
            unsafe { <$ret as $crate::ffi::Ret>::ret(raw($(<$t as $crate::ffi::Arg>::arg($arg)),*)) }
        }
    )*};
}

/// A global of compiled Lean read through [`global!`]: the persistent object its module's
/// initializer stored.
pub struct Global<T: Value> {
    read: fn() -> *mut lean_object,
    _t: std::marker::PhantomData<fn() -> T>,
}

impl<T: Value> Global<T> {
    #[doc(hidden)]
    pub const fn new(read: fn() -> *mut lean_object) -> Self {
        Global {
            read,
            _t: std::marker::PhantomData,
        }
    }

    /// The value; panics when the module's initializer has not run yet.
    pub fn get(&'static self) -> &'static T {
        let p = (self.read)();
        assert!(
            !p.is_null(),
            "a Lean global is read before its module's initializer ran"
        );
        let slot: &'static *mut lean_object = Box::leak(Box::new(p));
        // SAFETY: the global holds a persistent object (set by its module's initializer, never
        // replaced or freed), so a borrow of it lives forever; the slot is leaked once per read.
        unsafe { borrow::<T>(slot) }
    }
}

/// Globals that compiled Lean's initializers set (tier-2 glue; syntax by IR): each item is a
/// [`Global`] reading the `lean_object*` variable of the given symbol.
///
/// ```ignore
/// lean_obj::global! {
///     pub static INTERRUPT_EXCEPTION_ID: InternalExceptionId = "l_Lean_interruptExceptionId";
/// }
/// ```
#[macro_export]
macro_rules! global {
    ($( $(#[$m:meta])* pub static $name:ident: $t:ty = $sym:literal; )*) => {$(
        $(#[$m])*
        pub static $name: $crate::ffi::Global<$t> = $crate::ffi::Global::new(|| {
            unsafe extern "C" {
                #[link_name = $sym]
                static VAR: *mut $crate::ffi::lean_object;
            }
            // SAFETY: reading the pointer-sized global compiled Lean defines.
            unsafe { VAR }
        });
    )*};
}
