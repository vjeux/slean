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

/// A reference of its own to what a borrowed `p` is.
///
/// # Safety
/// As [`borrow`]'s.
#[doc(hidden)]
pub unsafe fn kept<T: Value>(slot: &*mut lean_object) -> T {
    // SAFETY: the caller's contract.
    unsafe { borrow::<T>(slot) }.clone()
}

/// What the variable of a constant in C holds: an object's address or a number.
#[doc(hidden)]
pub trait InAVariable: Copy {
    /// [`sets`].
    ///
    /// # Safety
    /// As there.
    unsafe fn sets(at: *mut Self, value: Self);
}

macro_rules! in_a_variable {
    ($($t:ty: $atomic:ident, $bits:expr;)*) => {$(
        impl InAVariable for $t {
            unsafe fn sets(at: *mut $t, value: $t) {
                use std::sync::atomic::{$atomic, Ordering};
                // SAFETY: the caller's contract: such a variable, which has the atomic's size and place.
                unsafe { $atomic::from_ptr(at.cast()) }.store($bits(value), Ordering::Release)
            }
        }
    )*};
}
in_a_variable! {
    *mut lean_object: AtomicPtr, core::convert::identity;
    u8: AtomicU8, core::convert::identity;
    u16: AtomicU16, core::convert::identity;
    u32: AtomicU32, core::convert::identity;
    u64: AtomicU64, core::convert::identity;
    usize: AtomicUsize, core::convert::identity;
    f32: AtomicU32, f32::to_bits;
    f64: AtomicU64, f64::to_bits;
}

/// spec 002 FR5: sets the variable that a constant has in C. Another thread may read it at this moment (by an atomic of its size, with `Acquire`): a library that's loaded while others work initializes
/// its modules beside them. Whoever finds the value there finds all that it leads to.
///
/// # Safety
/// `at` is a constant's variable, which lives as long as the process and is only written by this.
#[doc(hidden)]
pub unsafe fn sets<T: InAVariable>(at: *mut T, value: T) {
    // SAFETY: the caller's contract.
    unsafe { T::sets(at, value) }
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

/// An object argument's or result's C type in the glue `#[lean_export]` and `export!` generate
/// (spec 016): one short path per parameter instead of `*mut ::slean_rt::lean::lean_object`.
#[doc(hidden)]
pub type O = *mut lean_object;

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
            #[inline]
            fn arg(self) -> *mut lean_object {
                Value::into_obj(self).into_raw()
            }
        }
        impl$(<$g: $b>)? Arg for &$t {
            type C = *mut lean_object;
            #[inline]
            fn arg(self) -> *mut lean_object {
                Value::as_obj(self).as_raw()
            }
        }
        impl$(<$g: $b>)? Ret for $t {
            type C = *mut lean_object;
            #[inline]
            unsafe fn ret(c: *mut lean_object) -> Self {
                // SAFETY: the caller's contract (an owned reference).
                <$t as Value>::from_obj(unsafe { Obj::from_raw(c) })
            }
        }
    )*};
}
handle_abi!(Obj; crate::LString; crate::Nat; crate::Int; crate::Lean<K>, K: crate::Kind; crate::LArray<T>, T: Value; crate::LTask<T>, T: Value; crate::LScalarArray<E>, E: crate::sarray::ScalarElem);

macro_rules! scalar_abi {
    ($($t:ty),*) => {$(
        impl Arg for $t {
            type C = $t;
            #[inline]
            fn arg(self) -> $t { self }
        }
        impl Ret for $t {
            type C = $t;
            #[inline]
            unsafe fn ret(c: $t) -> $t { c }
        }
    )*};
}
scalar_abi!(u8, u16, u32, u64, usize, f32, f64);

impl Arg for bool {
    type C = u8;
    #[inline]
    fn arg(self) -> u8 {
        self as u8
    }
}
impl Ret for bool {
    type C = u8;
    #[inline]
    unsafe fn ret(c: u8) -> bool {
        c != 0
    }
}
impl Arg for char {
    type C = u32;
    #[inline]
    fn arg(self) -> u32 {
        self as u32
    }
}
impl Ret for char {
    type C = u32;
    #[inline]
    unsafe fn ret(c: u32) -> char {
        char::from_u32(c).unwrap_or('\0')
    }
}

/// `box(0)`: an erased argument of a call into compiled Lean.
#[doc(hidden)]
#[inline]
pub fn erased() -> *mut lean_object {
    Obj::boxed(0).into_raw()
}

/// How a value comes out of a boxed position (an `EST.Out`'s field): an object as itself, a
/// scalar unboxed (`lean_box` or, for 64-bit and floating-point values, a boxed constructor).
#[doc(hidden)]
pub trait FromBoxed: Sized {
    fn from_boxed(o: Obj) -> Self;
}

impl<T: Value> FromBoxed for T {
    fn from_boxed(o: Obj) -> T {
        T::from_obj(o)
    }
}

macro_rules! small_boxed {
    ($($t:ty),*) => {$(
        impl FromBoxed for $t {
            fn from_boxed(o: Obj) -> $t {
                o.unbox().expect("a boxed scalar") as $t
            }
        }
    )*};
}
small_boxed!(u8, u16, u32);

impl FromBoxed for bool {
    fn from_boxed(o: Obj) -> bool {
        o.unbox().expect("a boxed Bool") != 0
    }
}

impl FromBoxed for u64 {
    fn from_boxed(o: Obj) -> u64 {
        o.ctor().expect("a boxed UInt64").u64(0)
    }
}

impl FromBoxed for usize {
    fn from_boxed(o: Obj) -> usize {
        match o.unbox() {
            Some(n) => n,
            None => o.ctor().expect("a boxed USize").usize(0),
        }
    }
}

impl FromBoxed for f64 {
    fn from_boxed(o: Obj) -> f64 {
        o.ctor().expect("a boxed Float").f64(0)
    }
}

impl FromBoxed for f32 {
    fn from_boxed(o: Obj) -> f32 {
        o.ctor().expect("a boxed Float32").f32(0)
    }
}

/// How a value goes into a boxed position (a `___boxed` result, an `EST.Out`'s field), the reverse
/// of [`FromBoxed`]: an object as itself, a small scalar with `lean_box`, and the 64-bit and
/// floating-point ones in a scalar constructor (tag 0, no fields), as lean.h's
/// `lean_box_uint64`, `lean_box_usize`, `lean_box_float` and `lean_box_float32` allocate them.
#[doc(hidden)]
pub trait IntoBoxed {
    fn into_boxed(self) -> Obj;
}

impl<T: Value> IntoBoxed for T {
    fn into_boxed(self) -> Obj {
        self.into_obj()
    }
}

macro_rules! small_into_boxed {
    ($($t:ty),*) => {$(
        impl IntoBoxed for $t {
            fn into_boxed(self) -> Obj {
                Obj::boxed(self as usize)
            }
        }
    )*};
}
small_into_boxed!(u8, u16, u32, bool);

impl IntoBoxed for u64 {
    fn into_boxed(self) -> Obj {
        Obj::new_ctor(0, [], 8).u64(0, self).finish()
    }
}

impl IntoBoxed for usize {
    fn into_boxed(self) -> Obj {
        Obj::new_ctor(0, [], 8).usize(0, self).finish()
    }
}

impl IntoBoxed for f64 {
    fn into_boxed(self) -> Obj {
        Obj::new_ctor(0, [], 8).f64(0, self).finish()
    }
}

impl IntoBoxed for f32 {
    fn into_boxed(self) -> Obj {
        Obj::new_ctor(0, [], 4).f32(0, self).finish()
    }
}

/// An `EIO ε α` result: the `EST.Out` compiled Lean returns, decoded (its cell kept for the next
/// encode when exclusive, `closure::decode_est_out`).
impl<T: FromBoxed, E: Value> Ret for Result<T, E> {
    type C = *mut lean_object;
    unsafe fn ret(c: *mut lean_object) -> Self {
        // SAFETY: the caller's contract: `c` is the owned `EST.Out` the compiled function returned.
        let out = unsafe { Obj::from_raw(c) };
        match crate::closure::decode_est_out(out) {
            Ok(v) => Ok(T::from_boxed(v)),
            Err(e) => Err(E::from_obj(e)),
        }
    }
}

/// A global of compiled Lean read through [`global!`]: the persistent object its module's
/// initializer stored.
pub struct Global<T: Value> {
    read: fn() -> &'static *mut lean_object,
    _t: std::marker::PhantomData<fn() -> T>,
}

impl<T: Value> Global<T> {
    #[doc(hidden)]
    pub const fn new(read: fn() -> &'static *mut lean_object) -> Self {
        Global {
            read,
            _t: std::marker::PhantomData,
        }
    }

    /// The value; panics when the module's initializer has not run yet. A global defined in Rust
    /// (an `export!` `global` port) that Rust code reads before its module's initializer stored it
    /// (a compiled initializer calling a port that reads it: spec 002 FR5) is computed then,
    /// by the forcer its module registered.
    pub fn get(&'static self) -> &'static T {
        if (self.read)().is_null() {
            match forcer_of((self.read)()) {
                Some(force) => force(),
                // spec 031 FR85: a module a program deferred, whose initializers then run.
                None => run_unset_hook(),
            }
        }
        let slot = (self.read)();
        assert!(
            !slot.is_null(),
            "a Lean global is read before its module's initializer ran"
        );
        // SAFETY: the slot is the global variable itself ('static); it holds a persistent object
        // (set by its module's initializer, never replaced or freed), so the borrow lives forever.
        unsafe { borrow::<T>(slot) }
    }

    /// The value, if somebody has stored it by now; for whoever may ask before the modules' initializers have run.
    pub fn if_there(&'static self) -> Option<&'static T> {
        (!(self.read)().is_null()).then(|| self.get())
    }
}

/// spec 031 FR85: what a program that deferred some modules' initializers runs when a global of
/// one of them is read before they ran (the initializers of the deferred modules).
static UNSET_HOOK: slean_base::sync::OnceLock<fn()> = slean_base::sync::OnceLock::new();

/// spec 031 FR85: registers what runs the deferred modules' initializers when a global they set
/// is read unset ([`Global::get`], [`crate::statics::LeanStatic::get`]).
pub fn set_unset_hook(hook: fn()) {
    let _ = UNSET_HOOK.set(hook);
}

/// Runs the hook [`set_unset_hook`] registered, if any.
pub(crate) fn run_unset_hook() {
    if let Some(hook) = UNSET_HOOK.get() {
        hook();
    }
}

/// The forcers of the globals defined in Rust, by their slot's address (spec 002 FR5): a map, as
/// every `global` port registers one at start-up (thousands since lean-derive's instance objects:
/// a list scanned on each registration made start-up quadratic, 26 M instructions).
static FORCERS: slean_base::sync::Mutex<std::collections::BTreeMap<usize, fn()>> =
    slean_base::sync::Mutex::new(std::collections::BTreeMap::new());

/// Registers `force`, which computes and stores the Rust-defined global at `slot`, for a
/// [`Global::get`] that finds the slot still null: `export!` registers each `global` port's
/// before its module's initializer runs (spec 002 FR5).
pub fn register_global_forcer(slot: *const *mut lean_object, force: fn()) {
    let mut f = FORCERS.lock().unwrap_or_else(|e| e.into_inner());
    f.entry(slot as usize).or_insert(force);
}

fn forcer_of(slot: &'static *mut lean_object) -> Option<fn()> {
    let addr = slot as *const *mut lean_object as usize;
    let f = FORCERS.lock().unwrap_or_else(|e| e.into_inner());
    f.get(&addr)
        .copied()
        .or_else(|| crate::lean_export::forcer_at(addr))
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
            // SAFETY: the address of the pointer-sized global compiled Lean defines ('static).
            unsafe { &*core::ptr::addr_of!(VAR) }
        });
    )*};
}

#[cfg(test)]
mod forcer_tests {
    use super::{forcer_of, lean_object, register_global_forcer};

    fn first() {
        std::hint::black_box(1);
    }
    fn second() {
        std::hint::black_box(2);
    }

    /// spec 002 FR5: a Rust-defined global's forcer is the first one registered for its slot, and
    /// each of many slots finds its own (registration is keyed by the slot: start-up stays linear
    /// in the number of `global` ports).
    #[test]
    fn the_first_forcer_registered_for_a_slot_wins() {
        let slot: &'static *mut lean_object = Box::leak(Box::new(std::ptr::null_mut()));
        register_global_forcer(slot, first);
        register_global_forcer(slot, second);
        assert_eq!(
            forcer_of(slot).map(|f| f as usize),
            Some(first as *const () as usize)
        );
        let slots: Vec<&'static *mut lean_object> = (0..20_000)
            .map(|_| &*Box::leak(Box::new(std::ptr::null_mut())))
            .collect();
        for s in &slots {
            register_global_forcer(*s, second);
        }
        assert!(
            slots
                .iter()
                .all(|s| forcer_of(s).map(|f| f as usize) == Some(second as *const () as usize))
        );
    }
}
