//! Lean closures (SAFETY.md section 3, spec 003 FR7, spec 023 FR17-FR8): Rust functions as Lean
//! closures, and typed calls of Lean closures.
//!
//! A Rust function becomes a Lean closure whose one fixed argument is an external object owning
//! the boxed function, or, for a function with no data of its own (a zero-sized closure, as most
//! are), a closure whose fixed arguments are the address of its entry and its captures alone: no
//! external object, box or vector to make. It must be `Fn + 'static`: Lean may apply a closure
//! any number of times, re-entrantly (the function calls Lean, which applies the same closure)
//! and after the call that made it. It cannot capture a monad handle (handles borrow); a monadic
//! function gets a handle that the trampoline builds from the arguments Lean applies it to.

use crate::monad::{AbiArgs, FromArgs, MonadHandle};
use crate::obj::{Obj, Value, not_a};
use slean_base::sync::OnceLock;
use slean_rt::lean::{
    LeanClosure, lean_alloc_closure, lean_alloc_external, lean_apply_1, lean_apply_2, lean_apply_3,
    lean_apply_4, lean_apply_m, lean_box, lean_closure_set, lean_ctor_get, lean_ctor_set,
    lean_ctor_set_tag, lean_external_class, lean_get_external_data, lean_inc, lean_object,
    lean_register_external_class, lean_unbox,
};
use std::ffi::c_void;

/// A Lean closure value: a function, or a monadic action awaiting its context arguments.
#[repr(transparent)]
#[derive(Clone)]
pub struct Closure(Obj);

/// The function that a closure runs, by its address and its number of parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Code {
    fun: usize,
    arity: u32,
}

impl crate::obj::sealed::Sealed for Closure {}
impl Value for Closure {
    fn from_obj(o: Obj) -> Self {
        Closure(o)
    }
    fn as_obj(&self) -> &Obj {
        &self.0
    }
    fn into_obj(self) -> Obj {
        self.0
    }
}

/// Lean values that a closure holds (spec 003 FR13): they are its one fixed argument, where whoever gives the closure to another
/// thread, or makes it persistent, finds them. (Plain data is no such value: the Rust function has that itself.)
pub trait Held: 'static {
    fn into_held(self) -> Obj;
    fn from_held(o: Obj) -> Self;
}

impl<T: Value> Held for T {
    #[inline]
    fn into_held(self) -> Obj {
        self.into_obj()
    }
    #[inline]
    fn from_held(o: Obj) -> Self {
        T::from_obj(o)
    }
}

macro_rules! held_tuples {
    ($(($($t:ident $i:tt)*))*) => {$(
        impl<$($t: Held),*> Held for ($($t,)*) {
            fn into_held(self) -> Obj {
                Obj::new_ctor(0, [$(self.$i.into_held()),*], 0).finish()
            }
            #[allow(unused_mut, unused_variables)]
            fn from_held(mut o: Obj) -> Self {
                ($($t::from_held(taken(&mut o, $i)),)*)
            }
        }
    )*};
}
held_tuples! {
    ()
    (A 0 B 1)
    (A 0 B 1 C 2)
    (A 0 B 1 C 2 D 3)
    (A 0 B 1 C 2 D 3 E 4)
    (A 0 B 1 C 2 D 3 E 4 F 5)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9 K 10)
    (A 0 B 1 C 2 D 3 E 4 F 5 G 6 H 7 I 8 J 9 K 10 L 11)
}

/// Field `i` of what a tuple is held as: taken out where nobody else has it.
fn taken(o: &mut Obj, i: usize) -> Obj {
    match o.is_exclusive() {
        true => o.make_mut().map(|mut c| c.take(i)),
        false => o.ctor().map(|c| c.field(i).clone()),
    }
    .unwrap_or_else(|| not_a("closure's values", o))
}

/// A family of monad handles over all lifetimes (`MetaM<'a>` for every `'a`), so that a closure
/// trampoline can build one from its arguments.
pub trait MonadFamily: 'static {
    type Handle<'a>: MonadHandle + FromArgs<'a>;
}

type BoxedFn = Box<dyn Fn(Vec<Obj>) -> Obj + Send + Sync>;

/// The finalizer of both classes of functions ([`class`]): drops the boxed one.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    // SAFETY: `p` came from `Box::into_raw` in `Closure::from_boxed`; the runtime finalizes
    // each external object once.
    drop(unsafe { Box::from_raw(p as *mut BoxedFn) });
}

/// The class of the external object that a boxed function is: `plain` where the function holds nothing that has to be dropped, so no Lean value either.
fn class(plain: bool) -> *mut lean_external_class {
    struct Class(*mut lean_external_class);
    // SAFETY: the class is registered once and only read afterwards.
    unsafe impl Send for Class {}
    // SAFETY: as above.
    unsafe impl Sync for Class {}
    static CLASSES: [OnceLock<Class>; 2] = [OnceLock::new(), OnceLock::new()];
    unsafe extern "C-unwind" fn foreach(_: *mut c_void, _: *mut lean_object) {}
    CLASSES[usize::from(plain)]
        .get_or_init(|| {
            let class = lean_register_external_class(Some(finalize), Some(foreach));
            if plain {
                // (its Lean values are the closure's, and it has nothing else: `is_plain`)
                slean_rt::session::is_everyones(class);
            }
            Class(class)
        })
        .0
}

/// Whether the function `f` holds nothing that has to be dropped: a Lean value has to be, and so does what holds one.
fn is_plain<F>(_: &F) -> bool {
    const { !std::mem::needs_drop::<F>() }
}

/// Whether `o` is the external object of a Rust closure's boxed function (the first fixed argument of [`Closure::from_fn_with`]'s closures) that holds plain
/// data alone, if anything: its Lean values are the closure's other fixed arguments. A function that holds
/// something with drop glue may hold a Lean value there that no walk sees, or a lock.
#[inline]
pub fn is_plain_function(o: &Obj) -> bool {
    if o.tag() != Some(slean_rt::lean::LeanExternal) {
        return false;
    }
    // SAFETY: `o` is a live external object (its tag): its class is the word after its header.
    let cls = unsafe { (*(o.addr() as *const slean_rt::lean::lean_external_object)).m_class };
    cls == class(true)
}

/// Runs the boxed function of the closure's fixed argument `ext` on owned `args`.
///
/// # Safety
/// `ext` is an owned reference to an external object made by [`Closure::from_boxed`]; each of
/// `args` is an owned reference.
unsafe fn invoke(ext: *mut lean_object, args: &[*mut lean_object]) -> *mut lean_object {
    // SAFETY: the caller's contract; `ext` stays alive (we own a reference) while `f` runs.
    unsafe {
        let ext = Obj::from_raw(ext);
        let f = &*(lean_get_external_data(ext.as_raw()) as *const BoxedFn);
        let args: Vec<Obj> = args.iter().map(|&a| Obj::from_raw(a)).collect();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(args)));
        match r {
            Ok(v) => v.into_raw(),
            // Panics never unwind into C (spec 003 FR9).
            Err(e) => abort_on_panic(e),
        }
    }
}

macro_rules! trampolines {
    ($($name:ident($($a:ident),*);)*) => {$(
        unsafe extern "C" fn $name(ext: *mut lean_object, $($a: *mut lean_object),*) -> *mut lean_object {
            // SAFETY: Lean applies a closure of ours with its fixed external object and its
            // arguments, all owned (the boxed calling convention).
            unsafe { invoke(ext, &[$($a),*]) }
        }
    )*};
}

trampolines! {
    tramp1(a1);
    tramp2(a1, a2);
    tramp3(a1, a2, a3);
    tramp4(a1, a2, a3, a4);
    tramp5(a1, a2, a3, a4, a5);
    tramp6(a1, a2, a3, a4, a5, a6);
    tramp7(a1, a2, a3, a4, a5, a6, a7);
    tramp8(a1, a2, a3, a4, a5, a6, a7, a8);
    tramp9(a1, a2, a3, a4, a5, a6, a7, a8, a9);
    tramp10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
    tramp11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
    tramp12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
    tramp13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
    tramp14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
    tramp15(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15);
}

/// The most captures and arguments together of a zero-sized closure's Lean closure: 16 parameters
/// (Lean's `LEAN_CLOSURE_MAX_ARGS`) with its entry and capture count.
const ZST_MAX: usize = 14;

/// Whether a Rust closure of type `F` over `ncaps` captures and `arity` arguments is made without
/// boxing ([`Closure::zst`]): it has no data (zero-sized, without drop glue: it captures nothing
/// but zero-sized values, such as function items), and takes at least one and at most
/// [`ZST_MAX`] captures and arguments together. Otherwise its closure boxes it.
#[inline]
fn zst_fits<F>(_: &F, ncaps: usize, arity: usize) -> bool {
    std::mem::size_of::<F>() == 0
        && !std::mem::needs_drop::<F>()
        && arity >= 1
        && ncaps + arity <= ZST_MAX
}

/// The entry of a zero-sized closure's Lean closure: the closure applied to its captures and its
/// arguments.
type ZstEntry = unsafe fn(&mut [Obj], Vec<Obj>) -> Obj;

/// The [`ZstEntry`] of the closure type `F`.
///
/// # Safety
/// `F` is zero-sized and without drop glue, and its value was moved into the closure being
/// applied and forgotten there ([`Closure::zst`]).
#[inline]
unsafe fn zst_entry<F: Fn(&mut [Obj], Vec<Obj>) -> Obj>(caps: &mut [Obj], args: Vec<Obj>) -> Obj {
    // SAFETY: the caller's contract: a dangling, aligned pointer is a valid place of the
    // zero-sized `F`, whose one value (forgotten, so never dropped) this refers to.
    let f = unsafe { &*std::ptr::NonNull::<F>::dangling().as_ptr() };
    f(caps, args)
}

/// The entry of [`Closure::always`], whose address says what the function is: the one thing that it holds.
static THE_ONE: ZstEntry = |held, _| held[0].take();

/// The trampolines of zero-sized closures' Lean closures, one per parameter count: Lean applies
/// such a closure with its fixed arguments (its entry's address and its capture count, boxed,
/// then the captures) and its own arguments, all owned (the boxed calling convention). Each lends
/// the entry the captures, hands it the arguments, then releases the captures.
macro_rules! zst_trampolines {
    ($($name:ident($($a:ident),*);)*) => {$(
        unsafe extern "C" fn $name(
            entry: *mut lean_object,
            ncaps: *mut lean_object,
            $($a: *mut lean_object),*
        ) -> *mut lean_object {
            let mut rest = [$($a),*];
            // SAFETY: `entry` and `ncaps` are the boxed scalars `Closure::zst` stored: the
            // address of a `ZstEntry` whose contract it met (which `lean_box` keeps, checked
            // there) and the number of captures, at most `rest.len()`; each of `rest` is an owned
            // reference, and `Obj` is `#[repr(transparent)]` over the pointer, so the captures
            // are `Obj`s in place, lent to the entry, which may take one and leave `box(0)`, and
            // released after it returns (nothing else reads `rest` while they are lent), and the
            // arguments are handed over.
            unsafe {
                let entry = std::mem::transmute::<usize, ZstEntry>(lean_unbox(entry));
                let n = lean_unbox(ncaps);
                let args = rest[n..].iter().map(|&a| Obj::from_raw(a)).collect();
                let caps = std::slice::from_raw_parts_mut(rest.as_mut_ptr() as *mut Obj, n);
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| entry(caps, args)));
                for &c in &rest[..n] {
                    drop(Obj::from_raw(c));
                }
                match r {
                    Ok(v) => v.into_raw(),
                    // Panics never unwind into C (spec 003 FR9).
                    Err(e) => abort_on_panic(e),
                }
            }
        }
    )*};
}

/// Whether `fun` is one of the trampolines of zero-sized closures' Lean closures, whose first
/// fixed argument is then their entry's address ([`crate::graph`]'s digests read it as code, and
/// slean-olean-abi's reader moves it with the closure's code when relocating a snapshot). The
/// reader asks it of every closure of every region it relocates (an import image's, at each
/// start): the addresses are taken once, sorted, and an address outside their range is answered
/// with two comparisons (the oracle, Dec 18: an array of fourteen addresses built at each call
/// cost 13 M instructions of every `lean` start).
#[inline]
pub fn is_unboxed_trampoline(fun: usize) -> bool {
    let (sorted, lo, hi) = unboxed_trampolines();
    fun >= *lo && fun <= *hi && sorted.binary_search(&fun).is_ok()
}

/// The trampolines' addresses, sorted, with the lowest and the highest.
fn unboxed_trampolines() -> &'static ([usize; 14], usize, usize) {
    static T: OnceLock<([usize; 14], usize, usize)> = OnceLock::new();
    T.get_or_init(|| {
        let mut a = [
            zst1 as *const () as usize,
            zst2 as *const () as usize,
            zst3 as *const () as usize,
            zst4 as *const () as usize,
            zst5 as *const () as usize,
            zst6 as *const () as usize,
            zst7 as *const () as usize,
            zst8 as *const () as usize,
            zst9 as *const () as usize,
            zst10 as *const () as usize,
            zst11 as *const () as usize,
            zst12 as *const () as usize,
            zst13 as *const () as usize,
            zst14 as *const () as usize,
        ];
        a.sort_unstable();
        (a, a[0], a[13])
    })
}

zst_trampolines! {
    zst1(a1);
    zst2(a1, a2);
    zst3(a1, a2, a3);
    zst4(a1, a2, a3, a4);
    zst5(a1, a2, a3, a4, a5);
    zst6(a1, a2, a3, a4, a5, a6);
    zst7(a1, a2, a3, a4, a5, a6, a7);
    zst8(a1, a2, a3, a4, a5, a6, a7, a8);
    zst9(a1, a2, a3, a4, a5, a6, a7, a8, a9);
    zst10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
    zst11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
    zst12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
    zst13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
    zst14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
}

/// The trampoline of a zero-sized closure's Lean closure of `n` captures and arguments together (1 to
/// [`ZST_MAX`]).
fn zst_trampoline(n: usize) -> *const c_void {
    match n {
        1 => zst1 as *const _,
        2 => zst2 as *const _,
        3 => zst3 as *const _,
        4 => zst4 as *const _,
        5 => zst5 as *const _,
        6 => zst6 as *const _,
        7 => zst7 as *const _,
        8 => zst8 as *const _,
        9 => zst9 as *const _,
        10 => zst10 as *const _,
        11 => zst11 as *const _,
        12 => zst12 as *const _,
        13 => zst13 as *const _,
        _ => zst14 as *const _,
    }
}

impl Closure {
    /// The Lean closure of the zero-sized Rust closure `f` (one [`zst_fits`] accepts) of `arity`
    /// arguments over `captures`, as one Lean closure object: its fixed arguments are the address
    /// of `f`'s [`zst_entry`] and the number of captures (boxed scalars), then the captures, and
    /// its code is a trampoline for its parameter count. `f` has no data to keep: its value is
    /// forgotten here (it has no drop glue) and conjured by the entry. Marking the closure
    /// multi-threaded or persistent marks the captures, as for a pap's (spec 003 FR13). Like every
    /// Rust closure it never enters an import image (whose closures run exported Lean functions),
    /// so the entry's address never leaves the process.
    #[inline]
    fn zst<F: Fn(&mut [Obj], Vec<Obj>) -> Obj + Send + Sync + 'static>(
        captures: impl ExactSizeIterator<Item = Obj>,
        arity: usize,
        f: F,
    ) -> Closure {
        // (the entry's contract holds: `F` is zero-sized without drop glue, and its value is forgotten)
        assert!(zst_fits(&f, captures.len(), arity));
        std::mem::forget(f);
        Closure::of_entry(captures, arity, zst_entry::<F>)
    }

    /// The Lean closure of `arity` arguments that `entry` is applied to over `captures`.
    fn of_entry(
        captures: impl ExactSizeIterator<Item = Obj>,
        arity: usize,
        entry: ZstEntry,
    ) -> Closure {
        let (n, entry) = (captures.len(), entry as usize);
        assert!(arity >= 1 && n + arity <= ZST_MAX);
        let fun = zst_trampoline(n + arity);
        // `lean_box` keeps 63 bits: a code address does (user space is far below 2^63).
        assert!(entry >> 63 == 0, "Closure: a code address above 2^63");
        // SAFETY: a closure of `n + arity + 2` parameters whose first `n + 2`, fixed, are the
        // entry's address and `n` (boxed scalars, which own nothing) and the captures (each moving
        // its owned reference into the closure); the trampoline takes exactly `n + arity + 2`
        // arguments, and `arity >= 1` leaves one unfixed, as `lean_alloc_closure` requires.
        unsafe {
            // fits: at most 14 captures and arguments
            let c = lean_alloc_closure(fun as *mut c_void, (n + arity + 2) as u32, (n + 2) as u32);
            lean_closure_set(c, 0, lean_box(entry));
            lean_closure_set(c, 1, lean_box(n));
            for (i, o) in captures.enumerate() {
                // fits: at most 14 captures
                lean_closure_set(c, (i + 2) as u32, o.into_raw());
            }
            Closure(Obj::from_raw(c))
        }
    }

    /// How many captures and arguments a closure made here has at most, both together.
    pub const MAX: usize = 15;

    /// The Lean closure over the boxed function and `captures`: its fixed arguments are the
    /// external object owning `f`, then the captures (each taking over one owned reference), so
    /// `lean_mark_mt` and `lean_mark_persistent` reach the captures as they do a pap's (spec 003
    /// FR13). The trampoline gets the captures and then the `arity` arguments; `f` gets them all.
    /// `plain`: `f` holds nothing that has to be dropped ([`is_plain_function`]).
    fn from_boxed(captures: Vec<Obj>, arity: usize, plain: bool, f: BoxedFn) -> Closure {
        let fixed = captures.len();
        let fun: *const c_void = match fixed + arity {
            1 => tramp1 as *const _,
            2 => tramp2 as *const _,
            3 => tramp3 as *const _,
            4 => tramp4 as *const _,
            5 => tramp5 as *const _,
            6 => tramp6 as *const _,
            7 => tramp7 as *const _,
            8 => tramp8 as *const _,
            9 => tramp9 as *const _,
            10 => tramp10 as *const _,
            11 => tramp11 as *const _,
            12 => tramp12 as *const _,
            13 => tramp13 as *const _,
            14 => tramp14 as *const _,
            15 => tramp15 as *const _,
            n => panic!("Closure: {n} captures and arguments (1 to 15 supported)"),
        };
        // SAFETY: a closure of `fixed + arity + 1` parameters whose first `fixed + 1`, fixed, are
        // the external object owning `f` and the captures (each moving its owned reference into
        // the closure); the trampoline takes exactly `fixed + arity + 1` arguments.
        unsafe {
            let ext = lean_alloc_external(class(plain), Box::into_raw(Box::new(f)) as *mut c_void);
            let c = lean_alloc_closure(
                fun as *mut c_void,
                // fits: at most 15 captures and arguments (checked above)
                (fixed + arity + 1) as u32,
                (fixed + 1) as u32,
            );
            lean_closure_set(c, 0, ext);
            for (i, o) in captures.into_iter().enumerate() {
                // fits: at most 15 captures (checked above)
                lean_closure_set(c, (i + 1) as u32, o.into_raw());
            }
            Closure(Obj::from_raw(c))
        }
    }

    /// A function of `arity` arguments over captured Lean values (spec 003 FR13): `captures` are
    /// the Lean closure's own fixed arguments, so marking the closure multi-threaded (a task, a
    /// promise, `Shared`) or persistent marks them too, as for a pap's; `f` gets the arguments, and
    /// this application's references to the captures, which it may take ([`Obj::take`]): the last
    /// application of a closure hands them on, so a value held by nothing else is updated in place,
    /// as in compiled Lean, where a clone of the capture would be copied. `f` is `Send + Sync`, so
    /// it cannot hold a Lean value of its own (an `Obj` is not `Send`): every Lean value it uses
    /// comes through `captures`.
    ///
    /// ```compile_fail
    /// use lean_obj::closure::Closure;
    /// let o = lean_obj::LString::new("captured");
    /// let _ = Closure::from_fn_with(vec![], 1, move |_caps, args| {
    ///     let _ = &o; // an `Obj` captured outside `captures`
    ///     args[0].clone()
    /// });
    /// ```
    ///
    /// A function with no data of its own (zero-sized: a closure that captures nothing, or only
    /// function items) makes one Lean closure object and nothing else ([`zst_fits`]; captures
    /// given as an array allocate no vector either); any other is boxed in an external object.
    #[inline]
    pub fn from_fn_with(
        captures: impl IntoIterator<Item = Obj, IntoIter: ExactSizeIterator>,
        arity: usize,
        f: impl Fn(&mut [Obj], Vec<Obj>) -> Obj + Send + Sync + 'static,
    ) -> Closure {
        let captures = captures.into_iter();
        if zst_fits(&f, captures.len(), arity) {
            return Closure::zst(captures, arity, f);
        }
        let fixed = captures.len();
        Closure::from_boxed(
            captures.collect(),
            arity,
            is_plain(&f),
            Box::new(move |mut args: Vec<Obj>| {
                let own = args.split_off(fixed);
                f(&mut args, own)
            }),
        )
    }

    /// The function of `arity` arguments that gives `value`, whatever they are.
    pub fn always(value: Obj, arity: usize) -> Closure {
        Closure::of_entry([value].into_iter(), arity, THE_ONE)
    }

    /// Whether the function is one of [`Closure::always`]: it looks at none of its arguments.
    pub fn is_always(&self) -> bool {
        self.parts().is_some_and(|(code, held)| {
            let entry = held.first().and_then(Obj::unbox);
            is_unboxed_trampoline(code.fun) && entry == Some(THE_ONE as usize)
        })
    }

    /// A function of `arity` arguments that holds `held`, which `f` gets anew each time, with the arguments. The compiler refuses one
    /// that holds a Lean value beside those: wherever the closure goes, and whoever keeps it, they go with it.
    ///
    /// ```compile_fail
    /// use lean_obj::closure::Closure;
    /// let (a, b) = (lean_obj::LString::new("held"), lean_obj::LString::new("not said"));
    /// let _ = Closure::over(a, 1, move |a, _| {
    ///     let _ = &b;
    ///     a.into_obj()
    /// });
    /// ```
    #[inline]
    pub fn over<H: Held>(
        held: H,
        arity: usize,
        f: impl Fn(H, Vec<Obj>) -> Obj + Send + Sync + 'static,
    ) -> Closure {
        let f = move |held: &mut [Obj], args| f(H::from_held(held[0].take()), args);
        Closure::from_fn_with([held.into_held()], arity, f)
    }

    /// [`Closure::over`], in the monad `M` ([`Closure::from_monadic_fn`]).
    #[inline]
    pub fn monadic_over<M: MonadFamily, H: Held>(
        held: H,
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, H, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        let f = move |m: &mut M::Handle<'_>, held: &mut [Obj], args| {
            f(m, H::from_held(held[0].take()), args)
        };
        Closure::from_monadic_fn_with::<M>([held.into_held()], arity, f)
    }

    /// [`Closure::from_monadic_fn`] over captured Lean values, as [`Closure::from_fn_with`]: the
    /// captures are the Lean closure's own fixed arguments, and `f` gets this application's
    /// references to them, which it may take.
    #[inline]
    pub fn from_monadic_fn_with<M: MonadFamily>(
        captures: impl IntoIterator<Item = Obj, IntoIter: ExactSizeIterator>,
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, &mut [Obj], Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        let captures = captures.into_iter();
        let n = <M::Handle<'static> as MonadHandle>::ARGS;
        if zst_fits(&f, captures.len(), arity + n + 1) {
            // zero-sized as `f` is (it captures only `f`)
            return Closure::zst(
                captures,
                arity + n + 1,
                move |caps: &mut [Obj], rest: Vec<Obj>| monadic_call::<M>(&f, caps, rest),
            );
        }
        let fixed = captures.len();
        Closure::from_boxed(
            captures.collect(),
            arity + n + 1,
            is_plain(&f),
            Box::new(move |mut args: Vec<Obj>| {
                let rest = args.split_off(fixed);
                monadic_call::<M>(&f, &mut args, rest)
            }),
        )
    }

    /// A function of `arity` arguments; `f` gets them owned.
    ///
    /// spec 003 FR7: a closure handed to Lean cannot capture a monad handle (it must be
    /// `'static`):
    ///
    /// ```compile_fail
    /// use lean_obj::Obj;
    /// use lean_obj::closure::Closure;
    /// use lean_obj::monad::{Io, Layer};
    /// fn f(m: &mut Layer<'_, Obj, Obj, Io<'_>>) -> Closure {
    ///     Closure::from_fn(1, move |args| {
    ///         let _handle = &m;
    ///         args[0].clone()
    ///     })
    /// }
    /// ```
    ///
    /// spec 003 FR13: nor a plain Lean value: `f` is `Send + Sync`, since the closure may run or
    /// drop on another thread, where a captured `Obj`'s non-atomic count would corrupt memory
    /// (it goes through [`Closure::over`] or [`Closure::from_fn_with`]):
    ///
    /// ```compile_fail
    /// use lean_obj::Obj;
    /// use lean_obj::closure::Closure;
    /// fn f(o: Obj) -> Closure {
    ///     Closure::from_fn(1, move |_| o.clone())
    /// }
    /// ```
    #[inline]
    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Closure {
        if zst_fits(&f, 0, arity) {
            // zero-sized as `f` is (it captures only `f`)
            return Closure::zst(
                [].into_iter(),
                arity,
                move |_: &mut [Obj], args: Vec<Obj>| f(args),
            );
        }
        Closure::from_boxed(Vec::new(), arity, is_plain(&f), Box::new(f))
    }

    /// `pap f args`: the closure compiled Lean builds for a partial application of the compiled
    /// function at `fun` (its `___boxed` form when it has one) of `arity` parameters, over the
    /// leading arguments `fixed`: the very shape compiled code builds (spec 016; `import!`'s
    /// `pap` items are its callers, which pass an array: no heap buffer is made for the arguments,
    /// as compiled code makes none).
    ///
    /// # Safety
    /// `fun` takes all `arity` parameters with the boxed convention (each an owned object, even
    /// where the plain symbol has unboxed ones: `lean_apply_*` calls it so once saturated) and
    /// returns an owned object. Above `LEAN_CLOSURE_MAX_ARGS` (16) parameters it takes them as one
    /// `lean_object**` array, as the `___boxed` form compiled Lean emits for such a function does
    /// (slean-rt-core's apply calls it so).
    pub unsafe fn pap<I>(fun: *const c_void, arity: u32, fixed: I) -> Closure
    where
        I: IntoIterator<Item = Obj>,
        I::IntoIter: ExactSizeIterator,
    {
        let fixed = fixed.into_iter();
        let n = fixed.len();
        // lean_alloc_closure's own condition; arities above 16 are applied through an array.
        if n >= arity as usize {
            pap_misuse("no fewer fixed arguments than parameters", n);
        }
        // SAFETY: a closure of `arity` parameters over `fun`, which takes them all boxed (the
        // caller's contract), its first `n` arguments set, each taking over one owned reference:
        // exactly `n` are written (checked before the closure is used), none past its `n` slots.
        // An array's loop unrolls into its stores: the checks fold away, as nothing takes the
        // counters' addresses (the panics are out of line).
        unsafe {
            // fits: below `arity`, a `u32` (checked above)
            let c = lean_alloc_closure(fun as *mut c_void, arity, n as u32);
            let mut set = 0;
            for a in fixed {
                if set == n {
                    pap_misuse("an argument iterator longer than its length", n);
                }
                lean_closure_set(c, set as u32, a.into_raw());
                set += 1;
            }
            if set != n {
                pap_misuse("an argument iterator shorter than its length", set);
            }
            Closure(Obj::from_raw(c))
        }
    }

    /// A monadic function of `arity` own arguments in the monad `M`: Lean applies it to them,
    /// then `M`'s context arguments and the world. `f` gets a handle built from those and the own
    /// arguments; its result becomes the action's (`Err` is the monad's exception).
    #[inline]
    pub fn from_monadic_fn<M: MonadFamily>(
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        Closure::from_monadic_fn_with::<M>(Vec::new(), arity, move |m, _, args| f(m, args))
    }

    /// The function, to be applied: Lean's runtime reads its arity, its code's address and what it has of its arguments. (A
    /// scalar is an erased proof, whose application is itself.) Where a module's file has another object in place of one, the
    /// process ends (spec 003 FR31).
    #[inline(always)]
    fn into_function(self) -> *mut lean_object {
        crate::states::applies(&self.0);
        if self.0.tag().is_some_and(|tag| tag != LeanClosure) {
            not_a("function", &self.0);
        }
        self.0.into_raw()
    }

    /// The function that this closure is, if it has none of its arguments yet: who knows that function calls it by itself.
    #[inline]
    pub fn code(&self) -> Option<Code> {
        let (code, held) = self.parts()?;
        held.is_empty().then_some(code)
    }

    /// The function that this closure is, and the arguments that it has already.
    #[inline]
    pub fn parts(&self) -> Option<(Code, &[Obj])> {
        use slean_rt::lean::{
            lean_closure_arg_cptr, lean_closure_arity, lean_closure_fun, lean_closure_num_fixed,
        };
        if self.0.tag() != Some(LeanClosure) {
            return None;
        }
        let c = self.0.as_raw();
        // SAFETY: `c` is a live closure (its tag), whose head and first arguments are readable for as long as `self` is borrowed; they stay
        // what they are, and an `Obj` is a pointer to one.
        unsafe {
            let code = Code {
                fun: lean_closure_fun(c) as usize,
                arity: lean_closure_arity(c),
            };
            let held = lean_closure_num_fixed(c) as usize;
            let held = std::slice::from_raw_parts(lean_closure_arg_cptr(c).cast::<Obj>(), held);
            Some((code, held))
        }
    }

    /// `f args` in a monad: the closure applied to the owned `args`, the handle's context
    /// arguments and the world; the `EST.Out` decoded (`Err` is the monad's exception).
    #[inline]
    pub fn call<M: MonadHandle>(&self, m: &mut M, args: Vec<Obj>) -> Result<Obj, Obj> {
        self.clone().into_call(m, args)
    }

    /// [`Closure::call`], this reference to the closure consumed ([`Closure::into_apply`]).
    pub fn into_call<M: MonadHandle>(self, m: &mut M, mut args: Vec<Obj>) -> Result<Obj, Obj> {
        // spec 003 FR27: what Lean's code gets has its fields filled.
        let _leans = crate::states::calling(&self.0, m, &mut args);
        let mut a = AbiArgs::new();
        m.push_args(&mut a);
        let a_slice = a.as_slice();
        let total = args.len() + a_slice.len() + 1;
        let mut stack = [std::ptr::null_mut::<lean_object>(); 16];
        let mut heap: Vec<*mut lean_object>;
        let buf: &mut [*mut lean_object] = if total <= stack.len() {
            &mut stack[..total]
        } else {
            heap = vec![std::ptr::null_mut(); total];
            &mut heap[..total]
        };
        let mut k = 0;
        for arg in args {
            buf[k] = arg.into_raw();
            k += 1;
        }
        for (i, &p) in a_slice.iter().enumerate() {
            if M::SCALARS >> i & 1 == 1 {
                // Closure application takes a scalar context argument boxed.
                buf[k] = Obj::boxed(p as usize).into_raw();
                k += 1;
                continue;
            }
            // SAFETY: the context arguments are borrowed by the handle; the application consumes
            // its arguments, so each gets one more reference.
            unsafe { lean_inc(p) };
            buf[k] = p;
            k += 1;
        }
        buf[k] = lean_box(0);
        // SAFETY: `lean_apply_m` consumes the closure reference (this handle's, given up) and the
        // arguments; the closure is a monadic action of exactly these arguments, so the result is
        // an `EST.Out`.
        let r = unsafe {
            Obj::from_raw(lean_apply_m(
                self.into_function(),
                // fits: the arguments of one application
                total as u32,
                buf.as_mut_ptr(),
            ))
        };
        decode_est_out(r)
    }

    /// This one, about to be applied for a lookup in a map, whose keys go by what it says, a hash or which of two comes first: a lookup shows nothing of that
    /// (spec 043 FR38, `slean_base::numbers::asks_itself`).
    #[inline]
    pub fn for_a_lookup(&self) -> &Closure {
        if self.0.tag() == Some(LeanClosure) {
            // SAFETY: a live closure (its tag), whose head is readable.
            let f = unsafe { slean_rt::lean::lean_closure_fun(self.0.as_raw()) };
            slean_base::numbers::asks_itself(f as usize);
        }
        self
    }

    /// `f args`, a pure application (the arguments owned).
    pub fn apply(&self, args: Vec<Obj>) -> Obj {
        self.clone().into_apply(args)
    }

    /// `f a`, allocating no argument vector.
    #[inline]
    pub fn apply1(&self, a: Obj) -> Obj {
        self.clone().into_apply1(a)
    }

    /// `f a b`.
    #[inline]
    pub fn apply2(&self, a: Obj, b: Obj) -> Obj {
        self.clone().into_apply2(a, b)
    }

    /// `f a b c`.
    #[inline]
    pub fn apply3(&self, a: Obj, b: Obj, c: Obj) -> Obj {
        self.clone().into_apply3(a, b, c)
    }

    /// `f a b c d`.
    #[inline]
    pub fn apply4(&self, a: Obj, b: Obj, c: Obj, d: Obj) -> Obj {
        self.clone().into_apply4(a, b, c, d)
    }

    /// `f args`, this reference to the closure consumed: a caller done with it saves the increment
    /// and the decrement of its reference count around the application, as compiled Lean passes an
    /// owned closure on, and the values that a closure held by nothing else captures are the
    /// application's alone (updated in place, and freed when it is done with them).
    pub fn into_apply(self, args: Vec<Obj>) -> Obj {
        let total = args.len();
        let mut stack = [std::ptr::null_mut::<lean_object>(); 16];
        let mut heap: Vec<*mut lean_object>;
        let buf: &mut [*mut lean_object] = if total <= stack.len() {
            &mut stack[..total]
        } else {
            heap = vec![std::ptr::null_mut(); total];
            &mut heap[..total]
        };
        for (dst, arg) in buf.iter_mut().zip(args) {
            *dst = arg.into_raw();
        }
        // SAFETY: `lean_apply_m` consumes the closure reference (this handle's, given up) and the
        // arguments.
        unsafe {
            Obj::from_raw(lean_apply_m(
                self.into_function(),
                // fits: the arguments of one application
                total as u32,
                buf.as_mut_ptr(),
            ))
        }
    }

    /// `f a` (`lean_apply_1`), this reference to the closure consumed ([`Closure::into_apply`]).
    #[inline]
    pub fn into_apply1(self, a: Obj) -> Obj {
        // SAFETY: `lean_apply_1` consumes the closure reference (this handle's, given up) and the
        // argument.
        unsafe { Obj::from_raw(lean_apply_1(self.into_function(), a.into_raw())) }
    }

    /// `f a b` (`lean_apply_2`), this reference to the closure consumed ([`Closure::into_apply`]).
    #[inline]
    pub fn into_apply2(self, a: Obj, b: Obj) -> Obj {
        // SAFETY: `lean_apply_2` consumes the closure reference (this handle's, given up) and the
        // arguments.
        unsafe {
            Obj::from_raw(lean_apply_2(
                self.into_function(),
                a.into_raw(),
                b.into_raw(),
            ))
        }
    }

    /// `f a b c` (`lean_apply_3`), this reference to the closure consumed ([`Closure::into_apply`]).
    #[inline]
    pub fn into_apply3(self, a: Obj, b: Obj, c: Obj) -> Obj {
        // SAFETY: `lean_apply_3` consumes the closure reference (this handle's, given up) and the
        // arguments.
        unsafe {
            Obj::from_raw(lean_apply_3(
                self.into_function(),
                a.into_raw(),
                b.into_raw(),
                c.into_raw(),
            ))
        }
    }

    /// `f a b c d` (`lean_apply_4`), this reference to the closure consumed
    /// ([`Closure::into_apply`]).
    #[inline]
    pub fn into_apply4(self, a: Obj, b: Obj, c: Obj, d: Obj) -> Obj {
        // SAFETY: `lean_apply_4` consumes the closure reference (this handle's, given up) and the
        // arguments.
        unsafe {
            Obj::from_raw(lean_apply_4(
                self.into_function(),
                a.into_raw(),
                b.into_raw(),
                c.into_raw(),
                d.into_raw(),
            ))
        }
    }
}

thread_local! {
    /// An `EST.Out` cell a decoded result left behind, for the next encoded one: compiled Lean
    /// reuses a consumed result's cell for the one it returns (reset/reuse), so a boundary that
    /// decodes and then encodes allocates no more than Lean does (spec 023 FR20).
    static SPARE: std::cell::Cell<Option<Obj>> = const { std::cell::Cell::new(None) };
}

/// Encodes a monadic result as an `EST.Out` (`ok [value]`, tag 0, or `error [exception]`,
/// tag 1), in the cell a previous [`decode_est_out`] left behind when there is one.
pub fn est_out(r: Result<Obj, Obj>) -> Obj {
    let (tag, v) = match r {
        Ok(v) => (0, v),
        Err(e) => (1, e),
    };
    match SPARE.with(|s| s.take()) {
        Some(cell) => {
            // SAFETY: the spare is an exclusive one-field constructor object whose field was
            // taken out (it holds a boxed scalar): set the tag and the field.
            unsafe {
                let p = cell.into_raw();
                lean_ctor_set_tag(p, tag);
                lean_ctor_set(p, 0, v.into_raw());
                Obj::from_raw(p)
            }
        }
        None => Obj::new_ctor(tag, [v], 0).finish(),
    }
}

/// Decodes an `EStateM.Result` (`ok [value, state]`, tag 0, or `error [exception, state]`, tag 1;
/// spec 016): the value or exception, and the next state.
#[inline]
pub fn decode_estate_result(r: Obj) -> (Result<Obj, Obj>, Obj) {
    let c = r.ctor().expect("EStateM.Result: a constructor object");
    assert!(
        c.has_shape(2, 0) && c.tag() <= 1,
        "EStateM.Result: ok or error with two fields"
    );
    let v = c.field(0).clone();
    let s = c.field(1).clone();
    (if c.tag() == 0 { Ok(v) } else { Err(v) }, s)
}

/// Decodes an `EST.Out`; an exclusive cell is kept for the next [`est_out`] on this thread.
pub fn decode_est_out(r: Obj) -> Result<Obj, Obj> {
    let c = r.ctor().expect("EST.Out: a constructor object");
    assert!(
        c.has_shape(1, 0) && c.tag() <= 1,
        "EST.Out: ok or error with one field"
    );
    let ok = c.tag() == 0;
    // (one with more fields than its type is let go of with what is in them, spec 016 FR18)
    let v = if r.is_exclusive() && c.num_objs() == 1 {
        // SAFETY: an exclusive `EST.Out`: its field's reference moves to us and the slot gets a
        // boxed scalar, so the cell stays a valid object until it is reused or dropped.
        let v = unsafe {
            let p = r.as_raw();
            let v = Obj::from_raw(lean_ctor_get(p, 0));
            lean_ctor_set(p, 0, lean_box(0));
            v
        };
        SPARE.with(|s| s.set(Some(r)));
        v
    } else {
        c.field(0).clone()
    };
    if ok { Ok(v) } else { Err(v) }
}
/// A panic reached the boundary to C: print it and abort (spec 003 FR9).
fn abort_on_panic(e: Box<dyn std::any::Any + Send>) -> ! {
    let msg = e
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| e.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a non-string panic payload".to_string());
    slean_base::panic::abort_with(&format!(
        "slean: a Rust panic reached compiled Lean code through a closure: {msg}"
    ))
}

/// A monadic closure's own arguments split as its function takes them: the own arguments, the
/// context arguments after them (the world token last), and the words the handle is built from.
struct MonadicArgs {
    own: Vec<Obj>,
    ctx: Vec<Obj>,
    slots: Vec<*mut lean_object>,
}

/// A monadic closure's function `f` applied: to the handle that `rest`'s context arguments build,
/// the captures `caps` and the own arguments `rest` starts with (all of `rest` but `M`'s context
/// arguments and the world token, which end it); its result encoded as the action's.
#[inline]
fn monadic_call<M: MonadFamily>(
    f: &impl Fn(&mut M::Handle<'_>, &mut [Obj], Vec<Obj>) -> Result<Obj, Obj>,
    caps: &mut [Obj],
    rest: Vec<Obj>,
) -> Obj {
    let n = <M::Handle<'static> as MonadHandle>::ARGS;
    let arity = rest.len() - n - 1;
    let MonadicArgs { own, ctx, slots } =
        monadic_args(rest, arity, n, <M::Handle<'static> as MonadHandle>::SCALARS);
    // SAFETY: Lean applied the closure to `M`'s context arguments in compiled order; `ctx` keeps
    // them alive while the handle is used.
    let mut m = unsafe { <M::Handle<'_> as FromArgs<'_>>::from_args(&slots) };
    let r = f(&mut m, caps, own);
    drop(m);
    drop(ctx);
    // spec 003 FR27: an answer to Lean's code has its fields filled.
    if <M::Handle<'static> as MonadHandle>::CARRIES {
        return est_out(r.map(crate::states::answer));
    }
    est_out(r)
}

/// spec 023 FR33: the splitting of a monadic closure's own arguments, one function for every
/// closure (each of `monadic_call`'s instances would carry it): `arity` own arguments, then the
/// context arguments, of which the first `n` build the handle, a scalar one (bit `i` of
/// `scalars`) arriving boxed and passed as its unboxed word.
#[inline(never)]
fn monadic_args(mut own: Vec<Obj>, arity: usize, n: usize, scalars: u64) -> MonadicArgs {
    // The world token, then the context arguments, follow the own arguments.
    let ctx: Vec<Obj> = own.split_off(arity);
    // A scalar context argument arrives boxed; the handle takes its unboxed word.
    let slots: Vec<*mut lean_object> = ctx[..n]
        .iter()
        .enumerate()
        .map(|(i, o)| match (scalars >> i & 1 == 1, o.unbox()) {
            (true, Some(w)) => w as *mut lean_object,
            _ => o.as_raw(),
        })
        .collect();
    MonadicArgs { own, ctx, slots }
}

/// [`Closure::pap`]'s refusal (`what`, after `n` arguments). Out of line, so that the counters it
/// reports stay in registers.
#[cold]
#[inline(never)]
fn pap_misuse(what: &str, n: usize) -> ! {
    panic!("pap: {what} ({n})")
}

#[cfg(test)]
mod trampoline_tests {
    /// spec 017 FR22: every trampoline of zero-sized closures is told as one, the addresses next
    /// to their range and other code are not (the range check that answers most closures of a
    /// relocated region with two comparisons).
    #[test]
    fn trampolines_are_told_apart_from_other_code() {
        let (sorted, lo, hi) = super::unboxed_trampolines();
        for f in sorted {
            assert!(super::is_unboxed_trampoline(*f));
        }
        assert!(!super::is_unboxed_trampoline(lo - 1));
        assert!(!super::is_unboxed_trampoline(hi + 1));
        assert!(!super::is_unboxed_trampoline(
            super::is_unboxed_trampoline as *const () as usize
        ));
        assert!(!super::is_unboxed_trampoline(0));
    }
}
