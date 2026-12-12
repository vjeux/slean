//! Lean closures (SAFETY.md section 3, spec 003 FR7, spec 021 FR7-FR8): Rust functions as Lean
//! closures, and typed calls of Lean closures.
//!
//! A Rust function becomes a Lean closure whose one fixed argument is an external object owning
//! the boxed function. It must be `Fn + 'static`: Lean may apply a closure any number of times,
//! re-entrantly (the function calls Lean, which applies the same closure) and after the call that
//! made it. It cannot capture a monad handle (handles borrow); a monadic function gets a handle
//! that the trampoline builds from the arguments Lean applies it to.

use crate::monad::{AbiArgs, FromArgs, MonadHandle};
use crate::obj::{Obj, Value};
use slean_rt::lean::{
    lean_alloc_closure, lean_alloc_external, lean_apply_1, lean_apply_2, lean_apply_3,
    lean_apply_4, lean_apply_m, lean_box, lean_closure_set, lean_ctor_get, lean_ctor_set,
    lean_ctor_set_tag, lean_external_class, lean_get_external_data, lean_inc, lean_object,
    lean_register_external_class,
};
use std::ffi::c_void;
use std::sync::OnceLock;

/// A Lean closure value: a function, or a monadic action awaiting its context arguments.
#[repr(transparent)]
#[derive(Clone)]
pub struct Closure(Obj);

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

/// A family of monad handles over all lifetimes (`MetaM<'a>` for every `'a`), so that a closure
/// trampoline can build one from its arguments.
pub trait MonadFamily: 'static {
    type Handle<'a>: MonadHandle + FromArgs<'a>;
}

type BoxedFn = Box<dyn Fn(Vec<Obj>) -> Obj>;

/// Both closure classes' finalizer: drops the boxed function.
unsafe extern "C-unwind" fn finalize(p: *mut c_void) {
    // SAFETY: `p` came from `Box::into_raw` in `Closure::from_boxed_in`; the runtime finalizes
    // each external object once.
    drop(unsafe { Box::from_raw(p as *mut BoxedFn) });
}

fn class() -> *mut lean_external_class {
    struct Class(*mut lean_external_class);
    // SAFETY: the class is registered once and only read afterwards.
    unsafe impl Send for Class {}
    // SAFETY: as above.
    unsafe impl Sync for Class {}
    static CLASS: OnceLock<Class> = OnceLock::new();
    unsafe extern "C-unwind" fn foreach(_: *mut c_void, _: *mut lean_object) {}
    CLASS
        .get_or_init(|| Class(lean_register_external_class(Some(finalize), Some(foreach))))
        .0
}

/// The external class of a thread-local closure ([`Closure::from_fn_local`]): its boxed function
/// may hold Lean values that `lean_mark_mt` and `lean_mark_persistent` cannot reach, so reaching
/// it (the closure about to cross threads, or to be made persistent) aborts instead of letting
/// their counts race (spec 003 FR13).
fn local_class() -> *mut lean_external_class {
    struct Class(*mut lean_external_class);
    // SAFETY: the class is registered once and only read afterwards.
    unsafe impl Send for Class {}
    // SAFETY: as above.
    unsafe impl Sync for Class {}
    static CLASS: OnceLock<Class> = OnceLock::new();
    unsafe extern "C-unwind" fn foreach(_: *mut c_void, _: *mut lean_object) {
        eprintln!(
            "slean: a thread-local Rust closure (Closure::from_fn_local) was marked multi-threaded \
             or persistent; capture its Lean values through Closure::from_fn_with (spec 003 FR13)"
        );
        std::process::abort()
    }
    CLASS
        .get_or_init(|| Class(lean_register_external_class(Some(finalize), Some(foreach))))
        .0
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

/// Whether `o` is a closure built by [`Closure::from_fn`] or [`Closure::from_monadic_fn`] (a Rust
/// function behind a trampoline), not a compiled Lean function: check mode compares such
/// closures by arity (spec 002 FR14).
pub fn is_rust_closure(o: &Obj) -> bool {
    let p = o.as_raw();
    // SAFETY: `p` is a live object; a closure's fixed arguments are read within its fixed count,
    // and an external object's class is its own field.
    unsafe {
        if slean_rt::lean::lean_is_scalar(p)
            || slean_rt::lean::lean_ptr_tag(p) != slean_rt::lean::LeanClosure
        {
            return false;
        }
        let c = p as *mut slean_rt::lean::lean_closure_object;
        if (*c).m_num_fixed < 1 {
            return false;
        }
        let first = *(*c).m_objs.as_ptr();
        !slean_rt::lean::lean_is_scalar(first)
            && slean_rt::lean::lean_ptr_tag(first) == slean_rt::lean::LeanExternal
            && {
                let cls = (*(first as *mut slean_rt::lean::lean_external_object)).m_class;
                cls == class() || cls == local_class()
            }
    }
}

impl Closure {
    fn from_boxed(arity: usize, f: BoxedFn) -> Closure {
        Closure::from_boxed_in(class(), Vec::new(), arity, f)
    }

    fn from_boxed_with(captures: Vec<Obj>, arity: usize, f: BoxedFn) -> Closure {
        Closure::from_boxed_in(class(), captures, arity, f)
    }

    /// The Lean closure over the boxed function and `captures`: its fixed arguments are the
    /// external object owning `f`, then the captures (each taking over one owned reference), so
    /// `lean_mark_mt` and `lean_mark_persistent` reach the captures as they do a pap's (spec 003
    /// FR13). The trampoline gets the captures and then the `arity` arguments; `f` gets them all.
    fn from_boxed_in(
        cls: *mut lean_external_class,
        captures: Vec<Obj>,
        arity: usize,
        f: BoxedFn,
    ) -> Closure {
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
            let ext = lean_alloc_external(cls, Box::into_raw(Box::new(f)) as *mut c_void);
            let c = lean_alloc_closure(
                fun as *mut c_void,
                (fixed + arity + 1) as u32,
                (fixed + 1) as u32,
            );
            lean_closure_set(c, 0, ext);
            for (i, o) in captures.into_iter().enumerate() {
                lean_closure_set(c, (i + 1) as u32, o.into_raw());
            }
            Closure(Obj::from_raw(c))
        }
    }

    /// A function of `arity` arguments over captured Lean values (spec 003 FR13): `captures` are
    /// the Lean closure's own fixed arguments, so marking the closure multi-threaded (a task, a
    /// promise, `Shared`) or persistent marks them too, as for a pap's; `f` gets them borrowed and
    /// the arguments owned. `f` is `Send + Sync`, so it cannot hold a Lean value of its own (an
    /// `Obj` is not `Send`): every Lean value it uses comes through `captures`.
    ///
    /// ```compile_fail
    /// use lean_obj::closure::Closure;
    /// let o = lean_obj::LString::new("captured");
    /// let _ = Closure::from_fn_with(vec![], 1, move |_caps, args| {
    ///     let _ = &o; // an `Obj` captured outside `captures`
    ///     args[0].clone()
    /// });
    /// ```
    pub fn from_fn_with(
        captures: Vec<Obj>,
        arity: usize,
        f: impl Fn(&[Obj], Vec<Obj>) -> Obj + Send + Sync + 'static,
    ) -> Closure {
        let fixed = captures.len();
        Closure::from_boxed_with(
            captures,
            arity,
            Box::new(move |mut args: Vec<Obj>| {
                let own = args.split_off(fixed);
                f(&args, own)
            }),
        )
    }

    /// [`Closure::from_monadic_fn`] over captured Lean values, as [`Closure::from_fn_with`]: the
    /// captures are the Lean closure's own fixed arguments and `f` gets them borrowed.
    pub fn from_monadic_fn_with<M: MonadFamily>(
        captures: Vec<Obj>,
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, &[Obj], Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        Closure::monadic_with::<M>(class(), captures, arity, f)
    }

    /// The monadic closure over `captures` (the Lean closure's own fixed arguments after the
    /// boxed function's external object): `f` gets the handle Lean's context arguments build, the
    /// captures borrowed and the own arguments owned.
    fn monadic_with<M: MonadFamily>(
        cls: *mut lean_external_class,
        captures: Vec<Obj>,
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, &[Obj], Vec<Obj>) -> Result<Obj, Obj> + 'static,
    ) -> Closure {
        let n = <M::Handle<'static> as MonadHandle>::ARGS;
        let fixed = captures.len();
        Closure::from_boxed_in(
            cls,
            captures,
            arity + n + 1,
            Box::new(move |mut args: Vec<Obj>| {
                let mut own = args.split_off(fixed);
                // The world token, then the context arguments, follow the own arguments.
                let ctx: Vec<Obj> = own.split_off(arity);
                let scalars = <M::Handle<'static> as MonadHandle>::SCALARS;
                // A scalar context argument arrives boxed; the handle takes its unboxed word.
                let slots: Vec<*mut lean_object> = ctx[..n]
                    .iter()
                    .enumerate()
                    .map(|(i, o)| match (scalars >> i & 1 == 1, o.unbox()) {
                        (true, Some(w)) => w as *mut lean_object,
                        _ => o.as_raw(),
                    })
                    .collect();
                // SAFETY: Lean applied the closure to `M`'s context arguments in compiled order;
                // `ctx` keeps them alive while the handle is used.
                let mut m = unsafe { <M::Handle<'_> as FromArgs<'_>>::from_args(&slots) };
                let r = f(&mut m, &args, own);
                drop(m);
                drop(ctx);
                est_out(r)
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
    /// (capture through [`Closure::from_fn_with`], or use [`Closure::from_fn_local`]):
    ///
    /// ```compile_fail
    /// use lean_obj::Obj;
    /// use lean_obj::closure::Closure;
    /// fn f(o: Obj) -> Closure {
    ///     Closure::from_fn(1, move |_| o.clone())
    /// }
    /// ```
    pub fn from_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + Send + Sync + 'static) -> Closure {
        Closure::from_boxed(arity, Box::new(f))
    }

    /// A thread-local function of `arity` arguments (spec 003 FR13): `f` may hold Lean values of
    /// its own, which nothing marks, so the closure must never cross threads or become
    /// persistent. Marking it (a task or promise over it, `Shared`, an .olean) aborts. For a
    /// closure that may cross threads, use [`Closure::from_fn_with`].
    pub fn from_fn_local(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static) -> Closure {
        Closure::from_boxed_in(local_class(), Vec::new(), arity, Box::new(f))
    }

    /// `pap f args`: the closure compiled Lean builds for a partial application of the compiled
    /// function at `fun` (its `___boxed` form when it has one) of `arity` parameters, over the
    /// leading arguments `fixed`. It is the very shape compiled code builds, so check mode
    /// compares the two as equal (spec 016 FR21; `import!`'s `pap` items are its callers).
    ///
    /// # Safety
    /// `fun` takes all `arity` parameters with the boxed convention (each an owned object, even
    /// where the plain symbol has unboxed ones: `lean_apply_*` calls it so once saturated) and
    /// returns an owned object. Above `LEAN_CLOSURE_MAX_ARGS` (16) parameters it takes them as one
    /// `lean_object**` array, as the `___boxed` form compiled Lean emits for such a function does
    /// (slean-rt-core's apply calls it so).
    pub unsafe fn pap(fun: *const c_void, arity: u32, fixed: Vec<Obj>) -> Closure {
        // lean_alloc_closure's own condition; arities above 16 are applied through an array.
        assert!(
            fixed.len() < arity as usize,
            "pap: {} fixed arguments of {arity}",
            fixed.len()
        );
        // SAFETY: a closure of `arity` parameters over `fun`, which takes them all boxed (the
        // caller's contract), its first `fixed.len()` arguments set, each taking over one owned
        // reference.
        unsafe {
            let c = lean_alloc_closure(fun as *mut c_void, arity, fixed.len() as u32);
            for (i, a) in fixed.into_iter().enumerate() {
                lean_closure_set(c, i as u32, a.into_raw());
            }
            Closure(Obj::from_raw(c))
        }
    }

    /// A monadic function of `arity` own arguments in the monad `M`: Lean applies it to them,
    /// then `M`'s context arguments and the world. `f` gets a handle built from those and the own
    /// arguments; its result becomes the action's (`Err` is the monad's exception).
    pub fn from_monadic_fn<M: MonadFamily>(
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + Send + Sync + 'static,
    ) -> Closure {
        Closure::monadic_with::<M>(class(), Vec::new(), arity, move |m, _, args| f(m, args))
    }

    /// A thread-local monadic function, as [`Closure::from_fn_local`]: marking it aborts.
    pub fn from_monadic_fn_local<M: MonadFamily>(
        arity: usize,
        f: impl Fn(&mut M::Handle<'_>, Vec<Obj>) -> Result<Obj, Obj> + 'static,
    ) -> Closure {
        Closure::monadic_with::<M>(local_class(), Vec::new(), arity, move |m, _, args| {
            f(m, args)
        })
    }

    /// `f args` in a monad: the closure applied to the owned `args`, the handle's context
    /// arguments and the world; the `EST.Out` decoded (`Err` is the monad's exception).
    pub fn call<M: MonadHandle>(&self, m: &mut M, args: Vec<Obj>) -> Result<Obj, Obj> {
        let mut a = AbiArgs::new();
        m.push_args(&mut a);
        // Sized up front: collecting `args` in place and then pushing the context arguments and
        // the world token reallocated (and copied) the vector on most calls.
        let mut all: Vec<*mut lean_object> =
            Vec::with_capacity(args.len() + a.as_slice().len() + 1);
        all.extend(args.into_iter().map(Obj::into_raw));
        for (i, &p) in a.as_slice().iter().enumerate() {
            if M::SCALARS >> i & 1 == 1 {
                // Closure application takes a scalar context argument boxed.
                all.push(Obj::boxed(p as usize).into_raw());
                continue;
            }
            // SAFETY: the context arguments are borrowed by the handle; the application consumes
            // its arguments, so each gets one more reference.
            unsafe { lean_inc(p) };
            all.push(p);
        }
        all.push(lean_box(0));
        // SAFETY: `lean_apply_m` consumes the closure reference and the arguments; the closure
        // is a monadic action of exactly these arguments, so the result is an `EST.Out`.
        let r = unsafe {
            Obj::from_raw(lean_apply_m(
                self.0.clone().into_raw(),
                all.len() as u32,
                all.as_mut_ptr(),
            ))
        };
        decode_est_out(r)
    }

    /// `f args`, a pure application (the arguments owned).
    pub fn apply(&self, args: Vec<Obj>) -> Obj {
        let mut all: Vec<*mut lean_object> = args.into_iter().map(Obj::into_raw).collect();
        // SAFETY: `lean_apply_m` consumes the closure reference and the arguments.
        unsafe {
            Obj::from_raw(lean_apply_m(
                self.0.clone().into_raw(),
                all.len() as u32,
                all.as_mut_ptr(),
            ))
        }
    }

    /// `f a`, allocating no argument vector (`lean_apply_1`).
    pub fn apply1(&self, a: Obj) -> Obj {
        // SAFETY: `lean_apply_1` consumes the closure reference and the argument.
        unsafe { Obj::from_raw(lean_apply_1(self.0.clone().into_raw(), a.into_raw())) }
    }

    /// `f a b` (`lean_apply_2`).
    pub fn apply2(&self, a: Obj, b: Obj) -> Obj {
        // SAFETY: `lean_apply_2` consumes the closure reference and the arguments.
        unsafe {
            Obj::from_raw(lean_apply_2(
                self.0.clone().into_raw(),
                a.into_raw(),
                b.into_raw(),
            ))
        }
    }

    /// `f a b c` (`lean_apply_3`).
    pub fn apply3(&self, a: Obj, b: Obj, c: Obj) -> Obj {
        // SAFETY: `lean_apply_3` consumes the closure reference and the arguments.
        unsafe {
            Obj::from_raw(lean_apply_3(
                self.0.clone().into_raw(),
                a.into_raw(),
                b.into_raw(),
                c.into_raw(),
            ))
        }
    }

    /// `f a b c d` (`lean_apply_4`).
    pub fn apply4(&self, a: Obj, b: Obj, c: Obj, d: Obj) -> Obj {
        // SAFETY: `lean_apply_4` consumes the closure reference and the arguments.
        unsafe {
            Obj::from_raw(lean_apply_4(
                self.0.clone().into_raw(),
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
    /// decodes and then encodes allocates no more than Lean does (spec 021 FR10).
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
/// spec 016 FR33): the value or exception, and the next state.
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
    let v = if r.is_exclusive() {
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
    eprintln!("slean: a Rust panic reached compiled Lean code through a closure: {msg}");
    std::process::abort()
}
