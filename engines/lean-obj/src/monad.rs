//! Monad handles (SAFETY.md section 3, spec 023).
//!
//! A compiled function in a Lean monad takes, after its own arguments, the contexts and state
//! cells the monad unfolds to (`MetaM := ReaderT Meta.Context (StateRefT Meta.State CoreM)`,
//! `CoreM := ReaderT Core.Context (StateRefT Core.State (EIO Exception))`). A handle borrows
//! them, one [`Layer`] per `ReaderT C (StateRefT S ·)`, over [`Io`].
//!
//! - Handles are not `Copy`: code passes `&mut` handles; a nested computation gets a reborrowed
//!   handle ([`MonadHandle::reborrow`], [`Layer::with_ctx`]); a layered handle reaches its inner
//!   layer through [`Layer::inner_mut`], so a borrow of an inner layer locks the whole handle.
//! - A layer's state leaves its cell only through a [`StateGuard`], which borrows the handle
//!   mutably: while it is alive nothing can call into Lean (every call takes the handle), so Lean
//!   code never sees the placeholder the cell holds meanwhile. The guard puts the state back when
//!   dropped, also during unwinding.
//! - [`Layer::with_state`] reads the state borrowed, without a new reference (a clone would make
//!   the next in-place update copy the whole state); its closure gets no handle.
//!
//! - A state slean keeps in a form of its own ([`Value::STATE`], spec 003 FR27: `grind`'s goal,
//!   `Sym`'s state) is taken up when a handle first uses its cell after Lean's code did, and its
//!   Lean fields are filled when Lean's code reads the cell ([`crate::states`]).
//!
//! The handles are generic over the context and state types, since the generated views that name
//! them depend on this crate; lean-types names the monads (`MetaM<'a>`, ...).

use crate::obj::{Obj, Value};
use crate::states::{alone, fill_state, take_up_state};
pub use slean_rt::cell_reads::Keeper;
use slean_rt::lean::{lean_dec, lean_is_st, lean_object, lean_ref_object, lean_st_mk_ref};
use slean_rt::object::{cell_get, cell_put, cell_take};
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ops::{Deref, DerefMut};

/// An `ST.Ref σ` cell holding an `S`, borrowed in place from the argument slot a compiled
/// caller passed it in (`repr(transparent)`, so `&StateCell<S>` points at that slot).
#[repr(transparent)]
pub struct StateCell<S: Value> {
    cell: Obj,
    _s: PhantomData<fn() -> S>,
}

impl<S: Value> StateCell<S> {
    #[inline]
    fn raw(&self) -> *mut lean_object {
        self.cell.as_raw()
    }

    /// Before slean's code uses the cell: the value in slean's form, for a type that has one.
    #[inline(always)]
    fn own(&self) {
        if S::STATE != 0 {
            // SAFETY: the cell holds an `S`, a state of kind `S::STATE`, and nothing borrows it: a
            // borrow of the value lives within `with`, whose function gets no handle.
            unsafe { slean_rt::states::own(self.raw(), S::STATE) }
        }
    }

    /// Whether the cell is one thread's.
    #[inline]
    fn is_st(&self) -> bool {
        // SAFETY: a live reference cell, whose header is readable.
        unsafe { lean_is_st(self.raw()) }
    }

    /// What was read from the cell, in slean's form: a shared cell's value is always in Lean's.
    #[inline]
    fn read(&self, v: S) -> S {
        if S::STATE != 0 && !self.is_st() {
            return take_up_state(v);
        }
        v
    }

    /// The state taken out until the guard drops; the guard's lifetime is the borrow of the
    /// handle that owns this cell (see [`Layer::state`]).
    fn guard(&self) -> StateGuard<'_, S> {
        self.own();
        // SAFETY: the cell holds an `S` and gives its reference to us; the placeholder it holds
        // until the guard puts the value back is unobservable, since every path into Lean takes a
        // handle over this cell and the guard borrows this one mutably (an export's own handle
        // exists only while Rust is inside a call into Lean).
        let v = S::from_obj(unsafe { Obj::from_raw(cell_take(self.raw())) });
        StateGuard {
            cell: self,
            val: ManuallyDrop::new(self.read(v)),
            taken: false,
            _h: PhantomData,
        }
    }

    #[inline]
    fn with<R>(&self, f: impl FnOnce(&S) -> R) -> R {
        let raw = self.raw();
        // A multi-threaded or persistent `ST.Ref` is read with a new reference instead.
        if !self.is_st() {
            return f(&self.get());
        }
        self.own();
        // SAFETY: a single-threaded `ST.Ref`'s value slot holds an `S`; it cannot change while the
        // handle is borrowed (writers need `&mut` to a handle over this cell), and `Obj` is
        // `repr(transparent)` over the pointer it holds.
        let v: &S = unsafe {
            let slot = &(*(raw as *mut lean_ref_object)).m_value;
            S::cast_ref(&*(slot as *const *mut lean_object as *const Obj))
        };
        f(v)
    }

    #[inline]
    fn get(&self) -> S {
        self.own();
        // SAFETY: `cell_get` returns a new reference to the cell's value, an `S`.
        self.read(S::from_obj(unsafe { Obj::from_raw(cell_get(self.raw())) }))
    }
}

/// The bottom of every monad stack: `EIO`, whose world token compiled code does not pass.
pub struct Io<'a>(PhantomData<&'a ()>);

impl Io<'_> {
    /// The `EIO` handle of code that runs in `IO` itself (a program's `main`): it has no context.
    #[inline]
    pub fn new() -> Self {
        Io(PhantomData)
    }
}

/// One `ReaderT C (StateRefT S Inner)` layer: a borrowed context, a borrowed state cell and the
/// inner layer.
pub struct Layer<'a, C: Value, S: Value, I> {
    ctx: &'a C,
    st: &'a StateCell<S>,
    inner: I,
}

/// What every handle provides: its arguments in compiled order (for the generated glue) and a
/// reborrow for nested computations.
/// A handle over `ReaderT C (EStateM E S)` (`MacroM`, spec 016): its context borrowed and
/// its state a value that each call into compiled Lean consumes and returns in its
/// `EStateM.Result`. `import!`'s `m..N value` slots go through it.
pub trait ValueStateHandle {
    /// The context, borrowed for the call.
    fn ctx_obj(&self) -> &Obj;
    /// The state, moved out for a call that consumes it.
    fn take_state_obj(&mut self) -> Obj;
    /// The next state, from the call's result.
    fn put_state_obj(&mut self, s: Obj);
}

pub trait MonadHandle {
    /// The number of trailing arguments a compiled function in this monad takes.
    const ARGS: usize;
    /// Bit `i` set: context argument `i` is an unboxed scalar in direct calls, which closure
    /// application passes boxed, like every other argument.
    const SCALARS: u64 = 0;
    /// Whether one of the monad's states can hold a state slean keeps in a form of its own
    /// ([`crate::states`]): its functions can then be given one, and answer one.
    const CARRIES: bool = false;
    /// The handle with a shorter lifetime.
    type Reborrowed<'b>: MonadHandle
    where
        Self: 'b;
    /// The same contexts and state cells, borrowed for `'b`.
    fn reborrow<'b>(&'b mut self) -> Self::Reborrowed<'b>;
    #[doc(hidden)]
    fn push_args(&self, out: &mut AbiArgs);
    /// The trailing arguments of a call into compiled Lean, for the tier-2 glue.
    #[doc(hidden)]
    #[inline]
    fn abi_args(&self) -> AbiArgs {
        let mut a = AbiArgs::new();
        self.push_args(&mut a);
        a
    }
}

/// The most trailing arguments a handle has: grind's `CommRingProofM` (13: `ProofM`'s reader and
/// state over `RingM`'s reader over `GoalM`'s 10).
const MAX_HANDLE_ARGS: usize = 16;

/// A handle's trailing arguments: borrowed raw pointers, for the tier-2 glue only.
#[doc(hidden)]
pub struct AbiArgs {
    buf: [*mut lean_object; MAX_HANDLE_ARGS],
    len: usize,
}

impl AbiArgs {
    #[doc(hidden)]
    #[inline]
    pub fn new() -> AbiArgs {
        AbiArgs {
            buf: [std::ptr::null_mut(); MAX_HANDLE_ARGS],
            len: 0,
        }
    }
    #[doc(hidden)]
    #[inline]
    pub fn as_slice(&self) -> &[*mut lean_object] {
        &self.buf[..self.len]
    }
    fn push(&mut self, p: *mut lean_object) {
        self.buf[self.len] = p;
        self.len += 1;
    }
}

impl Default for AbiArgs {
    fn default() -> Self {
        AbiArgs::new()
    }
}

/// Building a handle from the trailing arguments of a call from compiled Lean (the tier-2
/// export glue and closure trampolines).
pub trait FromArgs<'a>: Sized {
    /// # Safety
    /// `slots` holds the monad's trailing arguments in compiled order (at least `ARGS` of them),
    /// valid objects of the context and state-cell types, alive and unchanged while the handle
    /// is used.
    #[doc(hidden)]
    unsafe fn from_args(slots: &'a [*mut lean_object]) -> Self;
}

impl MonadHandle for Io<'_> {
    const ARGS: usize = 0;
    type Reborrowed<'b>
        = Io<'b>
    where
        Self: 'b;
    fn reborrow<'b>(&'b mut self) -> Io<'b> {
        Io(PhantomData)
    }
    fn push_args(&self, _: &mut AbiArgs) {}
}

impl<'a> FromArgs<'a> for Io<'a> {
    unsafe fn from_args(_: &'a [*mut lean_object]) -> Self {
        Io(PhantomData)
    }
}

impl<'a, C: Value, S: Value, I: MonadHandle> MonadHandle for Layer<'a, C, S, I> {
    const ARGS: usize = 2 + I::ARGS;
    const SCALARS: u64 = I::SCALARS << 2;
    const CARRIES: bool = S::CARRIES || I::CARRIES;
    type Reborrowed<'b>
        = Layer<'b, C, S, I::Reborrowed<'b>>
    where
        Self: 'b;
    #[inline]
    fn reborrow<'b>(&'b mut self) -> Self::Reborrowed<'b> {
        Layer {
            ctx: self.ctx,
            st: self.st,
            inner: self.inner.reborrow(),
        }
    }
    #[inline]
    fn push_args(&self, out: &mut AbiArgs) {
        out.push(self.ctx.as_obj().as_raw());
        out.push(self.st.raw());
        self.inner.push_args(out);
    }
}

impl<'a, C: Value, S: Value, I: FromArgs<'a>> FromArgs<'a> for Layer<'a, C, S, I> {
    unsafe fn from_args(slots: &'a [*mut lean_object]) -> Self {
        assert!(slots.len() >= 2, "monad handle: missing context arguments");
        // SAFETY: the caller's contract: `slots[0]` is a `C`, `slots[1]` an `ST.Ref` of an `S`,
        // both alive for `'a`; `Obj` and `StateCell` are `repr(transparent)` over the pointer.
        unsafe {
            Layer {
                ctx: C::cast_ref(&*(&slots[0] as *const *mut lean_object as *const Obj)),
                st: &*(&slots[1] as *const *mut lean_object as *const StateCell<S>),
                inner: I::from_args(&slots[2..]),
            }
        }
    }
}

impl<'a, C: Value, S: Value> Layer<'a, C, S, Io<'a>> {
    /// `(x ctx).run init` from Rust code already running in `IO` (an exported `IO` function or
    /// lambda, which receives no handle; `CoreM.toIO`): as [`Layer::run`], over an `Io` handle made
    /// here, which carries nothing since `IO` actions pass no world token.
    #[inline]
    pub fn run_io<R>(
        ctx: &C,
        init: S,
        f: impl for<'b> FnOnce(&mut Layer<'b, C, S, Io<'b>>) -> R,
    ) -> (R, S) {
        let cell = mk_ref(init);
        let r = {
            let mut layer = Layer {
                ctx,
                st: &cell,
                inner: Io(PhantomData),
            };
            alone(S::CARRIES, || f(&mut layer))
        };
        let s = cell.get();
        (r, s)
    }
}

impl<'a, C: Value, S: Value, I: MonadHandle> Layer<'a, C, S, I> {
    /// `(x ctx).run init` from the inner monad (a `ReaderT C (StateRefT S I)` computation run
    /// from `I`, as `ParenthesizerM`/`FormatterM` from `CoreM`): `f` runs on a layer over `ctx`,
    /// a fresh `ST.Ref` holding `init` and `inner`, then `f`'s result and the final state
    /// (spec 023 FR21). The reference is released when `run` returns or `f` unwinds.
    #[inline]
    pub fn run<R>(
        ctx: &C,
        init: S,
        inner: I,
        f: impl for<'b> FnOnce(&mut Layer<'b, C, S, I>) -> R,
    ) -> (R, S) {
        let cell = mk_ref(init);
        let r = {
            let mut layer = Layer {
                ctx,
                st: &cell,
                inner,
            };
            alone(S::CARRIES, || f(&mut layer))
        };
        let s = cell.get();
        (r, s)
    }

    /// The context, borrowed for the handle's lifetime.
    #[inline]
    pub fn ctx(&self) -> &'a C {
        self.ctx
    }

    /// The inner layer (`MetaM`'s `CoreM`), reborrowed: borrowing it locks this handle.
    #[inline]
    pub fn inner_mut(&mut self) -> &mut I {
        &mut self.inner
    }

    /// The inner layer, for reading its context or state.
    #[inline]
    pub fn inner(&self) -> &I {
        &self.inner
    }

    /// Runs `f` with the context replaced by `ctx` (`withReader`): the same state cells, the
    /// inner layer reborrowed.
    #[inline]
    pub fn with_ctx<'b, R>(
        &'b mut self,
        ctx: &'b C,
        f: impl FnOnce(&mut Layer<'b, C, S, I::Reborrowed<'b>>) -> R,
    ) -> R {
        let mut m = Layer {
            ctx,
            st: self.st,
            inner: self.inner.reborrow(),
        };
        f(&mut m)
    }

    /// This handle with the context replaced by `ctx` (`withReader`), as [`Layer::with_ctx`]
    /// without the closure: for an outer layer over it ([`Layer::map_inner`]), such as a
    /// `CompilerM` whose `CoreM` runs at a new recursion depth.
    #[inline]
    pub fn reborrow_with_ctx<'b>(&'b mut self, ctx: &'b C) -> Layer<'b, C, S, I::Reborrowed<'b>> {
        Layer {
            ctx,
            st: self.st,
            inner: self.inner.reborrow(),
        }
    }

    /// This handle with the context replaced by `ctx`, reborrowed (the value form of
    /// [`Layer::with_ctx`], for building an inner layer of [`Layer::with_inner`]).
    #[inline]
    pub fn rebind<'b>(&'b mut self, ctx: &'b C) -> Layer<'b, C, S, I::Reborrowed<'b>> {
        Layer {
            ctx,
            st: self.st,
            inner: self.inner.reborrow(),
        }
    }

    /// Runs `f` with the inner layer replaced by `inner` (an inner context change seen from this
    /// layer, as `MetaM`'s `withTheReader Core.Context`), built from this handle's inner layer.
    #[inline]
    pub fn with_inner<'b, J: MonadHandle, R>(
        &'b mut self,
        inner: impl FnOnce(&'b mut I) -> J,
        f: impl FnOnce(&mut Layer<'b, C, S, J>) -> R,
    ) -> R {
        let inner = inner(&mut self.inner);
        let mut m = Layer {
            ctx: self.ctx,
            st: self.st,
            inner,
        };
        f(&mut m)
    }

    /// The value form of [`Layer::with_inner`]: this handle with its inner layer replaced by one
    /// built from it (an inner context change seen from an outer layer, two layers up: `TacticM`
    /// running with a new `MetaM` context).
    #[inline]
    pub fn map_inner<'b, J: MonadHandle>(
        &'b mut self,
        inner: impl FnOnce(&'b mut I) -> J,
    ) -> Layer<'b, C, S, J> {
        Layer {
            ctx: self.ctx,
            st: self.st,
            inner: inner(&mut self.inner),
        }
    }

    /// The state, taken out of its cell until the guard drops (also during unwinding). The guard
    /// borrows the handle mutably, so nothing calls into Lean meanwhile.
    ///
    /// spec 003 FR6: using the handle (as every call into Lean does) while a guard is held does
    /// not compile:
    ///
    /// ```compile_fail
    /// use lean_obj::Obj;
    /// use lean_obj::monad::{Io, Layer};
    /// fn call_into_lean(_m: &mut Layer<'_, Obj, Obj, Io<'_>>) {}
    /// fn f(m: &mut Layer<'_, Obj, Obj, Io<'_>>) {
    ///     let guard = m.state();
    ///     call_into_lean(m);
    ///     drop(guard);
    /// }
    /// ```
    #[inline]
    pub fn state(&mut self) -> StateGuard<'_, S> {
        self.st.guard()
    }

    /// Reads the state borrowed (no new reference). `f` gets no handle, so it cannot call into
    /// Lean, which alone could replace the value meanwhile.
    #[inline]
    pub fn with_state<R>(&self, f: impl FnOnce(&S) -> R) -> R {
        self.st.with(f)
    }

    /// The state with a new reference. Prefer [`Layer::with_state`]: the extra reference makes
    /// the next update copy the whole state.
    #[inline]
    pub fn get_state(&self) -> S {
        self.st.get()
    }

    /// The address of the layer's `ST.Ref`: the same for every handle over the same state (an
    /// export's handle over the reference a compiled caller passed included), so Rust state kept
    /// beside a run can be found from any of its handles.
    #[inline]
    pub fn state_addr(&self) -> usize {
        self.st.cell.addr()
    }

    /// The layer's state reference itself (a new reference to the same `ST.Ref`), for
    /// `liftWith`'s `run`: a closure that captures it and the context re-enters this layer later
    /// with [`Layer::with_state_ref`], its updates landing in the same cell.
    #[inline]
    pub fn state_ref(&self) -> LeanRef<S> {
        LeanRef {
            cell: StateCell {
                cell: self.st.cell.clone(),
                _s: PhantomData,
            },
        }
    }

    /// `x ctx r` from the inner monad over an existing state reference `r` (`liftWith`'s `run`):
    /// `f` runs on a layer over `ctx`, `r` and `inner`, and its state updates stay in `r`.
    #[inline]
    pub fn with_state_ref<'b, R>(
        ctx: &'b C,
        r: &'b LeanRef<S>,
        inner: I,
        f: impl FnOnce(&mut Layer<'b, C, S, I>) -> R,
    ) -> R {
        let mut layer = Layer {
            ctx,
            st: &r.cell,
            inner,
        };
        f(&mut layer)
    }
}

/// A layer's state taken out of its cell; put back when the guard drops.
pub struct StateGuard<'h, S: Value> {
    cell: &'h StateCell<S>,
    val: ManuallyDrop<S>,
    /// Set while [`StateGuard::update`] has moved the value out: a panic in its function leaves
    /// no value to put back, and the process aborts instead of letting Lean see the placeholder.
    taken: bool,
    _h: PhantomData<&'h mut ()>,
}

impl<S: Value> StateGuard<'_, S> {
    /// `s ← f s`, keeping the state exclusive so that functional updates reuse it in place.
    #[inline]
    pub fn update(&mut self, f: impl FnOnce(S) -> S) {
        // (a function of a user's in `f` that ends with an error would leave the placeholder)
        let _held = slean_base::sync::holding();
        self.taken = true;
        // SAFETY: `val` holds a value (`taken` was false); it is replaced below before anything
        // reads it, and a panic in `f` is caught by `Drop` through `taken`.
        let v = unsafe { ManuallyDrop::take(&mut self.val) };
        self.val = ManuallyDrop::new(f(v));
        self.taken = false;
    }

    /// Replaces the state with `v`.
    #[inline]
    pub fn set(&mut self, v: S) {
        self.update(|_| v);
    }
}

impl<S: Value> Deref for StateGuard<'_, S> {
    type Target = S;
    #[inline]
    fn deref(&self) -> &S {
        &self.val
    }
}

impl<S: Value> DerefMut for StateGuard<'_, S> {
    #[inline]
    fn deref_mut(&mut self) -> &mut S {
        &mut self.val
    }
}

impl<S: Value> Drop for StateGuard<'_, S> {
    fn drop(&mut self) {
        if self.taken {
            // A panic inside `update`: the cell holds a placeholder that Lean must never read.
            slean_os::abort();
        }
        // SAFETY: `val` holds the value (`taken` is false) and is not used afterwards; the cell
        // takes its reference.
        unsafe {
            let mut v = ManuallyDrop::take(&mut self.val);
            if S::STATE != 0 && !self.cell.is_st() {
                v = fill_state(v);
            }
            lean_dec(cell_put(self.cell.raw(), v.into_obj().into_raw()));
        }
    }
}

/// A `ReaderT C Inner` layer without a state cell (`GrindM`'s `ReaderT MethodsRef`): one
/// argument, the borrowed context, before the inner layer's.
pub struct ReaderLayer<'a, C: Value, I> {
    ctx: &'a C,
    inner: I,
}

/// A `StateRefT S Inner` layer without a context (`GoalM := StateRefT Goal GrindM`): one
/// argument, the borrowed state cell, before the inner layer's.
pub struct StateLayer<'a, S: Value, I> {
    st: &'a StateCell<S>,
    inner: I,
}

impl<'a, C: Value, I: MonadHandle> MonadHandle for ReaderLayer<'a, C, I> {
    const ARGS: usize = 1 + I::ARGS;
    const SCALARS: u64 = I::SCALARS << 1;
    const CARRIES: bool = I::CARRIES;
    type Reborrowed<'b>
        = ReaderLayer<'b, C, I::Reborrowed<'b>>
    where
        Self: 'b;
    #[inline]
    fn reborrow<'b>(&'b mut self) -> Self::Reborrowed<'b> {
        ReaderLayer {
            ctx: self.ctx,
            inner: self.inner.reborrow(),
        }
    }
    #[inline]
    fn push_args(&self, out: &mut AbiArgs) {
        out.push(self.ctx.as_obj().as_raw());
        self.inner.push_args(out);
    }
}

impl<'a, C: Value, I: FromArgs<'a>> FromArgs<'a> for ReaderLayer<'a, C, I> {
    unsafe fn from_args(slots: &'a [*mut lean_object]) -> Self {
        assert!(!slots.is_empty(), "monad handle: missing context argument");
        // SAFETY: the caller's contract: `slots[0]` is a `C` alive for `'a`; `Obj` is
        // `repr(transparent)` over the pointer.
        unsafe {
            ReaderLayer {
                ctx: C::cast_ref(&*(&slots[0] as *const *mut lean_object as *const Obj)),
                inner: I::from_args(&slots[1..]),
            }
        }
    }
}

impl<'a, C: Value, I: MonadHandle> ReaderLayer<'a, C, I> {
    /// A reader layer of context `ctx` over `inner` (`ReaderT.run x ctx` for an `x` of the outer
    /// monad, run from the inner one).
    #[inline]
    pub fn new(ctx: &'a C, inner: I) -> Self {
        ReaderLayer { ctx, inner }
    }
    /// The context, borrowed for the handle's lifetime.
    #[inline]
    pub fn ctx(&self) -> &'a C {
        self.ctx
    }
    #[inline]
    pub fn inner_mut(&mut self) -> &mut I {
        &mut self.inner
    }
    #[inline]
    pub fn inner(&self) -> &I {
        &self.inner
    }
    /// Runs `f` with the context replaced by `ctx` (`withReader`).
    #[inline]
    pub fn with_ctx<'b, R>(
        &'b mut self,
        ctx: &'b C,
        f: impl FnOnce(&mut ReaderLayer<'b, C, I::Reborrowed<'b>>) -> R,
    ) -> R {
        let mut m = ReaderLayer {
            ctx,
            inner: self.inner.reborrow(),
        };
        f(&mut m)
    }
    /// This handle with its inner layer replaced by `f`'s (as [`Layer::map_inner`]).
    #[inline]
    pub fn map_inner<'b, J: MonadHandle>(
        &'b mut self,
        f: impl FnOnce(&'b mut I) -> J,
    ) -> ReaderLayer<'b, C, J> {
        ReaderLayer {
            ctx: self.ctx,
            inner: f(&mut self.inner),
        }
    }
}

impl<'a, S: Value, I: MonadHandle> MonadHandle for StateLayer<'a, S, I> {
    const ARGS: usize = 1 + I::ARGS;
    const SCALARS: u64 = I::SCALARS << 1;
    const CARRIES: bool = S::CARRIES || I::CARRIES;
    type Reborrowed<'b>
        = StateLayer<'b, S, I::Reborrowed<'b>>
    where
        Self: 'b;
    #[inline]
    fn reborrow<'b>(&'b mut self) -> Self::Reborrowed<'b> {
        StateLayer {
            st: self.st,
            inner: self.inner.reborrow(),
        }
    }
    #[inline]
    fn push_args(&self, out: &mut AbiArgs) {
        out.push(self.st.raw());
        self.inner.push_args(out);
    }
}

impl<'a, S: Value, I: FromArgs<'a>> FromArgs<'a> for StateLayer<'a, S, I> {
    unsafe fn from_args(slots: &'a [*mut lean_object]) -> Self {
        assert!(!slots.is_empty(), "monad handle: missing state argument");
        // SAFETY: the caller's contract: `slots[0]` is an `ST.Ref` of an `S` alive for `'a`;
        // `StateCell` is `repr(transparent)` over the pointer.
        unsafe {
            StateLayer {
                st: &*(&slots[0] as *const *mut lean_object as *const StateCell<S>),
                inner: I::from_args(&slots[1..]),
            }
        }
    }
}

impl<'a, S: Value, I: MonadHandle> StateLayer<'a, S, I> {
    #[inline]
    pub fn inner_mut(&mut self) -> &mut I {
        &mut self.inner
    }
    #[inline]
    pub fn inner(&self) -> &I {
        &self.inner
    }
    /// The state, taken out of its cell until the guard drops (as [`Layer::state`]).
    #[inline]
    pub fn state(&mut self) -> StateGuard<'_, S> {
        self.st.guard()
    }
    /// Reads the state borrowed (as [`Layer::with_state`]).
    #[inline]
    pub fn with_state<R>(&self, f: impl FnOnce(&S) -> R) -> R {
        self.st.with(f)
    }
    /// The state with a new reference (as [`Layer::get_state`]).
    #[inline]
    pub fn get_state(&self) -> S {
        self.st.get()
    }
    /// The layer's state reference itself (as [`Layer::state_ref`]).
    #[inline]
    pub fn state_ref(&self) -> LeanRef<S> {
        LeanRef {
            cell: StateCell {
                cell: self.st.cell.clone(),
                _s: PhantomData,
            },
        }
    }
    /// This handle with its inner layer replaced by `f`'s (as [`Layer::map_inner`]).
    #[inline]
    pub fn map_inner<'b, J: MonadHandle>(
        &'b mut self,
        f: impl FnOnce(&'b mut I) -> J,
    ) -> StateLayer<'b, S, J> {
        StateLayer {
            st: self.st,
            inner: f(&mut self.inner),
        }
    }

    /// `StateRefT.run x init`, run from the inner monad (`GoalM.run goal x` from `GrindM`): a
    /// fresh `ST.Ref` holding `init`, `f` run on a layer over it and `inner`, then `f`'s result
    /// and the final state. The layer borrows the ref only for the duration of `f`; the ref
    /// belongs to a local owner, released when `run` returns or `f` unwinds.
    #[inline]
    pub fn run<R>(
        init: S,
        inner: I,
        f: impl for<'b> FnOnce(&mut StateLayer<'b, S, I>) -> R,
    ) -> (R, S) {
        let cell = mk_ref(init);
        let r = {
            let mut layer = StateLayer { st: &cell, inner };
            alone(S::CARRIES, || f(&mut layer))
        };
        let s = cell.get();
        (r, s)
    }
}

/// A fresh single-threaded `ST.Ref` holding `init` (`ST.mkRef`), owned by the cell: released
/// when it drops, on unwind too.
#[inline]
fn mk_ref<S: Value>(init: S) -> StateCell<S> {
    StateCell {
        // SAFETY: `lean_st_mk_ref` takes `init`'s reference and returns a new single-threaded
        // `ST.Ref` holding it, whose one reference the cell owns.
        cell: unsafe { Obj::from_raw(lean_st_mk_ref(init.into_obj().into_raw())) },
        _s: PhantomData,
    }
}

/// A Lean `IO.Ref`/`ST.Ref` holding a `T`, owned (spec 023 FR22): a builtin reference (a
/// `builtin_initialize r : IO.Ref T`, an `Obj` global such as `PARSER_ALIASES_REF`) or a new
/// one ([`LeanRef::alloc`]), read and written as `ST.Ref.get`, `set` and `modify` do.
pub struct LeanRef<T: Value> {
    cell: StateCell<T>,
}

impl<T: Value> LeanRef<T> {
    /// The reference `obj` is, or `None` when it is not an `ST.Ref` object.
    #[inline]
    pub fn new(obj: Obj) -> Option<Self> {
        (obj.tag() == Some(slean_rt::lean::LeanRef as u8)).then(|| LeanRef {
            cell: StateCell {
                cell: obj,
                _s: PhantomData,
            },
        })
    }

    /// `IO.mkRef init`.
    #[inline]
    pub fn alloc(init: T) -> Self {
        LeanRef { cell: mk_ref(init) }
    }

    /// `ST.Ref.get`: the value, with a new reference.
    #[inline]
    pub fn get(&self) -> T {
        self.is_reached();
        self.cell.get()
    }

    /// A shared reference holds what others put there, which no list of a step's has (spec 027 FR75).
    #[inline(always)]
    fn is_reached(&self) {
        if slean_base::step::now() != 0 && !self.cell.is_st() {
            slean_base::step::reaches(self.cell.cell.addr());
        }
    }

    /// `ST.Ref.set`.
    #[inline]
    pub fn set(&self, v: T) {
        self.is_reached();
        self.cell.guard().set(v);
    }

    /// `ST.Ref.modify f`: the value taken out of the reference while `f` runs (so that `f`
    /// updates it in place when it is exclusive), then replaced by `f`'s result.
    #[inline]
    pub fn modify(&self, f: impl FnOnce(T) -> T) {
        self.is_reached();
        self.cell.guard().update(f);
    }

    /// The reference object.
    #[inline]
    pub fn as_obj(&self) -> &Obj {
        &self.cell.cell
    }

    /// What's in the reference, while nobody else can read or write it: `f` says what it holds from there on, if that's something else. (`at_once`: `f` isn't asked where somebody else is at it right now.)
    pub fn exchange(&self, at_once: bool, f: impl FnOnce(&Obj) -> Option<T>) {
        let f = |was| {
            // SAFETY: the value that was taken out of the cell, which is live until `f` is through.
            let was = core::mem::ManuallyDrop::new(unsafe { Obj::from_raw(was) });
            f(&was).map(|now| now.into_obj().into_raw())
        };
        // SAFETY: a live `ST.Ref`, and an owned `T` that goes into it.
        unsafe { slean_rt::object::cell_exchange(self.as_obj().as_raw(), at_once, f) }
    }

    /// spec 017 FR72: the reference is `by`'s, which may keep what Lean code should find in it elsewhere, or in
    /// a form of its own: `settle`, one function per keeper for the whole process, is called with the
    /// reference before compiled Lean code reads or writes it, puts that in and says so
    /// ([`LeanRef::settled`]). Rust code reads and writes the reference as it is.
    pub fn unsettled(&self, by: Keeper, settle: fn(&Obj)) {
        use slean_base::sync::OnceLock;
        fn of(by: Keeper) -> &'static OnceLock<fn(&Obj)> {
            static BUILTIN_ENTRIES: OnceLock<fn(&Obj)> = OnceLock::new();
            static REALIZED_VALUES: OnceLock<fn(&Obj)> = OnceLock::new();
            match by {
                Keeper::BuiltinEntries => &BUILTIN_ENTRIES,
                Keeper::RealizedValues => &REALIZED_VALUES,
            }
        }
        fn call(by: Keeper, r: *mut lean_object) {
            if let Some(settle) = of(by).get() {
                // SAFETY: the live reference compiled code reads or writes, borrowed for the call.
                settle(unsafe { crate::ffi::borrow::<Obj>(&r) });
            }
        }
        let _ = of(by).set(settle);
        // SAFETY: a live reference cell, this value's own.
        unsafe { slean_rt::cell_reads::unsettled(self.cell.raw(), by, call) }
    }

    /// The reference holds what Lean code should find there, `by`'s part of it ([`LeanRef::unsettled`]).
    #[inline]
    pub fn settled(&self, by: Keeper) {
        // SAFETY: a live reference cell, this value's own.
        unsafe { slean_rt::cell_reads::settled(self.cell.raw(), by) }
    }

    /// Whether the reference is `by`'s still ([`LeanRef::unsettled`]).
    #[inline]
    pub fn is_unsettled(&self, by: Keeper) -> bool {
        // SAFETY: a live reference cell, this value's own.
        unsafe { slean_rt::cell_reads::is_unsettled(self.cell.raw(), by) }
    }

    /// `StateRefT` over this reference: `f` on a layer whose state is this `ST.Ref` and whose
    /// inner monad is `inner`, as a computation closing over its state's reference runs (a
    /// simproc over its cache's `ST.Ref`). The reference keeps the state afterwards.
    #[inline]
    pub fn with_layer<I: MonadHandle, R>(
        &self,
        inner: I,
        f: impl for<'b> FnOnce(&mut StateLayer<'b, T, I>) -> R,
    ) -> R {
        let mut layer = StateLayer {
            st: &self.cell,
            inner,
        };
        f(&mut layer)
    }
}

/// A scalar a monad layer passes as one argument word (a `uint8_t` in C: an enumeration's
/// representation).
pub trait ScalarArg: Copy {
    fn to_word(self) -> usize;
    /// The value of an argument word, whose bits above the scalar's width C leaves undefined.
    fn from_word(w: usize) -> Self;
}

impl ScalarArg for u8 {
    fn to_word(self) -> usize {
        self as usize
    }
    fn from_word(w: usize) -> Self {
        w as u8
    }
}

/// A `ReaderT T Inner` layer whose context is a scalar the compiled code passes unboxed
/// (`Cutsat.SearchM := ReaderT Search.Kind (StateRefT Search.State GoalM)`, an enumeration): one
/// argument, the value, before the inner layer's (spec 016).
pub struct ScalarReaderLayer<T: ScalarArg, I> {
    val: T,
    inner: I,
}

impl<T: ScalarArg, I: MonadHandle> MonadHandle for ScalarReaderLayer<T, I> {
    const ARGS: usize = 1 + I::ARGS;
    const SCALARS: u64 = 1 | (I::SCALARS << 1);
    const CARRIES: bool = I::CARRIES;
    type Reborrowed<'b>
        = ScalarReaderLayer<T, I::Reborrowed<'b>>
    where
        Self: 'b;
    #[inline]
    fn reborrow<'b>(&'b mut self) -> Self::Reborrowed<'b> {
        ScalarReaderLayer {
            val: self.val,
            inner: self.inner.reborrow(),
        }
    }
    #[inline]
    fn push_args(&self, out: &mut AbiArgs) {
        // The value as a word: never dereferenced.
        out.push(self.val.to_word() as *mut lean_object);
        self.inner.push_args(out);
    }
}

impl<'a, T: ScalarArg, I: FromArgs<'a>> FromArgs<'a> for ScalarReaderLayer<T, I> {
    unsafe fn from_args(slots: &'a [*mut lean_object]) -> Self {
        assert!(
            !slots.is_empty(),
            "monad handle: missing scalar context argument"
        );
        ScalarReaderLayer {
            val: T::from_word(slots[0] as usize),
            // SAFETY: the caller's contract, for the inner layer's arguments.
            inner: unsafe { I::from_args(&slots[1..]) },
        }
    }
}

impl<T: ScalarArg, I: MonadHandle> ScalarReaderLayer<T, I> {
    /// A scalar reader layer of value `val` over `inner` (`ReaderT.run x val` for an `x` of the
    /// outer monad, run from the inner one).
    #[inline]
    pub fn new(val: T, inner: I) -> Self {
        ScalarReaderLayer { val, inner }
    }
    /// This handle with its inner layer replaced by `f`'s (as [`Layer::map_inner`]).
    #[inline]
    pub fn map_inner<'b, J: MonadHandle>(
        &'b mut self,
        f: impl FnOnce(&'b mut I) -> J,
    ) -> ScalarReaderLayer<T, J> {
        ScalarReaderLayer {
            val: self.val,
            inner: f(&mut self.inner),
        }
    }
    /// The context.
    #[inline]
    pub fn val(&self) -> T {
        self.val
    }
    #[inline]
    pub fn inner_mut(&mut self) -> &mut I {
        &mut self.inner
    }
    #[inline]
    pub fn inner(&self) -> &I {
        &self.inner
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016: a scalar reader's value round-trips through its argument word, and the bits
    /// above its width (undefined in a C `uint8_t` argument) are ignored.
    #[test]
    fn scalar_args_ignore_upper_bits() {
        assert_eq!(<u8 as ScalarArg>::from_word(0xABCD_0001), 1);
        assert_eq!(
            <u8 as ScalarArg>::from_word(<u8 as ScalarArg>::to_word(7)),
            7
        );
    }

    /// spec 023 FR17: a call passes all of the handle's context arguments, for the deepest handle
    /// too (grind's `CommRingProofM`, 13 of them, overflowed a 12-slot buffer).
    #[test]
    fn abi_args_hold_the_deepest_handle() {
        let mut a = AbiArgs::new();
        for _ in 0..13 {
            a.push(std::ptr::null_mut());
        }
        assert_eq!(a.as_slice().len(), 13);
    }

    /// spec 016: a scalar reader passes its value as the raw word and marks its slot in
    /// `SCALARS`, so that a closure application (`Closure::call`) boxes it exactly once.
    #[test]
    fn a_scalar_readers_value_is_a_raw_word_boxed_once_in_closures() {
        let m = ScalarReaderLayer::new(1u8, Io(PhantomData));
        let mut direct = AbiArgs::new();
        m.push_args(&mut direct);
        assert_eq!(direct.as_slice(), &[1usize as *mut lean_object]);
        assert_eq!(
            <ScalarReaderLayer<u8, Io<'static>> as MonadHandle>::SCALARS,
            1
        );
    }
}
