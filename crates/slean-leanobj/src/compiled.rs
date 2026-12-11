//! What Lean's compiled code does with objects, as documented helpers, so a port's code is plain
//! Rust that allocates exactly where the compiled module allocates (heartbeats count small
//! allocations; PORTING.md, "Write from the Lean source").
//!
//! - **Cells.** Lean's compiler reuses the cell of a constructor value it takes apart when that
//!   value is exclusive (`reset`/`reuse`): `{ s with f := v }`, `match r with | .ok a => .ok b`,
//!   `(a, b) ↦ (b, a)`. [`take`] splits a value into its fields and, when it was exclusive, its
//!   cell; [`build`] makes the next value in that cell, or allocates one when there is none. A
//!   port mirrors the compiled code by taking where the compiled code resets and building where it
//!   reuses (the generated C shows both: `lean_is_exclusive` before, `lean_ctor_set` into the
//!   reset cell after).
//! - **IO / EStateM results** (`EStateM.Result.ok a` tag 0, `.error e` tag 1, one field in
//!   Lean v4.36.0 since IO lost its world argument): [`io_ok`], [`io_error`], [`io_take`], and
//!   [`io_try!`] for `let x ← f` (an error result passes through unchanged, as compiled).
//! - **Monads as dictionaries.** Generic code (`[Monad m] [MonadError m]`) receives instance
//!   structures and calls their fields: [`Monad`], [`MonadExcept`] and [`MonadRef`] read those
//!   fields by position, and [`apply`] calls a closure (`lean_apply_n`), always passing the
//!   erased type arguments as `box(0)` like the compiled code.
//! - **Closures.** [`closure`] allocates a closure with fixed arguments (`lean_alloc_closure`);
//!   static ones are `statics::StaticClosure`.

use slean_rt::lean::*;
use std::ffi::c_void;

/// A Lean object pointer.
pub type O = *mut lean_object;

/// Takes the constructor value `o` (owned) apart, as compiled code does before rebuilding it: the
/// `N` fields come back as owned references, and the cell when `o` was exclusive (its fields then
/// moved out, so the cell must be rebuilt with [`build`] or freed with [`free`]). When `o` was
/// shared, the fields get new references and `o` is released.
///
/// # Safety
/// `o` must be a constructor object with at least `N` object fields.
pub unsafe fn take<const N: usize>(o: O) -> (Option<O>, [O; N]) {
    unsafe {
        let mut fields = [std::ptr::null_mut(); N];
        for (i, f) in fields.iter_mut().enumerate() {
            *f = lean_ctor_get(o, i as u32);
        }
        if lean_is_exclusive(o) {
            (Some(o), fields)
        } else {
            for f in fields {
                lean_inc(f);
            }
            lean_dec(o);
            (None, fields)
        }
    }
}

/// [`take`] when only some fields are used: the others (`keep[i] == false`) are released (when
/// `o` was exclusive) or never referenced (when shared), as compiled code does with `unused`
/// fields; their slots come back null.
///
/// # Safety
/// As [`take`].
pub unsafe fn take_some<const N: usize>(o: O, keep: [bool; N]) -> (Option<O>, [O; N]) {
    unsafe {
        let mut fields = [std::ptr::null_mut(); N];
        for (i, f) in fields.iter_mut().enumerate() {
            if keep[i] {
                *f = lean_ctor_get(o, i as u32);
            }
        }
        if lean_is_exclusive(o) {
            for i in (0..N).rev() {
                if !keep[i] {
                    lean_dec(lean_ctor_get(o, i as u32));
                }
            }
            (Some(o), fields)
        } else {
            for f in fields.iter().filter(|f| !f.is_null()) {
                lean_inc(*f);
            }
            lean_dec(o);
            (None, fields)
        }
    }
}

/// Builds the constructor `tag` with object `fields` (owned), in `cell` when there is one (a
/// cell from [`take`], whose size must fit), otherwise in a new allocation, as compiled code's
/// `reuse` / `reuseFailAlloc`.
///
/// # Safety
/// `cell` must come from taking a constructor with the same number of object fields and no
/// scalars.
pub unsafe fn build(cell: Option<O>, tag: u32, fields: &[O]) -> O {
    unsafe {
        let c = match cell {
            Some(c) => {
                if lean_ptr_tag(c) as u32 != tag {
                    lean_ctor_set_tag(c, tag as u8);
                }
                c
            }
            None => lean_alloc_ctor(tag, fields.len() as u32, 0),
        };
        for (i, f) in fields.iter().enumerate() {
            lean_ctor_set(c, i as u32, *f);
        }
        c
    }
}

/// A new constructor `tag` with object `fields` (owned): `lean_alloc_ctor` and `lean_ctor_set`.
///
/// # Safety
/// The fields must be valid owned references.
pub unsafe fn alloc(tag: u32, fields: &[O]) -> O {
    unsafe { build(None, tag, fields) }
}

/// Frees a cell from [`take`] that is not rebuilt (compiled code's `lean_del_object`).
///
/// # Safety
/// `cell` must come from [`take`] (its fields moved out).
pub unsafe fn free(cell: Option<O>) {
    if let Some(c) = cell {
        unsafe { lean_free_object(c) };
    }
}

/// `EStateM.Result.ok v` (an `IO` result): a new one-field constructor.
///
/// # Safety
/// `v` owned.
pub unsafe fn io_ok(v: O) -> O {
    unsafe { alloc(0, &[v]) }
}

/// `EStateM.Result.error e`.
///
/// # Safety
/// `e` owned.
pub unsafe fn io_error(e: O) -> O {
    unsafe { alloc(1, &[e]) }
}

/// An `IO` result (owned) taken apart: whether it is `ok`, its value or error (owned), and its
/// cell when it was exclusive (to build the next result in, see [`build`]).
///
/// # Safety
/// `r` must be an `IO` / `EStateM` result.
pub unsafe fn io_take(r: O) -> (bool, O, Option<O>) {
    unsafe {
        let ok = lean_obj_tag(r) == 0;
        let (cell, [v]) = take::<1>(r);
        (ok, v, cell)
    }
}

/// `let x ← f` in `IO` / `EStateM`: evaluates `$r` (an owned result); on an error returns it
/// from the enclosing function unchanged, otherwise yields the value (owned) and releases the
/// result cell. Use [`io_take`] instead where the compiled code reuses the cell.
#[macro_export]
macro_rules! io_try {
    ($r:expr) => {{
        let r = $r;
        if $crate::__lean::lean_io_result_is_error(r) {
            return r;
        }
        let v = $crate::__lean::lean_ctor_get(r, 0);
        $crate::__lean::lean_inc(v);
        $crate::__lean::lean_dec(r);
        v
    }};
}

/// A new closure of `f` (arity `arity`) with `fixed` arguments (owned).
///
/// # Safety
/// `f` must be a function taking `arity` boxed arguments.
pub unsafe fn closure(f: *const c_void, arity: u32, fixed: &[O]) -> O {
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, arity, fixed.len() as u32);
        for (i, a) in fixed.iter().enumerate() {
            lean_closure_set(c, i as u32, *a);
        }
        c
    }
}

/// Applies the closure `f` (owned) to `args` (owned), as `lean_apply_N`.
///
/// # Safety
/// `f` must be a closure (or a boxed function value) accepting the arguments.
pub unsafe fn apply(f: O, args: &[O]) -> O {
    unsafe {
        match args.len() {
            1 => lean_apply_1(f, args[0]),
            2 => lean_apply_2(f, args[0], args[1]),
            3 => lean_apply_3(f, args[0], args[1], args[2]),
            4 => lean_apply_4(f, args[0], args[1], args[2], args[3]),
            5 => lean_apply_5(f, args[0], args[1], args[2], args[3], args[4]),
            6 => lean_apply_6(f, args[0], args[1], args[2], args[3], args[4], args[5]),
            n => {
                let mut a = args.to_vec();
                lean_apply_n(f, n as u32, a.as_mut_ptr())
            }
        }
    }
}

/// The erased argument compiled code passes for types and instances it does not use (`box(0)`).
pub fn erased() -> O {
    lean_box(0)
}

/// A field of a structure value (borrowed), with a new reference (compiled code's projection
/// followed by `lean_inc` before a call that consumes it).
///
/// # Safety
/// `o` must be a constructor with more than `i` object fields.
pub unsafe fn field(o: O, i: u32) -> O {
    unsafe {
        let f = lean_ctor_get(o, i);
        lean_inc(f);
        f
    }
}

/// `Monad m` as compiled: `{ toApplicative, toBind }` with `toApplicative = { toFunctor, toPure,
/// toSeq, toSeqLeft, toSeqRight }`. Field readers return borrowed references.
pub struct Monad(pub O);

impl Monad {
    /// `bind : {α β} → m α → (α → m β) → m β` (apply with `erased(), erased(), x, f`).
    pub unsafe fn bind(&self) -> O {
        unsafe { lean_ctor_get(self.0, 1) }
    }

    /// `pure : {α} → α → m α` (apply with `erased(), a`).
    pub unsafe fn pure(&self) -> O {
        unsafe { lean_ctor_get(lean_ctor_get(self.0, 0), 1) }
    }

    /// `map : {α β} → (α → β) → m α → m β`.
    pub unsafe fn map(&self) -> O {
        unsafe { lean_ctor_get(lean_ctor_get(lean_ctor_get(self.0, 0), 0), 0) }
    }
}

/// `MonadExceptOf ε m` as compiled: `{ throw, tryCatch }`.
pub struct MonadExcept(pub O);

impl MonadExcept {
    /// `throw : {α} → ε → m α` (apply with `erased(), e`).
    pub unsafe fn throw(&self) -> O {
        unsafe { lean_ctor_get(self.0, 0) }
    }

    /// `tryCatch : {α} → m α → (ε → m α) → m α`.
    pub unsafe fn try_catch(&self) -> O {
        unsafe { lean_ctor_get(self.0, 1) }
    }
}

/// `MonadRef m` as compiled: `{ getRef, withRef }`.
pub struct MonadRef(pub O);

impl MonadRef {
    /// `getRef : m Syntax`.
    pub unsafe fn get_ref(&self) -> O {
        unsafe { lean_ctor_get(self.0, 0) }
    }

    /// `withRef : {α} → Syntax → m α → m α`.
    pub unsafe fn with_ref(&self) -> O {
        unsafe { lean_ctor_get(self.0, 1) }
    }
}

/// `MonadError m` (`class abbrev`: `{ toMonadExceptOf, toMonadRef, toAddErrorMessageContext }`).
pub struct MonadError(pub O);

impl MonadError {
    pub unsafe fn except(&self) -> MonadExcept {
        MonadExcept(unsafe { lean_ctor_get(self.0, 0) })
    }

    pub unsafe fn monad_ref(&self) -> MonadRef {
        MonadRef(unsafe { lean_ctor_get(self.0, 1) })
    }

    /// `AddErrorMessageContext.add : Syntax → MessageData → m (Syntax × MessageData)`.
    pub unsafe fn add_context(&self) -> O {
        unsafe { lean_ctor_get(self.0, 2) }
    }
}

// ---------------------------------------------------------------------------------------------
// The same on `ObjRef`s, for ports written with owned references (their drops release them).

use crate::obj::ObjRef;

/// [`take`]'s cell, owned: rebuilt by [`Cell::build`], or freed when dropped (the fields moved
/// out: compiled code's `lean_del_object`).
pub struct Cell(O);

impl Cell {
    /// A new cell for a constructor of `n` object fields, not yet built: compiled code's
    /// allocation of a constructor whose fields come later (a monadic function's `ok` result,
    /// say, which [`ret`] stands for).
    pub fn fresh(n: u32) -> Cell {
        // SAFETY: a fresh constructor; its fields are null until `build` sets them, and
        // dropping the cell frees it without reading them.
        unsafe {
            let c = lean_alloc_ctor(0, n, 0);
            for i in 0..n {
                lean_ctor_set(c, i, std::ptr::null_mut());
            }
            Cell(c)
        }
    }

    /// [`build`] in this cell: the constructor `tag` with `fields` (owned).
    pub fn build<const N: usize>(self, tag: u8, fields: [ObjRef; N]) -> ObjRef {
        let c = self.0;
        std::mem::forget(self);
        // SAFETY: a cell from taking a constructor with `N` object fields.
        unsafe {
            debug_assert_eq!(lean_ctor_num_objs(c) as usize, N);
            ObjRef::from_owned(build(Some(c), tag as u32, &fields.map(ObjRef::into_raw)))
        }
    }
}

impl Drop for Cell {
    fn drop(&mut self) {
        // SAFETY: its fields moved out.
        unsafe { lean_free_object(self.0) }
    }
}

/// [`take`] on a reference: the `N` object fields of the constructor `o`, owned, and its cell
/// when `o` was exclusive.
pub fn take_ref<const N: usize>(o: ObjRef) -> ([ObjRef; N], Option<Cell>) {
    // SAFETY: `o` is an owned constructor with at least `N` object fields (caller's contract,
    // as for `take`), and the fields come back owned.
    unsafe {
        let (cell, fields) = take::<N>(o.into_raw());
        (fields.map(|f| ObjRef::from_owned(f)), cell.map(Cell))
    }
}

/// [`build`] on references: the constructor `tag` with `fields` in `cell` when there is one,
/// otherwise in a new allocation.
pub fn build_ref<const N: usize>(cell: Option<Cell>, tag: u8, fields: [ObjRef; N]) -> ObjRef {
    match cell {
        Some(c) => c.build(tag, fields),
        None => ctor(tag, fields, 0),
    }
}

/// A new constructor `tag` with object `fields` (owned) and `scalars` zeroed bytes of scalar
/// fields.
pub fn ctor<const N: usize>(tag: u8, fields: [ObjRef; N], scalars: u32) -> ObjRef {
    // SAFETY: a fresh constructor of that shape, its fields owned.
    unsafe {
        let o = lean_alloc_ctor(tag as u32, N as u32, scalars);
        for (i, f) in fields.into_iter().enumerate() {
            lean_ctor_set(o, i as u32, f.into_raw());
        }
        for b in 0..scalars {
            lean_ctor_set_uint8(o, (N * 8) as u32 + b, 0);
        }
        ObjRef::from_owned(o)
    }
}

/// A constructor that Lean's code builds in a cell the port does not materialize (the `EStateM`
/// result of a call the port keeps in a Rust value, say, which Lean reuses when it is exclusive,
/// as it always is): the same object, with its heartbeat refunded, as Lean's reuse costs none.
pub fn ctor_in_lean_cell<const N: usize>(tag: u8, fields: [ObjRef; N]) -> ObjRef {
    let o = ctor(tag, fields, 0);
    crate::abi::set_heartbeats(crate::abi::heartbeats() - 1);
    o
}

/// `lean_box(n)` as a reference (a scalar: nothing counted).
pub fn boxed(n: usize) -> ObjRef {
    // SAFETY: a scalar.
    unsafe { ObjRef::from_owned(lean_box(n)) }
}

/// The constructor index of `o`: its tag, or its value when it is a boxed scalar.
pub fn tag(o: &ObjRef) -> u32 {
    // SAFETY: a valid object or scalar.
    unsafe { lean_obj_tag(o.raw()) }
}

// ---------------------------------------------------------------------------------------------
// `IO` / `EStateM` results on references: what monadic compiled code (`IO`, `CoreM`, `MetaM`,
// every `ReaderT`/`StateRefT` stack over `EIO`) does with the result of each call it makes.

/// A value a monadic call returned, with the result cell it came in when that was exclusive:
/// compiled code builds a later constructor of one field in it (its own result, often), and so
/// does a port through [`Cell::build`] / [`io_ok_in`]; dropping the cell frees it.
pub struct Got {
    pub value: ObjRef,
    pub cell: Option<Cell>,
}

/// An exception a monadic call threw, with its result cell: passed up unchanged, as compiled
/// code passes the callee's error result up (`io_result` rebuilds it in the same cell).
pub struct Thrown {
    pub exception: ObjRef,
    pub cell: Option<Cell>,
}

impl Thrown {
    /// A new exception thrown here (its result cell is allocated when the result is built).
    pub fn new(exception: ObjRef) -> Thrown {
        Thrown {
            exception,
            cell: None,
        }
    }
}

/// The outcome of a monadic computation in a port.
pub type M<T> = Result<T, Thrown>;

/// Takes the result (owned) of a call to compiled monadic code apart.
pub fn io_get(r: ObjRef) -> M<Got> {
    let ok = tag(&r) == 0;
    let ([v], cell) = take_ref::<1>(r);
    if ok {
        Ok(Got { value: v, cell })
    } else {
        Err(Thrown { exception: v, cell })
    }
}

/// [`io_get`] when the cell is not reused: the value, the cell freed (compiled code's
/// `lean_dec_ref_known` of the result after taking its field).
pub fn io_value(r: ObjRef) -> M<ObjRef> {
    io_get(r).map(|g| g.value)
}

/// `EStateM.Result.ok v` in `cell` when there is one (compiled code reusing a callee's result
/// cell), else in a new allocation.
pub fn io_ok_in(cell: Option<Cell>, v: ObjRef) -> ObjRef {
    build_ref(cell, 0, [v])
}

/// `return v` at the end of a compiled monadic function that has no cell to reuse: Lean allocates
/// the `ok` result here, which the caller then frees or reuses.
pub fn ret(v: ObjRef) -> M<Got> {
    Ok(Got {
        value: v,
        cell: Some(Cell::fresh(1)),
    })
}

/// `return v` in the result cell `cell` of an earlier call (compiled code's reuse), or a fresh
/// one when there is none.
pub fn ret_in(cell: Option<Cell>, v: ObjRef) -> M<Got> {
    Ok(Got {
        value: v,
        cell: Some(cell.unwrap_or_else(|| Cell::fresh(1))),
    })
}

impl Got {
    /// The port's entry-point result for this value: `ok` in its cell.
    pub fn into_result(self) -> ObjRef {
        io_ok_in(self.cell, self.value)
    }
}

/// An entry point's result: `ok` in the value's cell, or the error result in the exception's.
pub fn io_result_of(r: M<Got>) -> ObjRef {
    match r {
        Ok(g) => g.into_result(),
        Err(t) => build_ref(t.cell, 1, [t.exception]),
    }
}
