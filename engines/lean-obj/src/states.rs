//! spec 003 FR27: the states slean keeps in a form of its own, where they pass between slean's code and
//! Lean's.
//!
//! `grind`'s goal and `Sym`'s state hold maps that slean keeps in structures of its own; their Lean
//! fields are filled only for Lean's code: compiled, interpreted, or made at run time from a user's
//! declarations. Such a state reaches Lean's code in three ways:
//!
//! - In its monad's reference cell: filled when slean's code calls Lean's ([`calling`]) and when one of
//!   slean's exports returns to it ([`entered`]). A cell Lean's code has from elsewhere (another
//!   monad's, captured by a closure) is filled when it reads it (`slean_rt::states`).
//! - As an argument of a closure whose code isn't slean's ([`calling`]).
//! - As a result: of one of slean's exports ([`result`]), or of a closure slean made that Lean's code
//!   applies. Where slean's own code runs alone ([`alone`]), these stay as they are.
//!
//! The other way needs no place of its own: slean's code looks at a state's fields before it reads its
//! own structures ([`StateForm::take_up`]).

use crate::monad::MonadHandle;
use crate::obj::{Kind, Obj, Value};
use slean_base::sync::OnceLock;
use slean_rt::lean::{LeanRef, lean_is_scalar, lean_object, lean_ptr_tag};
use slean_rt::states;
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};

/// How a state (of kind [`Value::STATE`]) passes between slean's form and Lean's, registered at
/// start-up.
pub trait StateForm {
    type State: Value;
    /// The state with every field as Lean's code would have it.
    fn fill(s: Self::State) -> Self::State;
    /// The state with slean's own structures as its fields say, where Lean's code may have changed
    /// them.
    fn take_up(s: Self::State) -> Self::State;
}

/// Registers `F` ([`StateForm`]).
pub fn register_state<F: StateForm>() {
    /// Calls `f` on an owned state.
    fn call<S: Value>(f: fn(S) -> S, o: *mut lean_object) -> *mut lean_object {
        // SAFETY: the runtime hands over an owned state of the kind it was registered for, an `S`.
        f(S::from_obj(unsafe { Obj::from_raw(o) }))
            .into_obj()
            .into_raw()
    }
    const { assert!(F::State::STATE != 0) };
    states::register(
        F::State::STATE,
        states::Form {
            fill: |o| call(F::fill, o),
            take_up: |o| call(F::take_up, o),
        },
    );
}

/// The state `s` with its Lean fields filled, for a value Lean's code gets other than by its cell (an
/// argument of its function, a result of slean's).
#[inline]
pub fn fill_state<S: Value>(s: S) -> S {
    // SAFETY: an owned state goes in and one comes back ([`states::Form`]).
    S::from_obj(unsafe { Obj::from_raw(states::fill(S::STATE, s.into_obj().into_raw())) })
}

/// The state `s`, which Lean's code may have changed, in slean's form.
#[inline]
pub fn take_up_state<S: Value>(s: S) -> S {
    // SAFETY: an owned state goes in and one comes back ([`states::Form`]).
    S::from_obj(unsafe { Obj::from_raw(states::take_up(S::STATE, s.into_obj().into_raw())) })
}

/// Fills the states in an owned value of one type ([`Value::for_lean`]).
pub type Leave = fn(Obj) -> Obj;

/// [`Leave`] for the type `T`, if its values can hold a state.
pub const fn leaves<T: Value>() -> Option<Leave> {
    fn leave<T: Value>(o: Obj) -> Obj {
        T::from_obj(o).for_lean().into_obj()
    }
    if T::CARRIES { Some(leave::<T>) } else { None }
}

/// The constructor object `o` with the states in its object fields filled, each field given by its
/// index: in place, or in a copy where something else holds `o` and a field changes.
pub fn leave_fields(mut o: Obj, fields: &[(usize, Option<Leave>)]) -> Obj {
    for &(i, leave) in fields {
        let Some(leave) = leave else { continue };
        if o.rc() == 1 {
            let mut m = o.make_mut().expect("a constructor");
            let v = m.take(i);
            m.set(i, leave(v));
        } else {
            let old = o.ctor().expect("a constructor").field(i).clone();
            let new = leave(old.clone());
            if !new.ptr_eq(&old) {
                o.make_mut().expect("a constructor").set(i, new);
            }
        }
    }
    o
}

/// Registers the states of type `K`, whose own fields slean keeps in Lean's form and which hold other
/// states (a tactic's state, with its goals): those are filled when Lean's code reads such a state's
/// cell, and taken up where slean's code uses them.
pub fn register_holder<K: Kind>() {
    fn fill<K: Kind>(o: *mut lean_object) -> *mut lean_object {
        // SAFETY: the runtime hands over an owned state of the kind it was registered for, a `K`.
        K::for_lean(unsafe { Obj::from_raw(o) }).into_raw()
    }
    const { assert!(K::STATE != 0) };
    let form = states::Form {
        fill: fill::<K>,
        take_up: |o| o,
    };
    states::register(K::STATE, form);
}

/// Which kind of state an object is, by its shape; 0 for any other.
static KIND_OF: OnceLock<fn(&Obj) -> u8> = OnceLock::new();
/// How many of the first arguments of a closure say what runs it, by the address of its code: an interpreter stub's, which is code of
/// slean's own that runs a user's declaration. None of any other code's.
static STUB: OnceLock<fn(usize) -> usize> = OnceLock::new();

/// What a closure over code compiled just in time stands for ([`stands_for`]).
static STANDS_FOR: OnceLock<fn(usize) -> Option<Obj>> = OnceLock::new();

thread_local! {
    /// Whether slean's own code alone has been running since [`alone`].
    static OWN: Cell<bool> = const { Cell::new(false) };
}

/// Registers how a state is told by its shape ([`KIND_OF`]), at start-up.
pub fn set_kind_of(f: fn(&Obj) -> u8) {
    let _ = KIND_OF.set(f);
}

/// Registers how an interpreter stub is told ([`STUB`]), at start-up.
pub fn set_stub_test(f: fn(usize) -> usize) {
    let _ = STUB.set(f);
}

/// The fixed arguments of the closure of `fun` that its code receives: all of them, but for what's the interpreter's own ([`STUB`]): the environment
/// and the options that it runs on, and the declaration (slean-ir's `stub_closure` and `interp::home`). The environment there is the one that the
/// declaration is looked up in, whose extension states no Lean code reads through the closure.
pub fn received(fun: usize, fixed: &[Obj]) -> &[Obj] {
    let own = STUB.get().map_or(0, |stub| stub(fun));
    fixed.get(own..).unwrap_or_default()
}

/// Registers what a closure over code compiled just in time stands for ([`STANDS_FOR`]), at start-up.
pub fn set_stands_for(f: fn(usize) -> Option<Obj>) {
    let _ = STANDS_FOR.set(f);
}

/// spec 015 FR86: the interpreter's own closure that the live closure at the address `closure` stands for, with the same arguments, where that is one over code compiled just in
/// time (slean-ir's `stub_of_compiled`). `None` of any other. The code's address says nothing to another process, nor whether two closures run the same function.
pub fn stands_for(closure: usize) -> Option<Obj> {
    STANDS_FOR.get()?(closure)
}

slean_base::noted! {
    /// Whether slean's own code runs alone on this thread, noted before an evaluation
    /// (`slean_base::scoped`).
    pub fn note { own: cell(OWN) }
}

/// Sets [`OWN`] and puts it back when dropped, on unwinding too.
pub(crate) struct Own(bool);

impl Own {
    fn set(own: bool) -> Own {
        Own(OWN.replace(own))
    }
}

impl Drop for Own {
    fn drop(&mut self) {
        OWN.set(self.0);
    }
}

/// Runs `f`, slean's own code, which gives what it computes to slean's code: until it applies a closure
/// of Lean's code ([`calling`]), a state that slean's exports and closures answer goes back to `f` and
/// stays in slean's form. Only if `carries`: where a state is at hand.
#[inline]
pub(crate) fn alone<R>(carries: bool, f: impl FnOnce() -> R) -> R {
    let _own = carries.then(|| Own::set(true));
    f()
}

/// Runs `f`, the Rust function of one of slean's exports, in the monad `M`: [`alone`] where its
/// functions can be given a state, whose cells are filled if it's Lean's code that called.
#[inline]
pub fn entered<M: MonadHandle, R>(m: &mut M, f: impl FnOnce(&mut M) -> R) -> R {
    let r = alone(M::CARRIES, || f(m));
    if M::CARRIES && !OWN.get() {
        leave_cells(m);
    }
    r
}

/// Whether every call in a monad that can be given a state counts as one of Lean's code
/// ([`cross_always`]).
static ALWAYS: AtomicBool = AtomicBool::new(false);

/// From now on every call in a monad that can be given a state counts as one of Lean's code, slean's own
/// included, for a check that both forms of a state say the same.
pub fn cross_always() {
    ALWAYS.store(true, Ordering::Relaxed);
}

/// Whether [`cross_always`] is in force: a state is then made again from its fields wherever it's taken
/// up.
pub fn crosses_always() -> bool {
    ALWAYS.load(Ordering::Relaxed)
}

/// slean's code applies the closure `f`: where that's a user's code, the step that's being made isn't used again (spec 027 FR75).
#[inline(always)]
pub(crate) fn applies(f: &Obj) {
    slean_base::step::spoils_if(|| runs_leans(f), "a user's code");
}

/// Whether the closure `f` runs code that isn't slean's own.
pub fn runs_leans(f: &Obj) -> bool {
    if f.tag() != Some(slean_rt::lean::LeanClosure) {
        return false;
    }
    // SAFETY: `f` is a live closure (its tag), whose function pointer is readable.
    let fun = unsafe { slean_rt::lean::lean_closure_fun(f.as_raw()) } as usize;
    !slean_os::objects::is_own_code(fun) || STUB.get().is_some_and(|stub| stub(fun) != 0)
}

/// Whether nothing but slean's own code runs in the closure `f`, whatever it's given: it's slean's, and what it holds are numbers, or closures of which that's so, as they are or in an `Option`.
/// (A closure of slean's that holds one of Lean's gives it what it gets itself.)
pub fn is_own_through(f: &Obj) -> bool {
    let mut all = vec![f];
    while let Some(f) = all.pop() {
        let Some((_, held)) = crate::closure::Closure::cast_ref(f).parts() else {
            return false;
        };
        if runs_leans(f) {
            return false;
        }
        // (`some f`, or anything else that has one field and nothing beside it)
        let in_an_option = |x: &'_ Obj| x.ctor().is_some_and(|c| c.has_shape(1, 0));
        for x in held {
            let mut x = x;
            while in_an_option(x) {
                x = x.ctor().expect("as above").field(0);
            }
            all.extend(x.unbox().is_none().then_some(x));
        }
    }
    true
}

/// slean's code is about to apply `f` to `args` in the monad `m`: if `f`'s code is Lean's, and the
/// monad's functions can be given a state, the states among `args` and in its cells are filled, and
/// while the answer lives slean's code isn't alone.
#[inline]
pub(crate) fn calling<M: MonadHandle>(f: &Obj, m: &M, args: &mut [Obj]) -> Option<Own> {
    if !M::CARRIES && !OWN.get() {
        return None;
    }
    if !(M::CARRIES && crosses_always()) && !runs_leans(f) {
        return None;
    }
    if M::CARRIES {
        for a in args {
            *a = leaving(std::mem::replace(a, Obj::boxed(0)));
        }
        leave_cells(m);
    }
    Some(Own::set(false))
}

/// The state cells of the monad `m` as Lean's code would have them.
fn leave_cells<M: MonadHandle>(m: &M) {
    for (i, &p) in m.abi_args().as_slice().iter().enumerate() {
        // SAFETY: what is no scalar is a context or a cell the handle borrows, a live object.
        unsafe {
            let object = M::SCALARS >> i & 1 == 0 && !lean_is_scalar(p);
            if object && u32::from(lean_ptr_tag(p)) == u32::from(LeanRef) {
                states::leave(p);
            }
        }
    }
}

/// The argument or answer `v` of a closure, whose type nothing says, with the states in it filled for
/// Lean's code: `v` itself, or those in a list, an option, a pair or an array, or in the few fields of
/// a constructor (`ActionResult.stuck gs`).
fn leaving(v: Obj) -> Obj {
    match KIND_OF.get() {
        Some(kind_of) => leave_by_shape(v, *kind_of, 3),
        None => v,
    }
}

/// `leaving` down to `depth` levels of fields; a list's tail is no deeper than its head.
fn leave_by_shape(v: Obj, kind_of: fn(&Obj) -> u8, depth: u32) -> Obj {
    const FEW: usize = 3;
    let kind = kind_of(&v);
    if kind != 0 {
        // SAFETY: an owned state goes in and one comes back ([`states::Form`]).
        return unsafe { Obj::from_raw(states::fill(kind, v.into_raw())) };
    }
    if depth == 0 {
        return v;
    }
    let mut holders = Vec::new();
    let mut cur = &v;
    // The fields of `v`, and of the cells of a list that starts with it.
    while let Some(c) = cur.ctor().filter(|c| c.fields().len() <= FEW) {
        let is_cons = c.tag() == 1 && c.fields().len() == 2;
        let (fields, tail) = match c.fields() {
            [head, tail] if is_cons => (std::slice::from_ref(head), Some(tail)),
            fields => (fields, None),
        };
        for f in fields {
            let new = leave_by_shape(f.clone(), kind_of, depth - 1);
            holders.push((!new.ptr_eq(f)).then_some(new));
        }
        match tail {
            Some(t) => cur = t,
            None => break,
        }
    }
    if holders.iter().all(Option::is_none) {
        return leave_array(v, kind_of, depth);
    }
    put_back(v, &mut holders.into_iter())
}

/// `v` with the fields `new` in place of its own, in the order `leave_by_shape` met them.
fn put_back(v: Obj, new: &mut dyn Iterator<Item = Option<Obj>>) -> Obj {
    let mut cells = Vec::new();
    let mut cur = v;
    loop {
        let Some(c) = cur.ctor() else { break };
        let n = c.fields().len();
        let is_cons = c.tag() == 1 && n == 2;
        let own = if is_cons { 1 } else { n };
        let next = is_cons.then(|| c.field(1).clone());
        let mut m = cur.make_mut().expect("a constructor");
        for i in 0..own {
            if let Some(Some(f)) = new.next() {
                m.set(i, f);
            }
        }
        match next {
            Some(t) => {
                cells.push(cur);
                cur = t;
            }
            None => break,
        }
    }
    while let Some(mut c) = cells.pop() {
        c.make_mut().expect("a constructor").set(1, cur);
        cur = c;
    }
    cur
}

/// `leave_by_shape` for an array: its elements, if the first one holds a state.
fn leave_array(v: Obj, kind_of: fn(&Obj) -> u8, depth: u32) -> Obj {
    if v.tag() != Some(slean_rt::lean::LeanArray) {
        return v;
    }
    let a = crate::containers::LArray::<Obj>::from_obj(v);
    let Some(first) = a.get(0) else {
        return a.into_obj();
    };
    if leave_by_shape(first.clone(), kind_of, depth - 1).ptr_eq(first) {
        return a.into_obj();
    }
    let leave = |e: &Obj| leave_by_shape(e.clone(), kind_of, depth - 1);
    let filled = a.iter().map(leave).collect();
    crate::containers::LArray::<Obj>::from_vec(filled).into_obj()
}

/// What one of slean's closures answers: filled, unless slean's own code is alone.
#[inline]
pub(crate) fn answer(v: Obj) -> Obj {
    if OWN.get() { v } else { leaving(v) }
}

/// What one of slean's exports answers: filled, if a value of the type can hold a state, unless
/// slean's own code is alone.
#[inline]
pub fn result<T: Value>(v: T) -> Obj {
    if T::CARRIES && !OWN.get() {
        v.for_lean().into_obj()
    } else {
        v.into_obj()
    }
}
