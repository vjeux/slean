//! Monadic values of an unknown monad, built through its instance dictionaries: what compiled
//! generic Lean code (`[Monad m] [MonadExcept ε m] ...`) receives and calls. A port of a generic
//! definition whose generic symbol compiled code still calls (Mathlib calls
//! `Lean.Meta.repeat'._redArg` with dictionaries) builds its result with these: the computation
//! is a value of `m`, so control flow after a monadic step goes into a continuation, a Rust
//! closure turned into a Lean closure. A monad may run a continuation more than once (it is a
//! value), so continuations are `FnMut` and clone what they consume.
//!
//! Dictionaries as compiled (their structures, single-field ones represented by the field):
//! `Monad m = { toApplicative, toBind = bind }`, `Applicative m = { toFunctor, toPure = pure,
//! toSeq, toSeqLeft, toSeqRight }`; implicit type arguments are erased (passed as `box(0)`).

use lean_abi::Obj;
use slean_rt::lean::*;

/// Applies a Lean closure to owned arguments (`lean_apply_n`; `f` is borrowed).
pub fn app<const N: usize>(f: &Obj, args: [Obj; N]) -> Obj {
    let mut raw: [*mut lean_object; N] = args.map(|a| a.into_raw());
    unsafe {
        Obj::from_raw(lean_apply_n(
            f.clone().into_raw(),
            N as u32,
            raw.as_mut_ptr(),
        ))
    }
}

/// `box(0)`: an erased argument.
pub fn erased() -> Obj {
    Obj::boxed(0)
}

/// Field `i` of a constructor object, as a new reference.
pub fn field(o: &Obj, i: usize) -> Obj {
    unsafe { o.field::<Obj>(i) }.clone()
}

/// A `Monad m` dictionary.
#[derive(Clone)]
pub struct Monad(pub Obj);

impl Monad {
    /// `pure a : m α`.
    pub fn pure(&self, a: Obj) -> Obj {
        let pure = field(&field(&self.0, 0), 1);
        app(&pure, [erased(), a])
    }

    /// `f <$> x`, through the dictionary's `Functor.map`.
    pub fn map(&self, x: Obj, f: impl FnMut(Obj) -> Obj + 'static) -> Obj {
        let map = field(&field(&field(&self.0, 0), 0), 0);
        app(&map, [erased(), erased(), continuation(f), x])
    }

    /// `x >>= k`: `k` gets the value of `x` (owned) and returns the next monadic value.
    pub fn bind(&self, x: Obj, k: impl FnMut(Obj) -> Obj + 'static) -> Obj {
        let bind = field(&self.0, 1);
        app(&bind, [erased(), erased(), x, continuation(k)])
    }
}

/// A Rust continuation as a Lean closure of arity 1. `rust_closure` lends the argument, so `k`
/// gets a new reference.
pub fn continuation(mut k: impl FnMut(Obj) -> Obj + 'static) -> Obj {
    slean_core::closure::rust_closure(
        1,
        Box::new(move |args: &[*mut lean_object]| {
            let a = unsafe {
                lean_inc(args[0]);
                Obj::from_raw(args[0])
            };
            k(a).into_raw()
        }),
    )
}
