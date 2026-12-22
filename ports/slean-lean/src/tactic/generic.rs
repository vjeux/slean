//! Monadic values of an unknown monad, built through its instance dictionaries: what compiled
//! generic Lean code (`[Monad m] [MonadExcept ε m] ...`) receives and calls. A port of a generic
//! definition whose generic symbol compiled code calls (Mathlib calls `Lean.Meta.repeat'._redArg`
//! with dictionaries) builds its result with these: the computation is a value of `m`, so the
//! control flow after a monadic step goes into a continuation, a Rust closure made a Lean closure
//! (`lean_obj::closure::Closure::from_fn`: `Fn + 'static`, since a monad may run a continuation
//! any number of times, so continuations clone what they use).
//!
//! The dictionaries are the generated class structures (`Monad m = { toApplicative, toBind }`,
//! `Applicative m = { toFunctor, toPure, … }`, `Functor m = { map, mapConst }`); implicit type
//! arguments are erased (`box(0)`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::prelude::*;

/// A `Monad m` dictionary (`m` erased).
#[derive(Clone)]
pub struct Monad(pub lean_types::init::prelude::Monad<Obj>);

/// `box(0)`: an erased argument.
pub fn erased() -> Obj {
    Obj::boxed(0)
}

/// A field of a dictionary that holds a function, as a closure.
fn closure(f: &Obj) -> Closure {
    Closure::from_obj(f.clone())
}

impl Monad {
    /// `pure a : m α`.
    pub fn pure(&self, a: Obj) -> Obj {
        closure(self.0.to_applicative().to_pure().pure()).apply(vec![erased(), a])
    }

    /// `f <$> x`, through the dictionary's `Functor.map`: `f` gets the Lean values `caps` (the
    /// continuation's captures) and the value.
    pub fn map_with(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        f: impl Fn(&mut [Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let map = closure(self.0.to_applicative().to_functor().map());
        map.apply(vec![
            erased(),
            erased(),
            continuation(caps, f).into_obj(),
            x,
        ])
    }

    /// `x >>= k`: `k` gets the Lean values `caps` and the value of `x`, and returns the next
    /// monadic value.
    pub fn bind_with(
        &self,
        x: Obj,
        caps: Vec<Obj>,
        k: impl Fn(&mut [Obj], Obj) -> Obj + Send + Sync + 'static,
    ) -> Obj {
        let bind = closure(self.0.to_bind().bind());
        bind.apply(vec![
            erased(),
            erased(),
            x,
            continuation(caps, k).into_obj(),
        ])
    }
}

/// A Rust continuation as a Lean closure of one argument over the Lean values `caps` (its fixed
/// arguments, spec 003 FR13).
pub fn continuation(
    caps: Vec<Obj>,
    k: impl Fn(&mut [Obj], Obj) -> Obj + Send + Sync + 'static,
) -> Closure {
    Closure::from_fn_with(caps, 1, move |c, mut args: Vec<Obj>| {
        k(c, args.pop().expect("a continuation takes one argument"))
    })
}
