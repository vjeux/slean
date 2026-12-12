//! Monad dictionaries applied as compiled code applies them, for the ports of monad-generic
//! declarations: they build a monadic value from the instance dictionaries and never run it. A
//! one-field class (`Pure`, `Bind`, `Inhabited`, `MonadLift`, `MonadLiftT`, `MonadFunctor`,
//! `MonadFinally`) is a trivial structure, so its dictionary is the field itself. `Monad` is
//! `⟨toApplicative, toBind⟩`, `Applicative` `⟨toFunctor, toPure, toSeq, toSeqLeft, toSeqRight⟩`
//! and `Functor` `⟨map, mapConst⟩` (`Init/Prelude.lean`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// An erased (type or proof) argument, as compiled code passes it.
pub(crate) fn erased() -> Obj {
    Obj::boxed(0)
}

/// `()`, `false` or a field-less constructor's boxed scalar.
pub(crate) fn boxed(n: usize) -> Obj {
    Obj::boxed(n)
}

/// Object field `i` of a structure instance (a class dictionary).
pub(crate) fn field(o: &Obj, i: usize) -> Obj {
    o.ctor()
        .expect("a class dictionary is a structure instance")
        .field(i)
        .clone()
}

/// `pure v` with the `Monad m` dictionary: `Pure.pure` is field 1 of its `Applicative`.
pub(crate) fn pure(monad: &Obj, v: Obj) -> Obj {
    Closure::cast_ref(&field(&field(monad, 0), 1)).apply2(erased(), v)
}

/// `x >>= k` with the `Monad m` dictionary: `Bind.bind` is its field 1.
pub(crate) fn bind(monad: &Obj, x: Obj, k: Obj) -> Obj {
    Closure::cast_ref(&field(monad, 1)).apply4(erased(), erased(), x, k)
}

/// `f <$> x` with the `Monad m` dictionary: `Functor.map` is field 0 of its `Applicative`'s
/// `Functor`.
pub(crate) fn map(monad: &Obj, f: Obj, x: Obj) -> Obj {
    Closure::cast_ref(&field(&field(&field(monad, 0), 0), 0)).apply4(erased(), erased(), f, x)
}

/// `x >>= fun _ => k ()`: `k` builds the rest when the bind's continuation runs.
pub(crate) fn then(
    monad: &Obj,
    x: Obj,
    captures: Vec<Obj>,
    k: impl Fn(&[Obj]) -> Obj + Send + Sync + 'static,
) -> Obj {
    let cont = Closure::from_fn_with(captures, 1, move |caps, _| k(caps));
    bind(monad, x, cont.into_obj())
}
