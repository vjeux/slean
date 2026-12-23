//! Helpers the `Init.Control.*` ports share: the fields of the type class dictionaries the compiled
//! code passes (`Monad`, `Applicative`, `Functor`), and applying their closures. Each dictionary is a
//! structure object; a class with one field (`Pure`, `Bind`, `MonadLift`, ...) is that field.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

/// An erased argument (`◾`) of a closure application.
pub fn erased() -> Obj {
    Obj::boxed(0)
}

/// `PUnit.unit` (`Unit.unit`).
pub fn unit() -> Obj {
    Obj::boxed(0)
}

/// `Option.none`.
pub fn none() -> Obj {
    Obj::boxed(0)
}

/// `Option.some v`.
pub fn some(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

/// Field `i` of the structure `o`.
pub fn proj(o: &Obj, i: usize) -> Obj {
    o.ctor()
        .unwrap_or_else(|| panic!("a structure: {o:?}"))
        .field(i)
        .clone()
}

/// `Monad.toBind` of `monad`: its `bind`.
pub fn bind_fn(monad: &Obj) -> Obj {
    proj(monad, 1)
}

/// `Monad.toApplicative` then `Applicative.toPure` of `monad`: its `pure`.
pub fn pure_fn(monad: &Obj) -> Obj {
    proj(&proj(monad, 0), 1)
}

/// `bind x f` through the `bind` closure of a monad (its two erased type arguments first).
pub fn app_bind(bind: &Obj, x: Obj, f: Obj) -> Obj {
    Closure::cast_ref(bind).apply(vec![erased(), erased(), x, f])
}

/// `pure v` through the `pure` closure of a monad (its erased type argument first).
pub fn app_pure(pure: &Obj, v: Obj) -> Obj {
    Closure::cast_ref(pure).apply2(erased(), v)
}

/// `bind x f` in `monad`.
pub fn bind(monad: &Obj, x: Obj, f: Obj) -> Obj {
    app_bind(&bind_fn(monad), x, f)
}

/// `pure v` in `monad`.
pub fn pure(monad: &Obj, v: Obj) -> Obj {
    app_pure(&pure_fn(monad), v)
}

/// `f x`, `f` consumed, as compiled code passes an owned closure on: what `f` alone captures is the
/// application's to update in place, and is not kept until it returns.
pub fn app1(f: Obj, x: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(x)
}

/// `f a b`, `f` consumed ([`app1`]).
pub fn app2(f: Obj, a: Obj, b: Obj) -> Obj {
    Closure::from_obj(f).into_apply2(a, b)
}

/// `f ◾ x`: a closure whose first argument is an erased type.
pub fn app_e1(f: &Obj, x: Obj) -> Obj {
    Closure::cast_ref(f).apply2(erased(), x)
}

/// A partial application of `f` to `args` (fewer than its arity: a new closure).
pub fn pap(f: Closure, args: Vec<Obj>) -> Obj {
    if args.is_empty() {
        f.into_obj()
    } else {
        f.into_apply(args)
    }
}
