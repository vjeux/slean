//! Shared helpers of the monad-transformer instance lambdas below (Init/Control/*.lean,
//! Init/Prelude.lean): a dictionary's fields, closures over Rust functions with their captures
//! fixed (the compiled code's partial applications), pairs.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// Field `i` of a structure value (a type class dictionary).
pub(crate) fn field(o: &Obj, i: usize) -> Obj {
    o.ctor()
        .unwrap_or_else(|| panic!("a structure, not {o:?}"))
        .field(i)
        .clone()
}

/// `f a`.
pub(crate) fn ap1(f: &Obj, a: Obj) -> Obj {
    Closure::cast_ref(f).apply1(a)
}

/// `f a b`.
pub(crate) fn ap2(f: &Obj, a: Obj, b: Obj) -> Obj {
    Closure::cast_ref(f).apply2(a, b)
}

/// `f a b c`.
pub(crate) fn ap3(f: &Obj, a: Obj, b: Obj, c: Obj) -> Obj {
    Closure::cast_ref(f).apply3(a, b, c)
}

/// `f a b c d`.
pub(crate) fn ap4(f: &Obj, a: Obj, b: Obj, c: Obj, d: Obj) -> Obj {
    Closure::cast_ref(f).apply4(a, b, c, d)
}

/// An erased (type) argument.
pub(crate) fn e() -> Obj {
    Obj::boxed(0)
}

/// `(a, b)`.
pub(crate) fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// A pair's components.
pub(crate) fn unpair(p: &Obj) -> (Obj, Obj) {
    (field(p, 0), field(p, 1))
}

/// A closure of `arity` remaining arguments over `caps` (a compiled partial application).
pub(crate) fn pap(
    caps: Vec<Obj>,
    arity: usize,
    f: impl Fn(&[Obj], Vec<Obj>) -> Obj + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn_with(caps, arity, f).into_obj()
}
