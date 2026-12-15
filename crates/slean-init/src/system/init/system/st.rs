//! `Init.System.ST` (src/Init/System/ST.lean). The references' primitives (`ST.Prim.*`) are the
//! runtime's (`@[extern]`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `runST x`: `x Unit (Void.mk ())`, whose result is the computation's value (an `ST` result's
/// state is a `Void`, erased).
pub fn run_st(x: Obj) -> Obj {
    // the type argument (erased) and the world (`Void.mk ()`, `lean_void_mk`'s `box(0)`)
    Closure::from_obj(x).apply2(Obj::boxed(0), Obj::boxed(0))
}
