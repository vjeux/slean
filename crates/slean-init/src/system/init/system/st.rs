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

use lean_types::init::system::st::Ref;

/// `ST.Prim.Ref.set r a`: `discard <| Ref.swap r a`.
pub fn prim_ref_set(r: &Ref<Obj, Obj>, a: Obj) {
    let _ = lean_calls::init::system::st::r_ref_swap(r, a);
}

/// `ST.Prim.Ref.modifyUnsafe r f`: the value taken (`Ref.take`, the cell left empty so `f` can
/// update it in place), `f` applied, and the result put back.
pub fn prim_ref_modify_unsafe(r: &Ref<Obj, Obj>, f: Obj) {
    let v = lean_calls::init::system::st::r_ref_take(r);
    let _ = lean_calls::init::system::st::r_ref_put_(r, Closure::from_obj(f).apply1(v));
}

/// `ST.Prim.Ref.modifyGetUnsafe r f`: the value taken, `(b, a) := f v`, `a` put back, `b`
/// returned.
pub fn prim_ref_modify_get_unsafe(r: &Ref<Obj, Obj>, f: Obj) -> Obj {
    let v = lean_calls::init::system::st::r_ref_take(r);
    let pair = Closure::from_obj(f).apply1(v);
    let c = pair.ctor().expect("a pair");
    let (b, a) = (c.field(0).clone(), c.field(1).clone());
    let _ = lean_calls::init::system::st::r_ref_put_(r, a);
    b
}
