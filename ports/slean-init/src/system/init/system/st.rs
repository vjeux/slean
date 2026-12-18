//! `Init.System.ST` (src/Init/System/ST.lean). The references' primitives (`ST.Prim.*`) are the
//! runtime's (`@[extern]`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

/// `runST x`: `x Unit (Void.mk ())`, whose result is the computation's value (an `ST` result's
/// state is a `Void`, erased).
#[lean_obj::lean_export("runST", erased = [0], red_arg(x1))]
pub fn run_st(x: Obj) -> Obj {
    // the type argument (erased) and the world (`Void.mk ()`, `lean_void_mk`'s `box(0)`)
    Closure::from_obj(x).apply2(Obj::boxed(0), Obj::boxed(0))
}

use lean_types::init::system::st::Ref;

/// `ST.Prim.Ref.set r a`, v4.34.1's `@[extern "lean_st_ref_set"]`: `a` stored without waiting
/// for a taken cell, the old value released (the runtime's `lean_st_ref_put`).
#[lean_obj::lean_export("ST.Prim.Ref.set", erased = [0, 1], world, boxed, symbol = "lean_st_ref_set")]
pub fn prim_ref_set(r: &Ref<Obj, Obj>, a: Obj) {
    let _ = lean_types::externs::init::system::st::r_ref_put_(r, a);
}

/// `ST.Prim.Ref.modifyUnsafe r f`: the value taken (`Ref.take`, the cell left empty so `f` can
/// update it in place), `f` applied, and the result put back.
#[lean_obj::lean_export("ST.Prim.Ref.modifyUnsafe", erased = [0, 1], world, boxed, red_arg(x2 borrowed, x3, void), red_arg_boxed)]
pub fn prim_ref_modify_unsafe(r: &Ref<Obj, Obj>, f: Obj) {
    let v = lean_types::externs::init::system::st::r_ref_take(r);
    let _ = lean_types::externs::init::system::st::r_ref_put_(r, Closure::from_obj(f).apply1(v));
}

/// `ST.Prim.Ref.modifyGetUnsafe r f`: the value taken, `(b, a) := f v`, `a` put back, `b`
/// returned.
#[lean_obj::lean_export("ST.Prim.Ref.modifyGetUnsafe", erased = [0, 1, 2], world, boxed, red_arg(x3 borrowed, x4, void), red_arg_boxed)]
pub fn prim_ref_modify_get_unsafe(r: &Ref<Obj, Obj>, f: Obj) -> Obj {
    let v = lean_types::externs::init::system::st::r_ref_take(r);
    let pair = Closure::from_obj(f).apply1(v);
    let c = pair.ctor().expect("a pair");
    let (b, a) = (c.field(0).clone(), c.field(1).clone());
    let _ = lean_types::externs::init::system::st::r_ref_put_(r, a);
    b
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("ST.RefPointed", module = "Init.System.ST")] pub c_l_st_refpointed "ST.RefPointed" = { boxed(0) } }
}
