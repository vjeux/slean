//! Init/Data/Array/BasicAux.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Array.mapMonoM`'s
//! implementation.

use crate::core_data::init::data::array::basic::Ops;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Monad;

/// `mapMonoMImp.go f i as`'s step at `i`, its arguments in the continuation's order.
fn go(inst: Obj, f: Obj, i: usize, xs: LArray<Obj>) -> Obj {
    let ops = Ops::from_obj(inst);
    let Some(a) = xs.get(i).cloned() else {
        return ops.pure(xs.into_obj());
    };
    let fa = Closure::cast_ref(&f).apply1(a.clone());
    // The continuation `fun b => if ptrEq a b then go (i+1) as else go (i+1) (as.set i b)` as a
    // partial application, so that applying it hands its captures over owned: `as` stays
    // exclusive for the in-place `set`, as in the compiled closure.
    let k = Closure::from_fn(6, |mut args| {
        let b = args.pop().expect("b");
        let a = args.pop().expect("a");
        let xs = LArray::<Obj>::from_obj(args.pop().expect("as"));
        let i = Nat::from_obj(args.pop().expect("i"))
            .to_small()
            .expect("an index");
        let f = args.pop().expect("f");
        let inst = args.pop().expect("the Monad instance");
        let xs = if a.ptr_eq(&b) { xs } else { xs.set(i, b) };
        go(inst, f, i + 1, xs)
    });
    let caps = vec![
        ops.inst().clone(),
        f,
        Nat::small(i).into_obj(),
        xs.into_obj(),
        a,
    ];
    let k = Closure::from_obj(k.into_apply(caps));
    ops.bind(fa, k)
}

/// `mapMonoMImp.go f i as` (`Array.mapMonoM`'s `implemented_by`): `f` applied in the monad to
/// `as[i]`, `as[i+1]`, ..., each result stored unless pointer-equal to the element it replaces
/// (an array none of whose elements changed is returned as is).
#[lean_obj::lean_export("_private.Init.Data.Array.BasicAux.0.mapMonoMImp.go", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn map_mono_m_imp_go(inst: Monad<Obj>, f: Obj, i: Nat, xs: LArray<Obj>) -> Obj {
    go(inst.into_obj(), f, i.to_small().unwrap_or(usize::MAX), xs)
}
