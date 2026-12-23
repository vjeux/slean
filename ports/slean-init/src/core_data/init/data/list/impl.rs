//! Init/Data/List/Impl.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::{List, ListApi};

/// `List.flatMapTR.go f as acc` (`List.flatMap`'s `csimp` implementation): `acc.toList ++
/// as.flatMap f`, each `f x` appended to `acc` in turn (`acc ++ f x`, `Array.appendList`).
#[lean_obj::lean_export("_private.Init.Data.List.Impl.0.List.flatMapTR.go", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn list_flat_map_tr_go(f: Obj, xs: List<Obj>, acc: LArray<Obj>) -> List<Obj> {
    let f = Closure::from_obj(f);
    let mut acc = acc;
    for x in xs.iter() {
        let ys = List::<Obj>::from_obj(f.clone().into_apply1(x.clone()));
        for y in ys.iter() {
            acc = acc.push(y.clone());
        }
    }
    List::from_vec(acc.iter().cloned().collect())
}
