//! Init/Data/Hashable.lean (Lean 4, Apache 2.0): the compiled lambda of `Hashable (α × β)`
//! (spec 002 FR29), untyped as compiled lambdas are.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};

/// `instHashableProd`'s `hash (a, b)` (`_redArg._lam_0`): `mixHash (hash a) (hash b)`.
pub fn inst_hashable_prod_lam(h1: Obj, h2: Obj, p: Obj) -> u64 {
    let p = Prod::<Obj, Obj>::from_obj(p);
    let a = Boxed::<u64>::from_obj(Closure::cast_ref(&h1).apply1(p.fst().clone())).get();
    let b = Boxed::<u64>::from_obj(Closure::cast_ref(&h2).apply1(p.snd().clone())).get();
    slean_hash::mix_hash(a, b)
}
