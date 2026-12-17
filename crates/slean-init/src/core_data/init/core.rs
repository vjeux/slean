//! Init/Core.lean (Lean 4, Apache 2.0): `flip` and `BEq (α × β)`'s compiled lambda
//! (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::{Prod, ProdApi};

/// `a == b` through a `BEq` closure.
fn beq_with(beq: &Obj, a: Obj, b: Obj) -> bool {
    Closure::cast_ref(beq).apply2(a, b).unbox() == Some(1)
}

/// `flip f b a`: `f a b`.
#[lean_obj::lean_export("flip", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn flip(f: Obj, b: Obj, a: Obj) -> Obj {
    Closure::cast_ref(&f).apply2(a, b)
}

/// `instBEqProd`'s `(a₁, b₁) == (a₂, b₂)` (`_redArg._lam_0`): the first components, then the
/// second.
#[lean_obj::lean_export("instBEqProd._redArg._lam_0", boxed)]
pub fn inst_beq_prod_lam(beq_a: Obj, beq_b: Obj, p: Obj, q: Obj) -> u8 {
    let (p, q) = (Prod::<Obj, Obj>::from_obj(p), Prod::<Obj, Obj>::from_obj(q));
    let eq = beq_with(&beq_a, p.fst().clone(), q.fst().clone())
        && beq_with(&beq_b, p.snd().clone(), q.snd().clone());
    eq as u8
}
