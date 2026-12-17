//! `Init.Data.Nat.Fold` (src/Init/Data/Nat/Fold.lean, Lean v4.36.0): folding over the naturals
//! below a bound.

use crate::arith::num::nat;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};

/// `Nat.foldTR.loop n f j a` (private): `f (n - j) _ (… )` from `j` down to 1
/// (`| 0, h, a => a | succ m, h, a => loop m _ (f (n - succ m) _ a)`), the proofs erased.
#[lean_obj::lean_export("_private.Init.Data.Nat.Fold.0.Nat.foldTR.loop", erased = [0, 4], boxed, red_arg(x1 borrowed, x2, x3, x5), red_arg_boxed)]
pub fn fold_tr_loop(n: &Nat, f: Obj, j: Nat, a: Obj) -> Obj {
    let f = Closure::from_obj(f);
    let mut j = j;
    let mut a = a;
    while !j.is_zero() {
        a = f.apply3(n.sub(&j).into_obj(), Obj::boxed(0), a);
        j = j.sub(&nat(1));
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `Nat.foldTR.loop n f j a` folds `f` over `n - j, …, n - 1` in order,
    /// passing an erased proof.
    #[test]
    fn fold_visits_the_last_j_naturals_in_order() {
        let f = Closure::from_fn(3, |args| {
            let mut args = args.into_iter();
            let i = Nat::from_obj(args.next().expect("i"));
            assert_eq!(args.next().expect("the proof").unbox(), Some(0));
            let a = Nat::from_obj(args.next().expect("a"));
            a.mul(&nat(10)).add(&i).into_obj()
        });
        let r = fold_tr_loop(&nat(4), f.clone().into_obj(), nat(4), nat(7).into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(70123));
        let r = fold_tr_loop(&nat(6), f.into_obj(), nat(2), nat(1).into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(145));
    }
}
