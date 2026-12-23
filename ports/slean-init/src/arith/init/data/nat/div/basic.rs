//! `Init.Data.Nat.Div.Basic` (src/Init/Data/Nat/Div/Basic.lean, Lean v4.36.0): the induction
//! principle of division and modulus.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};

/// `Nat.div.inductionOn x y ind base`: `ind x y _ (inductionOn (x - y) y ind base)` while
/// `0 < y ∧ y ≤ x`, else `base x y _`, the proofs erased. The recursion is a loop: `base` first,
/// then `ind` from the innermost `x` out, the order of the compiled recursion's calls.
fn div_induction_on(x: &Nat, y: &Nat, ind: &Closure, base: &Closure) -> Obj {
    let zero = Nat::small(0);
    let mut xs = Vec::new();
    let mut x = x.clone();
    while zero < *y && *y <= x {
        let next = x.sub(y);
        xs.push(x);
        x = next;
    }
    let mut r = base.apply3(x.into_obj(), y.clone().into_obj(), Obj::boxed(0));
    for x in xs.into_iter().rev() {
        r = ind.apply4(x.into_obj(), y.clone().into_obj(), Obj::boxed(0), r);
    }
    r
}

/// `Nat.mod.inductionOn x y ind base`: `div.inductionOn x y ind base`.
#[lean_obj::lean_export("Nat.mod.inductionOn", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn mod_induction_on(x: Nat, y: Nat, ind: Obj, base: Obj) -> Obj {
    div_induction_on(&x, &y, &Closure::from_obj(ind), &Closure::from_obj(base))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::nat;
    use lean_obj::closure::Closure;
    use slean_base::sync::{Arc, Mutex};

    /// spec 002 FR29: `Nat.mod.inductionOn x y ind base` calls `base` at the remainder, then
    /// `ind` from the innermost `x` out, threading the motive's values.
    #[test]
    fn induction_on_modulus_calls_base_then_ind_outward() {
        let log = Arc::new(Mutex::new(Vec::new()));
        let (l1, l2) = (log.clone(), log.clone());
        let base = Closure::from_fn(3, move |args| {
            let x = Nat::from_obj(args[0].clone()).to_u64().expect("small");
            l1.lock().expect("log").push(("base", x));
            nat(x * 1000).into_obj()
        });
        let ind = Closure::from_fn(4, move |args| {
            let x = Nat::from_obj(args[0].clone()).to_u64().expect("small");
            l2.lock().expect("log").push(("ind", x));
            Nat::from_obj(args[3].clone()).add(&nat(1)).into_obj()
        });
        let r = mod_induction_on(
            nat(17),
            nat(5),
            ind.clone().into_obj(),
            base.clone().into_obj(),
        );
        assert_eq!(Nat::from_obj(r).to_u64(), Some(2003));
        assert_eq!(
            *log.lock().expect("log"),
            vec![("base", 2), ("ind", 7), ("ind", 12), ("ind", 17)]
        );
        log.lock().expect("log").clear();
        let r = mod_induction_on(nat(4), nat(0), ind.into_obj(), base.into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(4000));
        assert_eq!(*log.lock().expect("log"), vec![("base", 4)]);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instDvd", module = "Init.Data.Nat.Div.Basic")] pub c_l_nat_instdvd "Nat.instDvd" = { boxed(0) } }
}
