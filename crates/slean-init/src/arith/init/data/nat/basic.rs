//! `Init.Data.Nat.Basic` (src/Init/Data/Nat/Basic.lean, Lean v4.36.0): iterating a function, and
//! `Nat.blt`.

use crate::arith::num::nat;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};

/// `Nat.blt a b`: `ble a.succ b`, so `a < b`.
#[lean_obj::lean_export("Nat.blt", boxed)]
pub fn blt(a: &Nat, b: &Nat) -> bool {
    a < b
}

/// `Nat.repeatTR.loop f n a` (private): `f` applied `n` times to `a`
/// (`| 0, a => a | succ n, a => loop n (f a)`).
#[lean_obj::lean_export("_private.Init.Data.Nat.Basic.0.Nat.repeatTR.loop", erased = [0], red_arg(x1, x2, x3))]
pub fn repeat_tr_loop(f: Obj, n: Nat, a: Obj) -> Obj {
    let f = Closure::from_obj(f);
    let mut k = n;
    let mut a = a;
    while !k.is_zero() {
        a = f.apply1(a);
        k = k.sub(&nat(1));
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `Nat.blt a b` is `a < b`, big numbers included.
    #[test]
    fn blt_is_less_than() {
        assert!(blt(&nat(2), &nat(5)));
        assert!(!blt(&nat(5), &nat(2)));
        assert!(!blt(&nat(5), &nat(5)));
        let big = nat(1).shiftl(&nat(100));
        assert!(blt(&nat(u64::MAX), &big));
        assert!(!blt(&big, &big));
    }

    /// spec 002 FR29: `Nat.repeatTR.loop f n a` applies `f` to `a` `n` times.
    #[test]
    fn repeat_applies_the_function_n_times() {
        let f = Closure::from_fn(1, |args| {
            let x = Nat::from_obj(args.into_iter().next().expect("an argument"));
            x.mul(&nat(3)).add(&nat(1)).into_obj()
        });
        let r = repeat_tr_loop(f.clone().into_obj(), nat(4), nat(0).into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(40));
        let r = repeat_tr_loop(f.into_obj(), nat(0), nat(9).into_obj());
        assert_eq!(Nat::from_obj(r).to_u64(), Some(9));
    }
}

/// `Nat.instMax`'s `max` (`_lam_0`, Init/Data/Nat/Basic.lean): `if x ≤ y then y else x`
/// (spec 002 FR28; frontend, at the coordinator's request).
#[lean_obj::lean_export("Nat.instMax._lam_0", boxed)]
pub fn nat_inst_max_lam(x: &Obj, y: &Obj) -> Obj {
    if Nat::cast_ref(x) <= Nat::cast_ref(y) {
        y.clone()
    } else {
        x.clone()
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_nat_instmax_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Nat_instMax___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instMax", module = "Init.Data.Nat.Basic")] pub c_l_nat_instmax "Nat.instMax" = { obj(p_l_nat_instmax_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instTransLe", module = "Init.Data.Nat.Basic")] pub c_l_nat_insttransle "Nat.instTransLe" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instTransLeLt", module = "Init.Data.Nat.Basic")] pub c_l_nat_insttranslelt "Nat.instTransLeLt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instTransLt", module = "Init.Data.Nat.Basic")] pub c_l_nat_insttranslt "Nat.instTransLt" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.instTransLtLe", module = "Init.Data.Nat.Basic")] pub c_l_nat_insttransltle "Nat.instTransLtLe" = { boxed(0) } }
}
