//! `Init.Data.Nat.Fold` (src/Init/Data/Nat/Fold.lean, Lean v4.37.0): folding over the naturals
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
        a = f
            .clone()
            .into_apply3(n.sub(&j).into_obj(), Obj::boxed(0), a);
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

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfold_add._auto_5", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfold_add_auto_5 "Nat.dfold_add._auto_5" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfold._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfold_auto_1 "Nat.dfold._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfold_congr._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfold_congr_auto_1 "Nat.dfold_congr._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfold_succ._auto_3", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfold_succ_auto_3 "Nat.dfold_succ._auto_3" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfold_zero._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfold_zero_auto_1 "Nat.dfold_zero._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfoldRev_add._auto_5", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfoldrev_add_auto_5 "Nat.dfoldRev_add._auto_5" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfoldRev._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfoldrev_auto_1 "Nat.dfoldRev._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfoldRev_congr._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfoldrev_congr_auto_1 "Nat.dfoldRev_congr._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfoldRev_succ._auto_3", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfoldrev_succ_auto_3 "Nat.dfoldRev_succ._auto_3" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Nat.dfoldRev_zero._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_nat_dfoldrev_zero_auto_1 "Nat.dfoldRev_zero._auto_1" = { c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Nat.Fold.0.Nat.apply_dfoldCast._auto_3", module = "Init.Data.Nat.Fold")] pub c_l_private_init_data_nat_fold_0_nat_apply_dfoldcast_auto_3 "_private.Init.Data.Nat.Fold.0.Nat.apply_dfoldCast._auto_3" = {
        c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Nat.Fold.0.Nat.dfold_loop_succ._auto_5", module = "Init.Data.Nat.Fold")] pub c_l_private_init_data_nat_fold_0_nat_dfold_loop_succ_auto_5 "_private.Init.Data.Nat.Fold.0.Nat.dfold_loop_succ._auto_5" = {
        c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1", module = "Init.Data.Nat.Fold")] pub c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1" = {
        c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_0 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_1 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_10 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_10" = { s("omega") } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_2 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_26" = {
        let v5425_x_1 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let v5425_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_9();
        let v5425_x_3 = boxed(2);
        let v5426_x_1 = ctor(1, [v5425_x_3.clone(), v5425_x_2.clone(), v5425_x_1.clone()], 0).finish();
        let v5426_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let v5427_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5426_x_2.clone()).push(v5426_x_1.clone()));
        let v5424_x_1 = s("optConfig");
        let v5424_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_2();
        let v5424_x_3 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_1();
        let v5424_x_4 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_0();
        let v5427_x_2 = f_l_lean_name_mkstr4(v5424_x_4.clone(), v5424_x_3.clone(), v5424_x_2.clone(), v5424_x_1.clone());
        let v5427_x_3 = boxed(2);
        let v5428_x_1 = ctor(1, [v5427_x_3.clone(), v5427_x_2.clone(), v5427_x_1.clone()], 0).finish();
        let v5421_x_1 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_10();
        let v5422_x_1 = f_l_lean_mkatom(v5421_x_1.clone());
        let v5422_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let v5428_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5422_x_2.clone()).push(v5422_x_1.clone()));
        let v5429_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5428_x_2.clone()).push(v5428_x_1.clone()));
        let v5420_x_1 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_10();
        let v5420_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_2();
        let v5420_x_3 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_1();
        let v5420_x_4 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_0();
        let v5429_x_2 = f_l_lean_name_mkstr4(v5420_x_4.clone(), v5420_x_3.clone(), v5420_x_2.clone(), v5420_x_1.clone());
        let v5429_x_3 = boxed(2);
        let v5430_x_1 = ctor(1, [v5429_x_3.clone(), v5429_x_2.clone(), v5429_x_1.clone()], 0).finish();
        let v5430_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let v5431_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5430_x_2.clone()).push(v5430_x_1.clone()));
        let v5431_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_9();
        let v5431_x_3 = boxed(2);
        let v5432_x_1 = ctor(1, [v5431_x_3.clone(), v5431_x_2.clone(), v5431_x_1.clone()], 0).finish();
        let v5432_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let v5433_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5432_x_2.clone()).push(v5432_x_1.clone()));
        let v5438_x_1 = s("tacticSeq1Indented");
        let v5438_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_2();
        let v5438_x_3 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_1();
        let v5438_x_4 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_0();
        let v5433_x_2 = f_l_lean_name_mkstr4(v5438_x_4.clone(), v5438_x_3.clone(), v5438_x_2.clone(), v5438_x_1.clone());
        let v5433_x_3 = boxed(2);
        let v5434_x_1 = ctor(1, [v5433_x_3.clone(), v5433_x_2.clone(), v5433_x_1.clone()], 0).finish();
        let v5434_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5434_x_2.clone()).push(v5434_x_1.clone()));
        let v5436_x_1 = s("tacticSeq");
        let v5436_x_2 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_2();
        let v5436_x_3 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_1();
        let v5436_x_4 = c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v5436_x_4.clone(), v5436_x_3.clone(), v5436_x_2.clone(), v5436_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_5 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_5" = {
        let _x_1 = nat(0);
        obj(lean_obj::LArray::<lean_obj::Obj>::new())
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_9 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast._auto_1._closed_9" = {
        let x_1 = s("null");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Nat.Fold.0.Nat.dfoldCast_eq_dfoldCast_iff._auto_9", module = "Init.Data.Nat.Fold")] pub c_l_private_init_data_nat_fold_0_nat_dfoldcast_eq_dfoldcast_iff_auto_9 "_private.Init.Data.Nat.Fold.0.Nat.dfoldCast_eq_dfoldCast_iff._auto_9" = {
        c_l_private_init_data_nat_fold_0_nat_dfoldcast_auto_1_closed_26()
    } }
}
