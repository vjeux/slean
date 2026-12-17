//! Init/Data/Array/QSort/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Array.qsort`, the
//! in-place quicksort, as its compiled generic form runs it (`lt` a closure).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};

/// `lt a b` of an `α → α → Bool` closure.
fn lt(f: &Closure, a: &Obj, b: &Obj) -> bool {
    f.apply2(a.clone(), b.clone()).unbox() == Some(1)
}

/// `qpartition as lt lo hi` (`lo < hi`): the median of `as[lo]`, `as[mid]` and `as[hi]` swapped
/// to `hi` as the pivot, then every element of `as[lo:hi]` less than it swapped down in turn and
/// the pivot swapped to the end of those; the pivot's index.
fn qpartition(f: &Closure, xs: &mut [Obj], lo: usize, hi: usize) -> usize {
    let mid = (lo + hi) / 2;
    if lt(f, &xs[mid], &xs[lo]) {
        xs.swap(lo, mid);
    }
    if lt(f, &xs[hi], &xs[lo]) {
        xs.swap(lo, hi);
    }
    if lt(f, &xs[mid], &xs[hi]) {
        xs.swap(mid, hi);
    }
    let pivot = xs[hi].clone();
    let mut i = lo;
    for k in lo..hi {
        if lt(f, &xs[k], &pivot) {
            xs.swap(i, k);
            i += 1;
        }
    }
    xs.swap(i, hi);
    i
}

/// `qsort.sort as lo hi`: `as[lo..=hi]` sorted; the outer recursive call
/// (`sort (sort as lo mid) (mid+1) hi`) is a tail call, so a loop.
fn sort(f: &Closure, xs: &mut [Obj], mut lo: usize, hi: usize) {
    while lo < hi {
        let mid = qpartition(f, xs, lo, hi);
        if mid >= hi {
            return;
        }
        sort(f, xs, lo, mid);
        lo = mid + 1;
    }
}

/// `Array.qsort as lt lo hi` (`_redArg`): `as[lo..=hi]` sorted by `lt`, in place when `as` is
/// exclusive (else on a copy, as `Array.swap` does), the bounds clamped to the array
/// (`lo := min lo (as.size - 1)`, `hi := max lo (min hi (as.size - 1))`).
#[lean_obj::lean_export("Array.qsort._redArg")]
pub fn array_qsort_red_arg(xs: Obj, lt: Obj, lo: Obj, hi: Obj) -> Obj {
    let mut xs = LArray::<Obj>::from_obj(xs);
    let n = xs.len();
    if n == 0 {
        return xs.into_obj();
    }
    let small = |o: Obj| Nat::from_obj(o).to_small().unwrap_or(usize::MAX);
    let lo = small(lo).min(n - 1);
    let hi = lo.max(small(hi).min(n - 1));
    if lo < hi {
        let f = Closure::from_obj(lt);
        sort(&f, xs.make_mut().as_mut_slice(), lo, hi);
    }
    xs.into_obj()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.qpartition._auto_1", module = "Init.Data.Array.QSort.Basic")] pub c_l_array_qpartition_auto_1 "Array.qpartition._auto_1" = { c_l_array_qpartition_auto_1_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_0 "Array.qpartition._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_1 "Array.qpartition._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_10 "Array.qpartition._auto_1._closed_10" = { s("omega") } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_2 "Array.qpartition._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_26 "Array.qpartition._auto_1._closed_26" = {
        let v9_x_1 = c_l_array_qpartition_auto_1_closed_5();
        let v9_x_2 = c_l_array_qpartition_auto_1_closed_9();
        let v9_x_3 = boxed(2);
        let v10_x_1 = ctor(1, [v9_x_3.clone(), v9_x_2.clone(), v9_x_1.clone()], 0).finish();
        let v10_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v11_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v10_x_2.clone()).push(v10_x_1.clone()));
        let v8_x_1 = s("optConfig");
        let v8_x_2 = c_l_array_qpartition_auto_1_closed_2();
        let v8_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v8_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let v11_x_2 = f_l_lean_name_mkstr4(v8_x_4.clone(), v8_x_3.clone(), v8_x_2.clone(), v8_x_1.clone());
        let v11_x_3 = boxed(2);
        let v12_x_1 = ctor(1, [v11_x_3.clone(), v11_x_2.clone(), v11_x_1.clone()], 0).finish();
        let v5_x_1 = c_l_array_qpartition_auto_1_closed_10();
        let v6_x_1 = f_l_lean_mkatom(v5_x_1.clone());
        let v6_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v12_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v6_x_2.clone()).push(v6_x_1.clone()));
        let v13_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v12_x_2.clone()).push(v12_x_1.clone()));
        let v4_x_1 = c_l_array_qpartition_auto_1_closed_10();
        let v4_x_2 = c_l_array_qpartition_auto_1_closed_2();
        let v4_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v4_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let v13_x_2 = f_l_lean_name_mkstr4(v4_x_4.clone(), v4_x_3.clone(), v4_x_2.clone(), v4_x_1.clone());
        let v13_x_3 = boxed(2);
        let v14_x_1 = ctor(1, [v13_x_3.clone(), v13_x_2.clone(), v13_x_1.clone()], 0).finish();
        let v14_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v15_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v14_x_2.clone()).push(v14_x_1.clone()));
        let v15_x_2 = c_l_array_qpartition_auto_1_closed_9();
        let v15_x_3 = boxed(2);
        let v16_x_1 = ctor(1, [v15_x_3.clone(), v15_x_2.clone(), v15_x_1.clone()], 0).finish();
        let v16_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v17_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v16_x_2.clone()).push(v16_x_1.clone()));
        let v17_x_2 = c_l_array_qpartition_auto_1_closed_7();
        let v17_x_3 = boxed(2);
        let v18_x_1 = ctor(1, [v17_x_3.clone(), v17_x_2.clone(), v17_x_1.clone()], 0).finish();
        let v18_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v18_x_2.clone()).push(v18_x_1.clone()));
        let x_2 = c_l_array_qpartition_auto_1_closed_4();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_4 "Array.qpartition._auto_1._closed_4" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_array_qpartition_auto_1_closed_2();
        let x_3 = c_l_array_qpartition_auto_1_closed_1();
        let x_4 = c_l_array_qpartition_auto_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_5 "Array.qpartition._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_7 "Array.qpartition._auto_1._closed_7" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_array_qpartition_auto_1_closed_2();
        let x_3 = c_l_array_qpartition_auto_1_closed_1();
        let x_4 = c_l_array_qpartition_auto_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qpartition_auto_1_closed_9 "Array.qpartition._auto_1._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.qpartition._auto_3", module = "Init.Data.Array.QSort.Basic")] pub c_l_array_qpartition_auto_3 "Array.qpartition._auto_3" = { c_l_array_qpartition_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.qpartition._auto_5", module = "Init.Data.Array.QSort.Basic")] pub c_l_array_qpartition_auto_5 "Array.qpartition._auto_5" = { c_l_array_qpartition_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Array.qsort._auto_1", module = "Init.Data.Array.QSort.Basic")] pub c_l_array_qsort_auto_1 "Array.qsort._auto_1" = {
        let v52_x_1 = s(")");
        let v53_x_1 = f_l_lean_mkatom(v52_x_1.clone());
        let v48_x_1 = c_l_array_qsort_auto_1_closed_30();
        let v46_x_1 = s("<");
        let v47_x_1 = f_l_lean_mkatom(v46_x_1.clone());
        let v44_x_1 = c_l_array_qsort_auto_1_closed_30();
        let v44_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v47_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v44_x_2.clone()).push(v44_x_1.clone()));
        let v48_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v47_x_2.clone()).push(v47_x_1.clone()));
        let v49_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v48_x_2.clone()).push(v48_x_1.clone()));
        let v36_x_1 = s("term_<_");
        let v49_x_2 = f_l_lean_name_mkstr1(v36_x_1.clone());
        let v49_x_3 = boxed(2);
        let v50_x_1 = ctor(1, [v49_x_3.clone(), v49_x_2.clone(), v49_x_1.clone()], 0).finish();
        let v31_x_1 = c_l_array_qsort_auto_1_closed_18();
        let v23_x_1 = s("(");
        let v24_x_1 = f_l_lean_mkatom(v23_x_1.clone());
        let v24_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v31_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v24_x_2.clone()).push(v24_x_1.clone()));
        let v33_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v31_x_2.clone()).push(v31_x_1.clone()));
        let v66_x_1 = s("hygienicLParen");
        let v66_x_2 = c_l_array_qsort_auto_1_closed_4();
        let v66_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v66_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let v33_x_2 = f_l_lean_name_mkstr4(v66_x_4.clone(), v66_x_3.clone(), v66_x_2.clone(), v66_x_1.clone());
        let v33_x_3 = boxed(2);
        let v34_x_1 = ctor(1, [v33_x_3.clone(), v33_x_2.clone(), v33_x_1.clone()], 0).finish();
        let v34_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v50_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v34_x_2.clone()).push(v34_x_1.clone()));
        let v53_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v50_x_2.clone()).push(v50_x_1.clone()));
        let v54_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v53_x_2.clone()).push(v53_x_1.clone()));
        let v64_x_1 = s("paren");
        let v64_x_2 = c_l_array_qsort_auto_1_closed_4();
        let v64_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v64_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let v54_x_2 = f_l_lean_name_mkstr4(v64_x_4.clone(), v64_x_3.clone(), v64_x_2.clone(), v64_x_1.clone());
        let v54_x_3 = boxed(2);
        let v55_x_1 = ctor(1, [v54_x_3.clone(), v54_x_2.clone(), v54_x_1.clone()], 0).finish();
        let v32_x_1 = c_l_array_qsort_auto_1_closed_0();
        let v43_x_1 = f_l_lean_mkatom(v32_x_1.clone());
        let v43_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v55_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v43_x_2.clone()).push(v43_x_1.clone()));
        let v56_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v55_x_2.clone()).push(v55_x_1.clone()));
        let v22_x_1 = c_l_array_qsort_auto_1_closed_0();
        let v22_x_2 = c_l_array_qpartition_auto_1_closed_2();
        let v22_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v22_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let v56_x_2 = f_l_lean_name_mkstr4(v22_x_4.clone(), v22_x_3.clone(), v22_x_2.clone(), v22_x_1.clone());
        let v56_x_3 = boxed(2);
        let v57_x_1 = ctor(1, [v56_x_3.clone(), v56_x_2.clone(), v56_x_1.clone()], 0).finish();
        let v57_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v58_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v57_x_2.clone()).push(v57_x_1.clone()));
        let v58_x_2 = c_l_array_qpartition_auto_1_closed_9();
        let v58_x_3 = boxed(2);
        let v59_x_1 = ctor(1, [v58_x_3.clone(), v58_x_2.clone(), v58_x_1.clone()], 0).finish();
        let v59_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v60_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v59_x_2.clone()).push(v59_x_1.clone()));
        let v60_x_2 = c_l_array_qpartition_auto_1_closed_7();
        let v60_x_3 = boxed(2);
        let v61_x_1 = ctor(1, [v60_x_3.clone(), v60_x_2.clone(), v60_x_1.clone()], 0).finish();
        let v61_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v62_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v61_x_2.clone()).push(v61_x_1.clone()));
        let v62_x_2 = c_l_array_qpartition_auto_1_closed_4();
        let v62_x_3 = boxed(2);
        ctor(1, [v62_x_3.clone(), v62_x_2.clone(), v62_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qsort_auto_1_closed_0 "Array.qsort._auto_1._closed_0" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_array_qsort_auto_1_closed_18 "Array.qsort._auto_1._closed_18" = {
        let v29_x_1 = boxed(0);
        let v29_x_2 = boxed(0);
        let v28_x_1 = nat(11);
        let v28_x_2 = nat(0);
        let v28_x_3 = s("[anonymous]");
        let v29_x_3 = ctor(0, [v28_x_3.clone(), v28_x_2.clone(), v28_x_1.clone()], 0).finish();
        let v29_x_4 = boxed(2);
        let v30_x_1 = ctor(3, [v29_x_4.clone(), v29_x_3.clone(), v29_x_2.clone(), v29_x_1.clone()], 0).finish();
        let v30_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v30_x_2.clone()).push(v30_x_1.clone()));
        let v26_x_1 = s("hygieneInfo");
        let x_2 = f_l_lean_name_mkstr1(v26_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qsort_auto_1_closed_30 "Array.qsort._auto_1._closed_30" = {
        let v42_x_1 = c_l_array_qsort_auto_1_closed_18();
        let v40_x_1 = s("·");
        let v41_x_1 = f_l_lean_mkatom(v40_x_1.clone());
        let v41_x_2 = c_l_array_qpartition_auto_1_closed_5();
        let v42_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v41_x_2.clone()).push(v41_x_1.clone()));
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v42_x_2.clone()).push(v42_x_1.clone()));
        let v38_x_1 = s("cdot");
        let v38_x_2 = c_l_array_qsort_auto_1_closed_4();
        let v38_x_3 = c_l_array_qpartition_auto_1_closed_1();
        let v38_x_4 = c_l_array_qpartition_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v38_x_4.clone(), v38_x_3.clone(), v38_x_2.clone(), v38_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_array_qsort_auto_1_closed_4 "Array.qsort._auto_1._closed_4" = { s("Term") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_2", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qpartition_auto_2 "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_2" = {
        c_l_array_qpartition_auto_1_closed_26()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_4", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qpartition_auto_4 "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_4" = {
        c_l_array_qpartition_auto_1_closed_26()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_6", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qpartition_auto_6 "_private.Init.Data.Array.QSort.Basic.0.Array.qpartition._auto_6" = {
        c_l_array_qpartition_auto_1_closed_26()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_2", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qsort_auto_2 "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_2" = { c_l_array_qpartition_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_4", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qsort_auto_4 "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_4" = { c_l_array_qpartition_auto_1_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_6", module = "Init.Data.Array.QSort.Basic")] pub c_l_private_init_data_array_qsort_basic_0_array_qsort_auto_6 "_private.Init.Data.Array.QSort.Basic.0.Array.qsort._auto_6" = { c_l_array_qpartition_auto_1_closed_26() } }
}
