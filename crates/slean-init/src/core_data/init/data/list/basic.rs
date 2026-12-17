//! Init/Data/List/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{BEq, BEqApi};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

type LOption<T> = lean_types::Option<T>;

/// `List.isSuffixOf? l₁ l₂`: the front of `l₂` when `l₁` ends it
/// (`(isPrefixOf? l₁.reverse l₂.reverse).map reverse`).
#[lean_obj::lean_export("List.isSuffixOf?", erased = [0], red_arg(x1, x2, x3))]
pub fn list_is_suffix_of_q(inst: BEq<Obj>, l1: List<Obj>, l2: List<Obj>) -> LOption<List<Obj>> {
    let beq = Closure::cast_ref(inst.beq());
    let a: Vec<Obj> = l1.iter().cloned().collect();
    let b: Vec<Obj> = l2.iter().cloned().collect();
    // `isPrefixOf?` over the reversed lists: each of `a`'s elements, last first, equals `b`'s
    // in the same position from the end.
    let mut j = b.len();
    for x in a.iter().rev() {
        if j == 0 {
            return LOption::none();
        }
        j -= 1;
        if beq.apply2(x.clone(), b[j].clone()).unbox() != Some(1) {
            return LOption::none();
        }
    }
    LOption::some(List::from_vec(b[..j].to_vec()))
}

/// `List.reverseAux l acc`: `l` reversed onto `acc`.
#[lean_obj::lean_export("List.reverseAux", erased = [0], red_arg(x1, x2))]
pub fn list_reverse_aux(l: List<Obj>, acc: List<Obj>) -> List<Obj> {
    l.iter().fold(acc, |acc, a| List::cons(a.clone(), acc))
}

/// `List.reverse l`.
#[lean_obj::lean_export("List.reverse", erased = [0], red_arg(x1))]
pub fn list_reverse(l: List<Obj>) -> List<Obj> {
    list_reverse_aux(l, List::nil())
}

/// `List.appendTR as bs`: `reverseAux as.reverse bs`.
#[lean_obj::lean_export("List.appendTR", erased = [0], red_arg(x1, x2))]
pub fn list_append_tr(as_: List<Obj>, bs: List<Obj>) -> List<Obj> {
    list_reverse_aux(list_reverse(as_), bs)
}

/// `List.isEmpty l`.
#[lean_obj::lean_export("List.isEmpty", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn list_is_empty(l: &List<Obj>) -> bool {
    l.iter().next().is_none()
}

/// `List.range.loop n acc`: `[0, …, n-1]` before `acc`.
#[lean_obj::lean_export("List.range.loop")]
pub fn list_range_loop(n: Nat, acc: List<Nat>) -> List<Nat> {
    let mut acc = acc;
    let mut n = n;
    while !n.is_zero() {
        n = n.sub(&Nat::small(1));
        acc = List::cons(n.clone(), acc);
    }
    acc
}

/// `List.range n`: `[0, …, n-1]`.
#[lean_obj::lean_export("List.range")]
pub fn list_range(n: Nat) -> List<Nat> {
    list_range_loop(n, List::nil())
}

/// `List.mapTR.loop f as acc`: `acc.reverse ++ as.map f`, `f` applied in order.
#[lean_obj::lean_export("List.mapTR.loop", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn list_map_tr_loop(f: Obj, xs: List<Obj>, acc: List<Obj>) -> List<Obj> {
    let f = Closure::cast_ref(&f);
    let mut out: Vec<Obj> = acc.iter().cloned().collect();
    out.reverse();
    out.extend(xs.iter().map(|x| f.apply1(x.clone())));
    List::from_vec(out)
}

/// `List.mapTR f as` (`List.map`'s tail-recursive implementation): `as.map f`.
#[lean_obj::lean_export("List.mapTR", erased = [0, 1], red_arg(x2, x3))]
pub fn list_map_tr(f: Obj, xs: List<Obj>) -> List<Obj> {
    let f = Closure::cast_ref(&f);
    List::from_vec(xs.iter().map(|x| f.apply1(x.clone())).collect())
}

/// `List.filterTR.loop p as acc` (`_redArg`): `acc.reverse ++ as.filter p`.
#[lean_obj::lean_export("List.filterTR.loop._redArg")]
pub fn list_filter_tr_loop_red_arg(p: Obj, xs: Obj, acc: Obj) -> Obj {
    let p = Closure::cast_ref(&p);
    let mut out: Vec<Obj> = List::<Obj>::cast_ref(&acc).iter().cloned().collect();
    out.reverse();
    out.extend(
        List::<Obj>::cast_ref(&xs)
            .iter()
            .filter(|x| p.apply1((*x).clone()).unbox() == Some(1))
            .cloned(),
    );
    List::from_vec(out).into_obj()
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
    lean_obj::lean_const! { #[lean_obj::lean_export("List.lex._auto_1", module = "Init.Data.List.Basic")] pub c_l_list_lex_auto_1 "List.lex._auto_1" = {
        let v5327_x_1 = s(")");
        let v5328_x_1 = f_l_lean_mkatom(v5327_x_1.clone());
        let v5323_x_1 = c_l_list_lex_auto_1_closed_40();
        let v5321_x_1 = s("<");
        let v5322_x_1 = f_l_lean_mkatom(v5321_x_1.clone());
        let v5319_x_1 = c_l_list_lex_auto_1_closed_40();
        let v5319_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5322_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5319_x_2.clone()).push(v5319_x_1.clone()));
        let v5323_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5322_x_2.clone()).push(v5322_x_1.clone()));
        let v5324_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5323_x_2.clone()).push(v5323_x_1.clone()));
        let v5311_x_1 = s("term_<_");
        let v5324_x_2 = f_l_lean_name_mkstr1(v5311_x_1.clone());
        let v5324_x_3 = boxed(2);
        let v5325_x_1 = ctor(1, [v5324_x_3.clone(), v5324_x_2.clone(), v5324_x_1.clone()], 0).finish();
        let v5306_x_1 = c_l_list_lex_auto_1_closed_28();
        let v5298_x_1 = s("(");
        let v5299_x_1 = f_l_lean_mkatom(v5298_x_1.clone());
        let v5299_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5306_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5299_x_2.clone()).push(v5299_x_1.clone()));
        let v5308_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5306_x_2.clone()).push(v5306_x_1.clone()));
        let v5296_x_1 = s("hygienicLParen");
        let v5296_x_2 = c_l_list_lex_auto_1_closed_14();
        let v5296_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5296_x_4 = c_l_list_lex_auto_1_closed_0();
        let v5308_x_2 = f_l_lean_name_mkstr4(v5296_x_4.clone(), v5296_x_3.clone(), v5296_x_2.clone(), v5296_x_1.clone());
        let v5308_x_3 = boxed(2);
        let v5309_x_1 = ctor(1, [v5308_x_3.clone(), v5308_x_2.clone(), v5308_x_1.clone()], 0).finish();
        let v5309_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5325_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5309_x_2.clone()).push(v5309_x_1.clone()));
        let v5328_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5325_x_2.clone()).push(v5325_x_1.clone()));
        let v5329_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5328_x_2.clone()).push(v5328_x_1.clone()));
        let v5294_x_1 = s("paren");
        let v5294_x_2 = c_l_list_lex_auto_1_closed_14();
        let v5294_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5294_x_4 = c_l_list_lex_auto_1_closed_0();
        let v5329_x_2 = f_l_lean_name_mkstr4(v5294_x_4.clone(), v5294_x_3.clone(), v5294_x_2.clone(), v5294_x_1.clone());
        let v5329_x_3 = boxed(2);
        let v5330_x_1 = ctor(1, [v5329_x_3.clone(), v5329_x_2.clone(), v5329_x_1.clone()], 0).finish();
        let v5291_x_1 = c_l_list_lex_auto_1_closed_10();
        let v5292_x_1 = f_l_lean_mkatom(v5291_x_1.clone());
        let v5292_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5330_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5292_x_2.clone()).push(v5292_x_1.clone()));
        let v5331_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5330_x_2.clone()).push(v5330_x_1.clone()));
        let v5290_x_1 = c_l_list_lex_auto_1_closed_10();
        let v5290_x_2 = c_l_list_lex_auto_1_closed_2();
        let v5290_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5290_x_4 = c_l_list_lex_auto_1_closed_0();
        let v5331_x_2 = f_l_lean_name_mkstr4(v5290_x_4.clone(), v5290_x_3.clone(), v5290_x_2.clone(), v5290_x_1.clone());
        let v5331_x_3 = boxed(2);
        let v5332_x_1 = ctor(1, [v5331_x_3.clone(), v5331_x_2.clone(), v5331_x_1.clone()], 0).finish();
        let v5332_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5333_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5332_x_2.clone()).push(v5332_x_1.clone()));
        let v5341_x_1 = s("null");
        let v5333_x_2 = f_l_lean_name_mkstr1(v5341_x_1.clone());
        let v5333_x_3 = boxed(2);
        let v5334_x_1 = ctor(1, [v5333_x_3.clone(), v5333_x_2.clone(), v5333_x_1.clone()], 0).finish();
        let v5334_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5335_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5334_x_2.clone()).push(v5334_x_1.clone()));
        let v5339_x_1 = s("tacticSeq1Indented");
        let v5339_x_2 = c_l_list_lex_auto_1_closed_2();
        let v5339_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5339_x_4 = c_l_list_lex_auto_1_closed_0();
        let v5335_x_2 = f_l_lean_name_mkstr4(v5339_x_4.clone(), v5339_x_3.clone(), v5339_x_2.clone(), v5339_x_1.clone());
        let v5335_x_3 = boxed(2);
        let v5336_x_1 = ctor(1, [v5335_x_3.clone(), v5335_x_2.clone(), v5335_x_1.clone()], 0).finish();
        let v5336_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5337_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5336_x_2.clone()).push(v5336_x_1.clone()));
        let v5318_x_1 = s("tacticSeq");
        let v5318_x_2 = c_l_list_lex_auto_1_closed_2();
        let v5318_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5318_x_4 = c_l_list_lex_auto_1_closed_0();
        let v5337_x_2 = f_l_lean_name_mkstr4(v5318_x_4.clone(), v5318_x_3.clone(), v5318_x_2.clone(), v5318_x_1.clone());
        let v5337_x_3 = boxed(2);
        ctor(1, [v5337_x_3.clone(), v5337_x_2.clone(), v5337_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_0 "List.lex._auto_1._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_1 "List.lex._auto_1._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_10 "List.lex._auto_1._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_14 "List.lex._auto_1._closed_14" = { s("Term") } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_2 "List.lex._auto_1._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_28 "List.lex._auto_1._closed_28" = {
        let v5304_x_1 = boxed(0);
        let v5304_x_2 = boxed(0);
        let v5303_x_1 = nat(11);
        let v5303_x_2 = nat(0);
        let v5303_x_3 = s("[anonymous]");
        let v5304_x_3 = ctor(0, [v5303_x_3.clone(), v5303_x_2.clone(), v5303_x_1.clone()], 0).finish();
        let v5304_x_4 = boxed(2);
        let v5305_x_1 = ctor(3, [v5304_x_4.clone(), v5304_x_3.clone(), v5304_x_2.clone(), v5304_x_1.clone()], 0).finish();
        let v5305_x_2 = c_l_list_lex_auto_1_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5305_x_2.clone()).push(v5305_x_1.clone()));
        let v5301_x_1 = s("hygieneInfo");
        let x_2 = f_l_lean_name_mkstr1(v5301_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_40 "List.lex._auto_1._closed_40" = {
        let v5317_x_1 = c_l_list_lex_auto_1_closed_28();
        let v5315_x_1 = s("·");
        let v5316_x_1 = f_l_lean_mkatom(v5315_x_1.clone());
        let v5316_x_2 = c_l_list_lex_auto_1_closed_5();
        let v5317_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5316_x_2.clone()).push(v5316_x_1.clone()));
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5317_x_2.clone()).push(v5317_x_1.clone()));
        let v5313_x_1 = s("cdot");
        let v5313_x_2 = c_l_list_lex_auto_1_closed_14();
        let v5313_x_3 = c_l_list_lex_auto_1_closed_1();
        let v5313_x_4 = c_l_list_lex_auto_1_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v5313_x_4.clone(), v5313_x_3.clone(), v5313_x_2.clone(), v5313_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_list_lex_auto_1_closed_5 "List.lex._auto_1._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
}
