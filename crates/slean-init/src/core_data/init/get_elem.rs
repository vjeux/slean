//! Init/GetElem.lean (Lean 4, Apache 2.0): `List.get?Internal` (spec 002 FR29).

use lean_obj::{Nat, Obj, Value};
use lean_types::prelude::*;
use lean_types::{List, ListApi};

/// `List.get?Internal as i`: the element at `i`, `none` past the end.
#[lean_obj::lean_export("List.get?Internal", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn list_get_q_internal(as_: &List<Obj>, i: Nat) -> lean_types::Option<Obj> {
    // A position beyond `u64` is beyond the end of every list.
    let found = i
        .to_u64()
        .and_then(|i| usize::try_from(i).ok())
        .and_then(|i| as_.iter().nth(i));
    match found {
        Some(a) => lean_types::Option::some(a.clone()),
        None => lean_types::Option::none(),
    }
}

/// `Syntax.instGetElemNatTrue`'s `getElem stx i _` (`_lam_0`): `stx.getArg i`.
#[lean_obj::lean_export("Lean.Syntax.instGetElemNatTrue._lam_0", erased = [2], boxed)]
pub fn syntax_get_elem_lam(stx: &Obj, i: &Obj) -> Obj {
    use lean_types::init::prelude::Syntax;
    crate::core_data::init::prelude::syntax_get_arg(Syntax::cast_ref(stx), Nat::cast_ref(i))
        .into_obj()
}

/// `outOfBounds` (`_redArg`, over the `Inhabited` instance): `panic! "index out of bounds"`.
#[lean_obj::lean_export("outOfBounds._redArg", boxed)]
pub fn out_of_bounds_red_arg(inst: &Obj) -> Obj {
    lean_obj::lean_h::panic_fn_borrowed(
        inst,
        lean_obj::LString::new("PANIC at outOfBounds Init.GetElem:18:2: index out of bounds"),
    )
}

/// `List.get!Internal as i` (`_redArg`, over the `Inhabited` instance): `as[i]`, or
/// `panic! "invalid index"`.
#[lean_obj::lean_export("List.get!Internal._redArg", boxed)]
pub fn list_get_bang_internal_red_arg(inst: &Obj, xs: &Obj, i: Obj) -> Obj {
    let i = Nat::from_obj(i).to_small().unwrap_or(usize::MAX);
    match List::<Obj>::cast_ref(xs).iter().nth(i) {
        Some(a) => a.clone(),
        None => lean_obj::lean_h::panic_fn_borrowed(
            inst,
            lean_obj::LString::new("PANIC at List.get!Internal Init.GetElem:333:18: invalid index"),
        ),
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_syntax_instgetelemnattrue_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Syntax_instGetElemNatTrue___lam__0___boxed" / 3;
    }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_13" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_28" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_30 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_30" = {
        let x_1 = s("tacticSeq");
        let x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_32 "«_aux_Init_GetElem___macroRules_term__[_]_1»._closed_32" = {
        let x_1 = s("tacticSeq1Indented");
        let x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_x21_1_closed_0 "«_aux_Init_GetElem___macroRules_term__[_]_!_1»._closed_0" = { s("getElem!") } }
    lean_obj::lean_const! { pub(crate) c_l_aux_init_getelem_macrorules_term_x5b_x5d_x3f_1_closed_0 "«_aux_Init_GetElem___macroRules_term__[_]_?_1»._closed_0" = { s("getElem?") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("LawfulGetElem.getElem!_def._autoParam", module = "Init.GetElem")] pub c_l_lawfulgetelem_getelem_x21_def_autoparam "LawfulGetElem.getElem!_def._autoParam" = {
        let v708_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v704_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_44();
        let v698_x_1 = boxed(0);
        let v697_x_1 = c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_10();
        let v698_x_2 = f_l_lean_name_mkstr1(v697_x_1.clone());
        let v696_x_1 = nat(22);
        let v696_x_2 = nat(0);
        let v696_x_3 = c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_10();
        let v698_x_3 = ctor(0, [v696_x_3.clone(), v696_x_2.clone(), v696_x_1.clone()], 0).finish();
        let v698_x_4 = boxed(2);
        let v699_x_1 = ctor(3, [v698_x_4.clone(), v698_x_3.clone(), v698_x_2.clone(), v698_x_1.clone()], 0).finish();
        let v699_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_36();
        let v700_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v699_x_2.clone()).push(v699_x_1.clone()));
        let v700_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_35();
        let v700_x_3 = boxed(2);
        let v701_x_1 = ctor(1, [v700_x_3.clone(), v700_x_2.clone(), v700_x_1.clone()], 0).finish();
        let v721_x_1 = c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_6();
        let v720_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_40();
        let v719_x_1 = c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_6();
        let v695_x_1 = boxed(0);
        let v88_x_1 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_x21_1_closed_0();
        let v695_x_2 = f_l_lean_name_mkstr1(v88_x_1.clone());
        let v694_x_1 = nat(8);
        let v694_x_2 = nat(0);
        let v694_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_x21_1_closed_0();
        let v695_x_3 = ctor(0, [v694_x_3.clone(), v694_x_2.clone(), v694_x_1.clone()], 0).finish();
        let v695_x_4 = boxed(2);
        let v705_x_1 = ctor(3, [v695_x_4.clone(), v695_x_3.clone(), v695_x_2.clone(), v695_x_1.clone()], 0).finish();
        let v705_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_36();
        let v716_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v705_x_2.clone()).push(v705_x_1.clone()));
        let v716_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_35();
        let v716_x_3 = boxed(2);
        let v717_x_1 = ctor(1, [v716_x_3.clone(), v716_x_2.clone(), v716_x_1.clone()], 0).finish();
        let v717_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v719_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v717_x_2.clone()).push(v717_x_1.clone()));
        let v720_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v719_x_2.clone()).push(v719_x_1.clone()));
        let v721_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v720_x_2.clone()).push(v720_x_1.clone()));
        let v701_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v721_x_2.clone()).push(v721_x_1.clone()));
        let v702_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v701_x_2.clone()).push(v701_x_1.clone()));
        let v702_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v702_x_3 = boxed(2);
        let v703_x_1 = ctor(1, [v702_x_3.clone(), v702_x_2.clone(), v702_x_1.clone()], 0).finish();
        let v703_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_33();
        let v704_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v703_x_2.clone()).push(v703_x_1.clone()));
        let v706_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v704_x_2.clone()).push(v704_x_1.clone()));
        let v706_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v706_x_3 = boxed(2);
        let v707_x_1 = ctor(1, [v706_x_3.clone(), v706_x_2.clone(), v706_x_1.clone()], 0).finish();
        let v707_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_31();
        let v708_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v707_x_2.clone()).push(v707_x_1.clone()));
        let v709_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v708_x_2.clone()).push(v708_x_1.clone()));
        let v709_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_18();
        let v709_x_3 = boxed(2);
        let v710_x_1 = ctor(1, [v709_x_3.clone(), v709_x_2.clone(), v709_x_1.clone()], 0).finish();
        let v710_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_9();
        let v711_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v710_x_2.clone()).push(v710_x_1.clone()));
        let v711_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v711_x_3 = boxed(2);
        let v712_x_1 = ctor(1, [v711_x_3.clone(), v711_x_2.clone(), v711_x_1.clone()], 0).finish();
        let v712_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v713_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v712_x_2.clone()).push(v712_x_1.clone()));
        let v713_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_32();
        let v713_x_3 = boxed(2);
        let v714_x_1 = ctor(1, [v713_x_3.clone(), v713_x_2.clone(), v713_x_1.clone()], 0).finish();
        let v714_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v715_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v714_x_2.clone()).push(v714_x_1.clone()));
        let v715_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_30();
        let v715_x_3 = boxed(2);
        ctor(1, [v715_x_3.clone(), v715_x_2.clone(), v715_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_10 "LawfulGetElem.getElem!_def._autoParam._closed_10" = { s("outOfBounds_eq_default") } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x21_def_autoparam_closed_6 "LawfulGetElem.getElem!_def._autoParam._closed_6" = { let x_1 = s(","); f_l_lean_mkatom(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("LawfulGetElem.getElem?_def._autoParam", module = "Init.GetElem")] pub c_l_lawfulgetelem_getelem_x3f_def_autoparam "LawfulGetElem.getElem?_def._autoParam" = {
        let v763_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v761_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_54();
        let v762_x_1 = f_l_lean_mkatom(v761_x_1.clone());
        let v762_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v763_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v762_x_2.clone()).push(v762_x_1.clone()));
        let v764_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v763_x_2.clone()).push(v763_x_1.clone()));
        let v760_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_54();
        let v760_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let v760_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let v760_x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        let v764_x_2 = f_l_lean_name_mkstr4(v760_x_4.clone(), v760_x_3.clone(), v760_x_2.clone(), v760_x_1.clone());
        let v764_x_3 = boxed(2);
        let v766_x_1 = ctor(1, [v764_x_3.clone(), v764_x_2.clone(), v764_x_1.clone()], 0).finish();
        let v758_x_1 = s("<;>");
        let v759_x_1 = f_l_lean_mkatom(v758_x_1.clone());
        let v754_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v751_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_44();
        let v748_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_40();
        let v748_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v749_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v748_x_2.clone()).push(v748_x_1.clone()));
        let v749_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v749_x_3 = boxed(2);
        let v750_x_1 = ctor(1, [v749_x_3.clone(), v749_x_2.clone(), v749_x_1.clone()], 0).finish();
        let v750_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_33();
        let v751_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v750_x_2.clone()).push(v750_x_1.clone()));
        let v752_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v751_x_2.clone()).push(v751_x_1.clone()));
        let v752_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v752_x_3 = boxed(2);
        let v753_x_1 = ctor(1, [v752_x_3.clone(), v752_x_2.clone(), v752_x_1.clone()], 0).finish();
        let v753_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_31();
        let v754_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v753_x_2.clone()).push(v753_x_1.clone()));
        let v755_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v754_x_2.clone()).push(v754_x_1.clone()));
        let v755_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_18();
        let v755_x_3 = boxed(2);
        let v756_x_1 = ctor(1, [v755_x_3.clone(), v755_x_2.clone(), v755_x_1.clone()], 0).finish();
        let v756_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v759_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v756_x_2.clone()).push(v756_x_1.clone()));
        let v766_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v759_x_2.clone()).push(v759_x_1.clone()));
        let v767_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v766_x_2.clone()).push(v766_x_1.clone()));
        let v728_x_1 = s("tactic_<;>_");
        let v728_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let v728_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let v728_x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        let v767_x_2 = f_l_lean_name_mkstr4(v728_x_4.clone(), v728_x_3.clone(), v728_x_2.clone(), v728_x_1.clone());
        let v767_x_3 = boxed(2);
        let v768_x_1 = ctor(1, [v767_x_3.clone(), v767_x_2.clone(), v767_x_1.clone()], 0).finish();
        let v768_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v769_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v768_x_2.clone()).push(v768_x_1.clone()));
        let v769_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v769_x_3 = boxed(2);
        let v770_x_1 = ctor(1, [v769_x_3.clone(), v769_x_2.clone(), v769_x_1.clone()], 0).finish();
        let v770_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v771_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v770_x_2.clone()).push(v770_x_1.clone()));
        let v771_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_32();
        let v771_x_3 = boxed(2);
        let v772_x_1 = ctor(1, [v771_x_3.clone(), v771_x_2.clone(), v771_x_1.clone()], 0).finish();
        let v772_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v773_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v772_x_2.clone()).push(v772_x_1.clone()));
        let v773_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_30();
        let v773_x_3 = boxed(2);
        let v774_x_1 = ctor(1, [v773_x_3.clone(), v773_x_2.clone(), v773_x_1.clone()], 0).finish();
        let v725_x_1 = s("try");
        let v726_x_1 = f_l_lean_mkatom(v725_x_1.clone());
        let v726_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v774_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v726_x_2.clone()).push(v726_x_1.clone()));
        let v775_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v774_x_2.clone()).push(v774_x_1.clone()));
        let v723_x_1 = s("tacticTry_");
        let v723_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let v723_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let v723_x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        let v775_x_2 = f_l_lean_name_mkstr4(v723_x_4.clone(), v723_x_3.clone(), v723_x_2.clone(), v723_x_1.clone());
        let v775_x_3 = boxed(2);
        let v777_x_1 = ctor(1, [v775_x_3.clone(), v775_x_2.clone(), v775_x_1.clone()], 0).finish();
        let v777_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_9();
        let v778_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v777_x_2.clone()).push(v777_x_1.clone()));
        let v778_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v778_x_3 = boxed(2);
        let v779_x_1 = ctor(1, [v778_x_3.clone(), v778_x_2.clone(), v778_x_1.clone()], 0).finish();
        let v779_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v780_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v779_x_2.clone()).push(v779_x_1.clone()));
        let v780_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_32();
        let v780_x_3 = boxed(2);
        let v781_x_1 = ctor(1, [v780_x_3.clone(), v780_x_2.clone(), v780_x_1.clone()], 0).finish();
        let v781_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v782_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v781_x_2.clone()).push(v781_x_1.clone()));
        let v782_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_30();
        let v782_x_3 = boxed(2);
        ctor(1, [v782_x_3.clone(), v782_x_2.clone(), v782_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0 "LawfulGetElem.getElem?_def._autoParam._closed_0" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_1 "LawfulGetElem.getElem?_def._autoParam._closed_1" = { s("intros") } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_17 "LawfulGetElem.getElem?_def._autoParam._closed_17" = { s("simp") } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_18 "LawfulGetElem.getElem?_def._autoParam._closed_18" = {
        let x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_17();
        let x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_23 "LawfulGetElem.getElem?_def._autoParam._closed_23" = {
        let x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_31 "LawfulGetElem.getElem?_def._autoParam._closed_31" = {
        let v738_x_1 = s("only");
        let v739_x_1 = f_l_lean_mkatom(v738_x_1.clone());
        let v739_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v741_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v739_x_2.clone()).push(v739_x_1.clone()));
        let v741_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let v741_x_3 = boxed(2);
        let x_1 = ctor(1, [v741_x_3.clone(), v741_x_2.clone(), v741_x_1.clone()], 0).finish();
        let v736_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v734_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_23();
        let v733_x_1 = s("optConfig");
        let v733_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let v733_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let v733_x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        let v734_x_2 = f_l_lean_name_mkstr4(v733_x_4.clone(), v733_x_3.clone(), v733_x_2.clone(), v733_x_1.clone());
        let v734_x_3 = boxed(2);
        let v735_x_1 = ctor(1, [v734_x_3.clone(), v734_x_2.clone(), v734_x_1.clone()], 0).finish();
        let v729_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_17();
        let v731_x_1 = f_l_lean_mkatom(v729_x_1.clone());
        let v731_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v735_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v731_x_2.clone()).push(v731_x_1.clone()));
        let v736_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v735_x_2.clone()).push(v735_x_1.clone()));
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v736_x_2.clone()).push(v736_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_33 "LawfulGetElem.getElem?_def._autoParam._closed_33" = {
        let v742_x_1 = s("[");
        let x_1 = f_l_lean_mkatom(v742_x_1.clone());
        let x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_35 "LawfulGetElem.getElem?_def._autoParam._closed_35" = {
        let x_1 = s("simpLemma");
        let x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_36 "LawfulGetElem.getElem?_def._autoParam._closed_36" = {
        let x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_23();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_40 "LawfulGetElem.getElem?_def._autoParam._closed_40" = {
        let v745_x_1 = boxed(0);
        let v89_x_1 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_x3f_1_closed_0();
        let v745_x_2 = f_l_lean_name_mkstr1(v89_x_1.clone());
        let v744_x_1 = nat(8);
        let v744_x_2 = nat(0);
        let v744_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_x3f_1_closed_0();
        let v745_x_3 = ctor(0, [v744_x_3.clone(), v744_x_2.clone(), v744_x_1.clone()], 0).finish();
        let v745_x_4 = boxed(2);
        let v746_x_1 = ctor(3, [v745_x_4.clone(), v745_x_3.clone(), v745_x_2.clone(), v745_x_1.clone()], 0).finish();
        let v746_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_36();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v746_x_2.clone()).push(v746_x_1.clone()));
        let x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_35();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_44 "LawfulGetElem.getElem?_def._autoParam._closed_44" = { let x_1 = s("]"); f_l_lean_mkatom(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5 "LawfulGetElem.getElem?_def._autoParam._closed_5" = {
        let x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_13();
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_54 "LawfulGetElem.getElem?_def._autoParam._closed_54" = { s("congr") } }
    lean_obj::lean_const! { pub(crate) c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_9 "LawfulGetElem.getElem?_def._autoParam._closed_9" = {
        let x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v765_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_5();
        let v740_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_1();
        let v747_x_1 = f_l_lean_mkatom(v740_x_1.clone());
        let v747_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let v765_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v747_x_2.clone()).push(v747_x_1.clone()));
        let v776_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v765_x_2.clone()).push(v765_x_1.clone()));
        let v730_x_1 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_1();
        let v730_x_2 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_28();
        let v730_x_3 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_1();
        let v730_x_4 = c_l_aux_init_getelem_macrorules_term_x5b_x5d_1_closed_0();
        let v776_x_2 = f_l_lean_name_mkstr4(v730_x_4.clone(), v730_x_3.clone(), v730_x_2.clone(), v730_x_1.clone());
        let v776_x_3 = boxed(2);
        let v783_x_1 = ctor(1, [v776_x_3.clone(), v776_x_2.clone(), v776_x_1.clone()], 0).finish();
        let v783_x_2 = c_l_lawfulgetelem_getelem_x3f_def_autoparam_closed_0();
        let x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v783_x_2.clone()).push(v783_x_1.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(x_2.clone()).push(x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Syntax.instGetElemNatTrue", module = "Init.GetElem")] pub c_l_lean_syntax_instgetelemnattrue "Lean.Syntax.instGetElemNatTrue" = { obj(p_l_lean_syntax_instgetelemnattrue_lam_0_boxed_0()) } }
}
