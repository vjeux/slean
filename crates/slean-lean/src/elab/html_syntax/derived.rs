//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Html.Syntax.instInhabitedInterpView`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instInhabitedInterpView",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "bool")
)]
pub fn lean_html_syntax_inst_inhabited_interp_view<A1>(_x_1: A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTINHABITEDINTERPVIEW_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Html.Syntax.instBEqAttrValView`, from its IR.
#[lean_obj::lean_export("Lean.Html.Syntax.instBEqAttrValView", module = "Lean.Data.Html.Syntax")]
pub fn lean_html_syntax_inst_beq_attr_val_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVALVIEW.get().clone()
}
/// `Lean.Html.Syntax.instBEqAttrValView.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instBEqAttrValView.beq",
    boxed,
    types(x0 = "&lean_types::lean::data::html::syntax::AttrValView", x1 = "&lean_types::lean::data::html::syntax::AttrValView")
)]
pub fn lean_html_syntax_inst_beq_attr_val_view_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    (match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_5: u8 = call_l_lean_syntax_structeq(&x_3, &x_4); x_5 } _ => { let x_6: u8 = 0u8;
        x_6 } } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 1 => { let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_9: u8 = call_l_lean_syntax_structeq(&x_7, &x_8); x_9 } _ => { let x_10: u8 = 0u8;
        x_10 } } } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Lean.Html.Syntax.instBEqAttrView`, from its IR.
#[lean_obj::lean_export("Lean.Html.Syntax.instBEqAttrView", module = "Lean.Data.Html.Syntax")]
pub fn lean_html_syntax_inst_beq_attr_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVIEW.get().clone()
}
/// `Lean.Html.Syntax.instBEqAttrView.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instBEqAttrView.beq",
    boxed,
    types(x0 = "&lean_types::lean::data::html::syntax::AttrView", x1 = "&lean_types::lean::data::html::syntax::AttrView")
)]
pub fn lean_html_syntax_inst_beq_attr_view_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    (match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_5: u8 = call_l_lean_html_syntax_instbeqvalattrview_beq(&x_3, &x_4); x_5 } _ => { let x_6: u8 = 0u8;
        x_6 } } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 1 => { let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_9: u8 = call_l_lean_syntax_structeq(&x_7, &x_8); x_9 } _ => { let x_10: u8 = 0u8;
        x_10 } } } 2 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 2 => { let x_11: u8 = x_2.ctor().expect("a constructor").u8(0);
        match x_11 as usize { 0 => { let x_12: u8 = x_1.ctor().expect("a constructor").u8(0);
        match x_12 as usize { 0 => { let x_13: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_15: u8 = call_l_lean_syntax_structeq(&x_13, &x_14); x_15 } 1 => {  x_11 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_16: u8 = x_1.ctor().expect("a constructor").u8(0);
        match x_16 as usize { 0 => {  x_16 } 1 => { let x_17: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        0).clone(); let x_18: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_19: u8 = call_l_lean_syntax_structeq(&x_17, &x_18); x_19 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_20: u8 = 0u8; x_20 } } } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Html.Syntax.instBEqContentItemView`, from its IR.
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instBEqContentItemView",
    module = "Lean.Data.Html.Syntax"
)]
pub fn lean_html_syntax_inst_beq_content_item_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTBEQCONTENTITEMVIEW.get().clone()
}
/// `Lean.Html.Syntax.instBEqContentItemView.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instBEqContentItemView.beq",
    boxed,
    types(x0 = "&lean_types::lean::data::html::syntax::ContentItemView", x1 = "&lean_types::lean::data::html::syntax::ContentItemView")
)]
pub fn lean_html_syntax_inst_beq_content_item_view_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    (match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_5: u8 = call_l_lean_syntax_structeq(&x_3, &x_4); x_5 } _ => { let x_6: u8 = 0u8;
        x_6 } } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 1 => { let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_8: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_9: u8 = call_l_lean_html_syntax_instbeqtextcommentsview_beq(&x_7, &x_8); x_9 } _ => { let x_10: u8 = 0u8;
        x_10 } } } 2 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 2 => { let x_11: u8 = x_2.ctor().expect("a constructor").u8(0);
        match x_11 as usize { 0 => { let x_12: u8 = x_1.ctor().expect("a constructor").u8(0);
        match x_12 as usize { 0 => { let x_13: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_15: u8 = call_l_lean_syntax_structeq(&x_13, &x_14); x_15 } 1 => {  x_11 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_16: u8 = x_1.ctor().expect("a constructor").u8(0);
        match x_16 as usize { 0 => {  x_16 } 1 => { let x_17: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        0).clone(); let x_18: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_19: u8 = call_l_lean_syntax_structeq(&x_17, &x_18); x_19 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_20: u8 = 0u8; x_20 } } } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Html.Syntax.instBEqInterpView`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Html.Syntax.instBEqInterpView", boxed, types(x0 = "bool"))]
pub fn lean_html_syntax_inst_beq_interp_view<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instbeqinterpview_beq_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Html.Syntax.instReprAttrValView`, from its IR.
#[lean_obj::lean_export("Lean.Html.Syntax.instReprAttrValView", module = "Lean.Data.Html.Syntax")]
pub fn lean_html_syntax_inst_repr_attr_val_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW.get().clone()
}
/// `Lean.Html.Syntax.instReprAttrValView.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instReprAttrValView.repr",
    boxed,
    types(x0 = "lean_types::lean::data::html::syntax::AttrValView", x1 = "&lean_obj::Nat")
)]
pub fn lean_html_syntax_inst_repr_attr_val_view_repr<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |x_4: lean_obj::Obj| { let x_5: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__2.get().clone();
        let x_6: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_3.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_5.clone(),
        x_6.clone()], 0).finish(); let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_4.clone(), x_7.clone()],
        0).finish(); let x_9: u8 = 0u8; let mut x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_8.clone()],
        1).finish(); x_10.make_mut().expect("a new constructor").set_u8(0, x_9);
        let x_11: lean_obj::Obj = call_l_repr_addappparen(x_10.clone(), x_2); x_11 };
        let x_12: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_13: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_12)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_13 as usize { 0 => { let x_14: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_1(
        x_14.clone()) } 1 => { let x_15: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_1(x_15.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_16: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        0).clone();
        let jp_2 = |x_17: lean_obj::Obj| { let x_18: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__7.get().clone();
        let x_19: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_16.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_18.clone(),
        x_19.clone()], 0).finish(); let x_21: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_17.clone(), x_20.clone()],
        0).finish(); let x_22: u8 = 0u8; let mut x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_21.clone()],
        1).finish(); x_23.make_mut().expect("a new constructor").set_u8(0, x_22);
        let x_24: lean_obj::Obj = call_l_repr_addappparen(x_23.clone(), x_2); x_24 };
        let x_25: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_26: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_25)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_26 as usize { 0 => { let x_27: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_2(
        x_27.clone()) } 1 => { let x_28: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_2(x_28.clone()) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Html.Syntax.instReprAttrView`, from its IR.
#[lean_obj::lean_export("Lean.Html.Syntax.instReprAttrView", module = "Lean.Data.Html.Syntax")]
pub fn lean_html_syntax_inst_repr_attr_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW.get().clone()
}
/// `Lean.Html.Syntax.instReprAttrView.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instReprAttrView.repr",
    boxed,
    types(x0 = "lean_types::lean::data::html::syntax::AttrView", x1 = "&lean_obj::Nat")
)]
pub fn lean_html_syntax_inst_repr_attr_view_repr<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |x_4: lean_obj::Obj| { let x_5: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__2.get().clone();
        let x_6: lean_obj::Obj = call_l_lean_html_syntax_instreprvalattrview_repr_redarg(x_3.clone());
        let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_5.clone(), x_6.clone()], 0).finish();
        let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_4.clone(), x_7.clone()], 0).finish(); let x_9: u8 = 0u8;
        let mut x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_8.clone()], 1).finish(); x_10.make_mut().expect(
        "a new constructor").set_u8(0, x_9); let x_11: lean_obj::Obj = call_l_repr_addappparen(x_10.clone(), x_2); x_11 };
        let x_12: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_13: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_12)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_13 as usize { 0 => { let x_14: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_1(
        x_14.clone()) } 1 => { let x_15: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_1(x_15.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_16: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        0).clone();
        let jp_2 = |x_17: lean_obj::Obj| { let x_18: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__5.get().clone();
        let x_19: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_16.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_18.clone(),
        x_19.clone()], 0).finish(); let x_21: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_17.clone(), x_20.clone()],
        0).finish(); let x_22: u8 = 0u8; let mut x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_21.clone()],
        1).finish(); x_23.make_mut().expect("a new constructor").set_u8(0, x_22);
        let x_24: lean_obj::Obj = call_l_repr_addappparen(x_23.clone(), x_2); x_24 };
        let x_25: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_26: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_25)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_26 as usize { 0 => { let x_27: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_2(
        x_27.clone()) } 1 => { let x_28: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_2(x_28.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 2 => { let x_29: u8 = x_1.ctor().expect("a constructor").u8(0);
        let x_30: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone(); let jp_3 = |x_31: lean_obj::Obj,
        x_32: u8| { let jp_4 = |x_33: lean_obj::Obj| { let x_34: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_35: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__8.get().clone();
        let x_36: lean_obj::Obj = { let (i1_1,): (u8,) = (x_29,);
         match i1_1 as usize { 0 => { let i1_2: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__1.get().clone();
        i1_2 } 1 => { let i1_3: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__3.get().clone();
        i1_3 } _ => unreachable!("a constructor the case lists") } }; let x_37: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [x_35.clone(), x_36.clone()], 0).finish(); let x_38: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_37.clone(),
        x_34.clone()], 0).finish(); let x_39: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_30.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_38.clone(),
        x_39.clone()], 0).finish(); let x_41: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_33.clone(), x_40.clone()],
        0).finish(); let x_42: u8 = 0u8; let jp_5 = |mut x_43: lean_obj::Obj| { { let objs = x_43.ctor().expect(
        "a constructor").num_objs(); x_43.make_mut().expect("a constructor").set_u8(8 * (1 - objs) + 0, x_42);
        } let x_44: lean_obj::Obj = call_l_repr_addappparen(x_43.clone(), x_2); x_44 };
        match x_32 as usize { 0 => { let mut x_31 = x_31.clone(); x_31.make_mut().expect("a constructor").set_tag(6, 1,
        1); x_31.make_mut().expect("a constructor").set(0, x_41.clone()); jp_5(
        x_31.clone()) } 1 => { let x_45: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_41.clone()], 1).finish(); jp_5(
        x_45.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_46: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_47: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_46)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_47 as usize { 0 => { let x_48: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_4(
        x_48.clone()) } 1 => { let x_49: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_4(x_49.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_50: u8 = u8::from(
        !x_1.is_exclusive()); match x_50 as usize { 0 => {  jp_3(x_1.clone(), x_50) } 1 => {  jp_3(lean_obj::Obj::boxed(
        0), x_50) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Html.Syntax.instReprContentItemView`, from its IR.
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instReprContentItemView",
    module = "Lean.Data.Html.Syntax"
)]
pub fn lean_html_syntax_inst_repr_content_item_view() -> lean_obj::Obj {
    K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW.get().clone()
}
/// `Lean.Html.Syntax.instReprContentItemView.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instReprContentItemView.repr",
    boxed,
    types(x0 = "lean_types::lean::data::html::syntax::ContentItemView", x1 = "&lean_obj::Nat")
)]
pub fn lean_html_syntax_inst_repr_content_item_view_repr<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1,
        x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |x_4: lean_obj::Obj| { let x_5: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__2.get().clone();
        let x_6: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_3.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_7: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_5.clone(),
        x_6.clone()], 0).finish(); let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_4.clone(), x_7.clone()],
        0).finish(); let x_9: u8 = 0u8; let mut x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_8.clone()],
        1).finish(); x_10.make_mut().expect("a new constructor").set_u8(0, x_9);
        let x_11: lean_obj::Obj = call_l_repr_addappparen(x_10.clone(), x_2); x_11 };
        let x_12: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_13: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_12)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_13 as usize { 0 => { let x_14: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_1(
        x_14.clone()) } 1 => { let x_15: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_1(x_15.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_16: lean_obj::Obj = x_1.ctor().expect("a constructor").field(
        0).clone();
        let jp_2 = |x_17: lean_obj::Obj| { let x_18: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__5.get().clone();
        let x_19: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_16.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__3.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__12.get().clone();
        let i1_4: lean_obj::Obj = call_l_array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0(
        i1_1.clone()); let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_4.clone()], 0).finish();
        let i1_6: u8 = 0u8; let mut i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_5.clone()], 1).finish();
        i1_7.make_mut().expect("a new constructor").set_u8(0, i1_6); let i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_2.clone(), i1_7.clone()], 0).finish();
        let i1_9: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__18.get().clone();
        let i1_10: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__19.get().clone();
        let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_10.clone(), i1_8.clone()], 0).finish();
        let i1_12: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__20.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_12.clone()], 0).finish();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_9.clone(), i1_13.clone()], 0).finish();
        let mut i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_14.clone()], 1).finish(); i1_15.make_mut().expect(
        "a new constructor").set_u8(0, i1_6); i1_15 }; let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_18.clone(),
        x_19.clone()], 0).finish(); let x_21: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_17.clone(), x_20.clone()],
        0).finish(); let x_22: u8 = 0u8; let mut x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_21.clone()],
        1).finish(); x_23.make_mut().expect("a new constructor").set_u8(0, x_22);
        let x_24: lean_obj::Obj = call_l_repr_addappparen(x_23.clone(), x_2); x_24 };
        let x_25: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_26: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_25)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_26 as usize { 0 => { let x_27: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_2(
        x_27.clone()) } 1 => { let x_28: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_2(x_28.clone()) } _ => unreachable!(
        "a constructor the case lists") } } 2 => { let x_29: u8 = x_1.ctor().expect("a constructor").u8(0);
        let x_30: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone(); let jp_3 = |x_31: lean_obj::Obj,
        x_32: u8| { let jp_4 = |x_33: lean_obj::Obj| { let x_34: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_35: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__8.get().clone();
        let x_36: lean_obj::Obj = { let (i1_1,): (u8,) = (x_29,);
         match i1_1 as usize { 0 => { let i1_2: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__1.get().clone();
        i1_2 } 1 => { let i1_3: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__3.get().clone();
        i1_3 } _ => unreachable!("a constructor the case lists") } }; let x_37: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [x_35.clone(), x_36.clone()], 0).finish(); let x_38: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_37.clone(),
        x_34.clone()], 0).finish(); let x_39: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_30.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_38.clone(),
        x_39.clone()], 0).finish(); let x_41: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_33.clone(), x_40.clone()],
        0).finish(); let x_42: u8 = 0u8; let jp_5 = |mut x_43: lean_obj::Obj| { { let objs = x_43.ctor().expect(
        "a constructor").num_objs(); x_43.make_mut().expect("a constructor").set_u8(8 * (1 - objs) + 0, x_42);
        } let x_44: lean_obj::Obj = call_l_repr_addappparen(x_43.clone(), x_2); x_44 };
        match x_32 as usize { 0 => { let mut x_31 = x_31.clone(); x_31.make_mut().expect("a constructor").set_tag(6, 1,
        1); x_31.make_mut().expect("a constructor").set(0, x_41.clone()); jp_5(
        x_31.clone()) } 1 => { let x_45: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_41.clone()], 1).finish(); jp_5(
        x_45.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_46: lean_obj::Obj = lean_obj::Obj::boxed(1024); let x_47: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_46)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
        match x_47 as usize { 0 => { let x_48: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3.get().clone();
        jp_4(
        x_48.clone()) } 1 => { let x_49: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4.get().clone();
        jp_4(x_49.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_50: u8 = u8::from(
        !x_1.is_exclusive()); match x_50 as usize { 0 => {  jp_3(x_1.clone(), x_50) } 1 => {  jp_3(lean_obj::Obj::boxed(
        0), x_50) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Html.Syntax.instReprInterpView`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Html.Syntax.instReprInterpView", boxed, types(x0 = "bool"))]
pub fn lean_html_syntax_inst_repr_interp_view<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instreprinterpview_repr_boxed_1(
        x_2.clone()));
    x_3
}
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Html.Syntax.instReprValAttrView.repr._redArg",
    types(x0 = "lean_obj::Obj")
)]
pub fn lean_html_syntax_inst_repr_val_attr_view_repr_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_5: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__5.get().clone();
    let x_6: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__3.get().clone();
    let x_7: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__12.get().clone();
    let x_8: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_9: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 };
    let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_7.clone(), x_9.clone()], 0).finish();
    let x_11: u8 = 0u8;
    let mut x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_10.clone()], 1).finish();
    x_12.make_mut().expect("a new constructor").set_u8(0, x_11);
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_6.clone(), x_12.clone()], 0).finish();
    let x_14: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__9.get().clone();
    let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_13.clone(), x_14.clone()], 0).finish();
    let x_16: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_15.clone(), x_16.clone()], 0).finish();
    let x_18: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__5.get().clone();
    let x_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_17.clone(), x_18.clone()], 0).finish();
    let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_19.clone(), x_5.clone()], 0).finish();
    let x_21: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__6.get().clone();
    let x_22: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(x_3.clone(), &x_8);
    let x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_21.clone(), x_22.clone()], 0).finish();
    let mut x_24: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_23.clone()], 1).finish();
    x_24.make_mut().expect("a new constructor").set_u8(0, x_11);
    let x_25: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_20.clone(), x_24.clone()], 0).finish();
    let x_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_25.clone(), x_14.clone()], 0).finish();
    let x_27: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_26.clone(), x_16.clone()], 0).finish();
    let x_28: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__8.get().clone();
    let x_29: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_27.clone(), x_28.clone()], 0).finish();
    let x_30: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_29.clone(), x_5.clone()], 0).finish();
    let x_31: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__9.get().clone();
    let x_32: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_4.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 };
    let x_33: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_31.clone(), x_32.clone()], 0).finish();
    let mut x_34: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_33.clone()], 1).finish();
    x_34.make_mut().expect("a new constructor").set_u8(0, x_11);
    let x_35: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_30.clone(), x_34.clone()], 0).finish();
    let x_36: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__18.get().clone();
    let x_37: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__19.get().clone();
    let x_38: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_37.clone(), x_35.clone()], 0).finish();
    let x_39: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__20.get().clone();
    let x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_38.clone(), x_39.clone()], 0).finish();
    let x_41: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_36.clone(), x_40.clone()], 0).finish();
    let mut x_42: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_41.clone()], 1).finish();
    x_42.make_mut().expect("a new constructor").set_u8(0, x_11);
    x_42
}
/// `Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0",
    types(x0 = "lean_obj::Obj")
)]
pub fn array_repr_at_lean_html_syntax_inst_repr_text_comments_view_repr_spec_0<A1: lean_obj::Value>(
        x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).len() as u64));
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)));
    match x_4 as usize { 0 => { let x_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).iter().cloned().collect()));
        let x_6: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__1.get().clone();
        let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        match i1_4.unbox().unwrap_or_else(|| usize::from(i1_4.tag().expect(
        "an object"))) { 0 => { let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_6: lean_obj::Obj = { let (i2_1,): (lean_obj::Obj,) = (i1_5.clone(),);
        let i2_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i2_3: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        i2_1.clone(), &i2_2); i2_3 }; i1_6 } _ => { let i1_7: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(
        0).clone(); let i1_8: lean_obj::Obj = { let (i2_1,): (lean_obj::Obj,) = (i1_7.clone(),);
        let i2_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i2_3: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        i2_1.clone(), &i2_2); i2_3 };
        let i1_9: lean_obj::Obj = call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_1_spec_2(
        i1_2.clone(), i1_8.clone(), i1_4.clone()); i1_9 } } } _ => unreachable!("a constructor the case lists") } };
        let x_8: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__4.get().clone();
        let x_9: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__5.get().clone();
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_9.clone(), x_7.clone()], 0).finish();
        let x_11: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__6.get().clone();
        let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_12.clone()], 0).finish();
        let x_14: lean_obj::Obj = call_l_std_format_fill(x_13.clone());
        x_14 } 1 => { let x_15: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__8.get().clone();
        x_15 } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0.spec_0.spec_1.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0.spec_0.spec_1.spec_2",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lean_html_syntax_inst_repr_tag_view_repr_spec_0_spec_0_spec_1_spec_2<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj, x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = { let (
        i1_1,): (lean_obj::Obj,) = (x_4.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(),
        x_9.clone()], 0).finish(); let x_11: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj,
        lean_obj::Obj,) = (x_1.clone(), x_10.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(
        i1_3.tag().expect("an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = { let (i2_1,): (lean_obj::Obj,) = (
        i1_4.clone(),); let i2_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i2_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i2_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i2_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i2_1.clone(), &i2_4); let i2_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i2_3.clone(), i2_5.clone()],
        0).finish(); let i2_7: u8 = 0u8; let mut i2_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i2_6.clone()],
        1).finish(); i2_8.make_mut().expect("a new constructor").set_u8(0, i2_7);
        let i2_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_2.clone(), i2_8.clone()], 0).finish();
        let i2_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i2_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i2_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_11.clone(), i2_9.clone()], 0).finish();
        let i2_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i2_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_12.clone(), i2_13.clone()], 0).finish();
        let i2_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i2_10.clone(), i2_14.clone()], 0).finish();
        let mut i2_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i2_15.clone()], 1).finish(); i2_16.make_mut().expect(
        "a new constructor").set_u8(0, i2_7); i2_16 }; let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5,
        [i1_8.clone(), i1_9.clone()], 0).finish();
        let i1_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtagview_repr_spec_0_spec_0_spec_1_spec_2(
        i1_1.clone(), i1_10.clone(), i1_5.clone()); i1_11 }; match i1_7 as usize { 0 => { i1_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect("a constructor").set(1, i1_1.clone());
        i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_13: u8 = u8::from(!i1_3.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_11 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_13: u8 = u8::from(
        !x_3.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_3.clone(), x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_1.spec_2.spec_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_1.spec_2.spec_3",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lean_html_syntax_inst_repr_text_comments_view_repr_spec_0_spec_1_spec_2_spec_3<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_10: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        x_4.clone(), &x_9); let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_10.clone()], 0).finish();
        let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        x_1.clone(), x_11.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(
        0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_10: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        i1_4.clone(), &i1_9); let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_8.clone(), i1_10.clone()],
        0).finish();
        let i1_12: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_1_spec_2_spec_3(
        i1_1.clone(), i1_11.clone(), i1_5.clone()); i1_12 }; match i1_7 as usize { 0 => { i1_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect("a constructor").set(1, i1_1.clone());
        i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_13.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_14: u8 = u8::from(!i1_3.is_exclusive()); match i1_14 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_14) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_14) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_12 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_13.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_14: u8 = u8::from(
        !x_3.is_exclusive()); match x_14 as usize { 0 => {  jp_1(x_3.clone(), x_14) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_14) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_1.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_1.spec_2",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_std_format_join_sep_at_array_repr_at_lean_html_syntax_inst_repr_text_comments_view_repr_spec_0_spec_1_spec_2<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_10: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        x_4.clone(), &x_9); let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_10.clone()], 0).finish();
        let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        x_1.clone(), x_11.clone(), x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => {  i1_2 } 1 => { let i1_4: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(
        0).clone(); let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i1_6: lean_obj::Obj,
        i1_7: u8| { let jp_2 = |i1_8: lean_obj::Obj| { let i1_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_10: lean_obj::Obj = call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        i1_4.clone(), &i1_9); let i1_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_8.clone(), i1_10.clone()],
        0).finish();
        let i1_12: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_1_spec_2_spec_3(
        i1_1.clone(), i1_11.clone(), i1_5.clone()); i1_12 }; match i1_7 as usize { 0 => { i1_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i1_6.make_mut().expect("a constructor").set(1, i1_1.clone());
        i1_6.make_mut().expect("a constructor").set(0, i1_2.clone()); jp_2(
        i1_6.clone()) } 1 => { let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_1.clone()],
        0).finish(); jp_2(i1_13.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_14: u8 = u8::from(!i1_3.is_exclusive()); match i1_14 as usize { 0 => {  jp_1(i1_3.clone(),
        i1_14) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_14) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; x_12 };
        match x_7 as usize { 0 => { x_6.make_mut().expect("a constructor").set_tag(5, 2, 0); x_6.make_mut().expect(
        "a constructor").set(1, x_1.clone()); x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_13.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_14: u8 = u8::from(
        !x_3.is_exclusive()); match x_14 as usize { 0 => {  jp_1(x_3.clone(), x_14) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_14) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0",
    boxed,
    types(x0 = "lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn sum_repr_at_array_repr_at_lean_html_syntax_inst_repr_text_comments_view_repr_spec_0_spec_0<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: &A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__1.get().clone();
        let x_5: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_3.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_4.clone(),
        x_5.clone()], 0).finish(); let x_7: lean_obj::Obj = call_l_repr_addappparen(x_6.clone(), x_2);
        x_7 } 1 => { let x_8: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_9: lean_obj::Obj = K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__3.get().clone();
        let x_10: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_8.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = call_l_lean_syntax_instrepr_repr(
        i1_1.clone(), &i1_4); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: u8 = 0u8; let mut i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_6.clone()],
        1).finish(); i1_8.make_mut().expect("a new constructor").set_u8(0, i1_7);
        let i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_8.clone()], 0).finish();
        let i1_10: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10.get().clone();
        let i1_11: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11.get().clone();
        let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_11.clone(), i1_9.clone()], 0).finish();
        let i1_13: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12.get().clone();
        let i1_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_13.clone()], 0).finish();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_10.clone(), i1_14.clone()], 0).finish();
        let mut i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_15.clone()], 1).finish(); i1_16.make_mut().expect(
        "a new constructor").set_u8(0, i1_7); i1_16 }; let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_9.clone(),
        x_10.clone()], 0).finish(); let x_12: lean_obj::Obj = call_l_repr_addappparen(x_11.clone(), x_2);
        x_12 } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0";
    fn call_l_lean_html_syntax_instbeqtextcommentsview_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Html_Syntax_instBEqTextCommentsView_beq";
    fn call_l_lean_html_syntax_instbeqvalattrview_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Html_Syntax_instBEqValAttrView_beq";
    fn call_l_lean_html_syntax_instreprvalattrview_repr_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Html_Syntax_instReprValAttrView_repr___redArg";
    fn call_l_lean_syntax_instrepr_repr(a0: lean_obj::Obj,
        a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Syntax_instRepr_repr";
    fn call_l_lean_syntax_structeq(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> u8 = "l_Lean_Syntax_structEq";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtagview_repr_spec_0_spec_0_spec_1_spec_2(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTagView_repr_spec__0_spec__0_spec__1_spec__2";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_1_spec_2_spec_3(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2_spec__3";
    fn call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_1_spec_2(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__1_spec__2";
    fn call_l_repr_addappparen(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Repr_addAppParen";
    fn call_l_std_format_fill(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Format_fill";
    fn call_l_sum_repr_at_00array_repr_at_00lean_html_syntax_instreprtextcommentsview_repr_spec_0_spec_0(
        a0: lean_obj::Obj,
        a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Sum_repr___at___00Array_repr___at___00Lean_Html_Syntax_instReprTextCommentsView_repr_spec__0_spec__0";
    pap fn pap_l_lean_html_syntax_instbeqattrvalview_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instBEqAttrValView_beq___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instbeqattrview_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instBEqAttrView_beq___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instbeqcontentitemview_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instBEqContentItemView_beq___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instbeqinterpview_beq_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instBEqInterpView_beq___boxed" / 3;
    pap fn pap_l_lean_html_syntax_instreprattrvalview_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instReprAttrValView_repr___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instreprattrview_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instReprAttrView_repr___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instreprcontentitemview_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instReprContentItemView_repr___boxed" / 2;
    pap fn pap_l_lean_html_syntax_instreprinterpview_repr_boxed_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Html_Syntax_instReprInterpView_repr___boxed" / 3;
}
lean_types::lean_items! {
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#["));
    x_1
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__9.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("]"));
    x_1
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_4`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_5`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_6`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_7`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#[]"));
    x_1
});
/// `Array.repr._at_.Lean.Html.Syntax.instReprTagView.repr.spec_0._closed_8`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTAGVIEW_REPR_SPEC__0___CLOSED__7.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Bool.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("false"));
    x_1
});
/// `Bool.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Bool.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("true"));
    x_1
});
/// `Bool.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instBEqAttrValView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVALVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVALVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instBEqAttrValView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVALVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instbeqattrvalview_beq_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instBEqAttrView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instBEqAttrView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQATTRVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instbeqattrview_beq_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instBEqContentItemView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQCONTENTITEMVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTBEQCONTENTITEMVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instBEqContentItemView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTBEQCONTENTITEMVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instbeqcontentitemview_beq_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instInhabitedInterpView.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTINHABITEDINTERPVIEW_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTINHABITEDINTERPVIEW_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Html.Syntax.instInhabitedInterpView.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTINHABITEDINTERPVIEW_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrValView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean.Html.Syntax.AttrValView.str"));
    x_1
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(2);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean.Html.Syntax.AttrValView.interp"));
    x_1
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrValView.repr._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW_REPR___CLOSED__6.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprAttrValView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVALVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instreprattrvalview_repr_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instReprAttrView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean.Html.Syntax.AttrView.val"));
    x_1
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean.Html.Syntax.AttrView.bool"));
    x_1
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean.Html.Syntax.AttrView.interp"));
    x_1
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__6.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprAttrView.repr._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW_REPR___CLOSED__7.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprAttrView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRATTRVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instreprattrview_repr_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instReprContentItemView`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        "Lean.Html.Syntax.ContentItemView.element"));
    x_1
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        "Lean.Html.Syntax.ContentItemView.textComments"));
    x_1
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        "Lean.Html.Syntax.ContentItemView.interp"));
    x_1
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__6.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprContentItemView.repr._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW_REPR___CLOSED__7.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprContentItemView._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRCONTENTITEMVIEW___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_html_syntax_instreprcontentitemview_repr_boxed_0());
    x_1
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(8);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_18`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__18: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__17.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_19`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__19: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_20`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__20: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__16.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Lean.Html.Syntax.instReprInterpView.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprTextCommentsView.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("stxs"));
    x_1
});
/// `Lean.Html.Syntax.instReprTextCommentsView.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprTextCommentsView.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprTextCommentsView.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("name"));
    x_1
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRINTERPVIEW_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("eq"));
    x_1
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(6);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("val"));
    x_1
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__7.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Html.Syntax.instReprValAttrView.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_HTML_SYNTAX_INSTREPRVALATTRVIEW_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(7);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("raw"));
    x_1
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(7);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lean.Syntax.instReprTSyntax.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SYNTAX_INSTREPRTSYNTAX_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Sum.inl "));
    x_1
});
/// `Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Sum.inr "));
    x_1
});
/// `Sum.repr._at_.Array.repr._at_.Lean.Html.Syntax.instReprTextCommentsView.repr.spec_0.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_SUM_REPR___AT___00ARRAY_REPR___AT___00LEAN_HTML_SYNTAX_INSTREPRTEXTCOMMENTSVIEW_REPR_SPEC__0_SPEC__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}
