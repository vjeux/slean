//! Port of Lean v4.37.0's `src/Lean/Data/Json/Elab.lean` (Copyright E.W.Ayers, Apache 2.0): the
//! `json` syntax category's declaration (`declare_syntax_cat json`). The parsers are closed
//! constants (`cargo xtask abi-gen --constants`, spec 016); the `json%` macro stays on the IR
//! interpreter.

#![forbid(unsafe_code)]

/// `Lean.Parser.Category.json`: `declare_syntax_cat json`'s category, `Category.mk` (a structure
/// without fields: its scalar 0).
#[lean_obj::lean_export("Lean.Parser.Category.json", module = "Lean.Data.Json.Elab")]
pub fn category_json() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json_", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json "Lean.Json.json_" = {
        let v791_x_1 = c_l_lean_json_json_00_closed_4();
        let v791_x_2 = nat(1022);
        let v788_x_1 = s("json_");
        let v788_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v788_x_3 = c_l_lean_json_json_quot_closed_0();
        let v791_x_3 = f_l_lean_name_mkstr3(v788_x_3.clone(), v788_x_2.clone(), v788_x_1.clone());
        ctor(3, [v791_x_3.clone(), v791_x_2.clone(), v791_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_00_closed_4 "Lean.Json.json_._closed_4" = { let v790_x_1 = s("str"); let x_1 = f_l_lean_name_mkstr1(v790_x_1.clone()); ctor(0, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json.quot", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json_quot "Lean.Json.json.quot" = {
        let v796_x_1 = s(")");
        let v797_x_1 = ctor(5, [v796_x_1.clone()], 0).finish();
        let v797_x_2 = c_l_lean_json_json_quot_closed_12();
        let v797_x_3 = c_l_lean_json_json_quot_closed_8();
        let v798_x_1 = ctor(2, [v797_x_3.clone(), v797_x_2.clone(), v797_x_1.clone()], 0).finish();
        let v793_x_1 = s("`(json| ");
        let v798_x_2 = ctor(5, [v793_x_1.clone()], 0).finish();
        let v798_x_3 = c_l_lean_json_json_quot_closed_8();
        let v799_x_1 = ctor(2, [v798_x_3.clone(), v798_x_2.clone(), v798_x_1.clone()], 0).finish();
        let v799_x_2 = nat(1024);
        let v803_x_1 = c_l_lean_json_json_quot_closed_3();
        let v803_x_2 = c_l_lean_json_json_quot_closed_5();
        let v799_x_3 = f_l_lean_name_mkstr2(v803_x_2.clone(), v803_x_1.clone());
        let v800_x_1 = ctor(3, [v799_x_3.clone(), v799_x_2.clone(), v799_x_1.clone()], 0).finish();
        let v800_x_2 = nat(1024);
        let v802_x_1 = c_l_lean_json_json_quot_closed_3();
        let v802_x_2 = s("Term");
        let v802_x_3 = s("Parser");
        let v802_x_4 = c_l_lean_json_json_quot_closed_0();
        let v800_x_3 = f_l_lean_name_mkstr4(v802_x_4.clone(), v802_x_3.clone(), v802_x_2.clone(), v802_x_1.clone());
        ctor(3, [v800_x_3.clone(), v800_x_2.clone(), v800_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_quot_closed_0 "Lean.Json.json.quot._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_quot_closed_12 "Lean.Json.json.quot._closed_12" = {
        let x_1 = nat(0);
        let v794_x_1 = c_l_lean_json_json_quot_closed_5();
        let x_2 = f_l_lean_name_mkstr1(v794_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_quot_closed_3 "Lean.Json.json.quot._closed_3" = { s("quot") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_quot_closed_5 "Lean.Json.json.quot._closed_5" = { s("json") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_quot_closed_8 "Lean.Json.json.quot._closed_8" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json-_", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json_x2d "Lean.Json.«json-_»" = {
        let v816_x_1 = s("num");
        let v817_x_1 = f_l_lean_name_mkstr1(v816_x_1.clone());
        let v808_x_1 = ctor(0, [v817_x_1.clone()], 0).finish();
        let v813_x_1 = s("-");
        let v814_x_1 = ctor(5, [v813_x_1.clone()], 0).finish();
        let v811_x_1 = s("optional");
        let v814_x_2 = f_l_lean_name_mkstr1(v811_x_1.clone());
        let v808_x_2 = ctor(1, [v814_x_2.clone(), v814_x_1.clone()], 0).finish();
        let v808_x_3 = c_l_lean_json_json_quot_closed_8();
        let v809_x_1 = ctor(2, [v808_x_3.clone(), v808_x_2.clone(), v808_x_1.clone()], 0).finish();
        let v809_x_2 = nat(1022);
        let v807_x_1 = s("json-_");
        let v807_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v807_x_3 = c_l_lean_json_json_quot_closed_0();
        let v809_x_3 = f_l_lean_name_mkstr3(v807_x_3.clone(), v807_x_2.clone(), v807_x_1.clone());
        ctor(3, [v809_x_3.clone(), v809_x_2.clone(), v809_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.jsonFalse", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_jsonfalse "Lean.Json.jsonFalse" = {
        let v821_x_1 = 0u8;
        let v821_x_2 = s("false");
        let v822_x_1 = ctor(6, [v821_x_2.clone()], 1).u8(0, v821_x_1).finish();
        let v822_x_2 = nat(1024);
        let v819_x_1 = s("jsonFalse");
        let v819_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v819_x_3 = c_l_lean_json_json_quot_closed_0();
        let v822_x_3 = f_l_lean_name_mkstr3(v819_x_3.clone(), v819_x_2.clone(), v819_x_1.clone());
        ctor(3, [v822_x_3.clone(), v822_x_2.clone(), v822_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.jsonField", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_jsonfield "Lean.Json.jsonField" = {
        let v827_x_1 = c_l_lean_json_json_quot_closed_12();
        let v825_x_1 = s(": ");
        let v826_x_1 = ctor(5, [v825_x_1.clone()], 0).finish();
        let v826_x_2 = c_l_lean_json_jsonident();
        let v826_x_3 = c_l_lean_json_json_quot_closed_8();
        let v827_x_2 = ctor(2, [v826_x_3.clone(), v826_x_2.clone(), v826_x_1.clone()], 0).finish();
        let v827_x_3 = c_l_lean_json_json_quot_closed_8();
        let v828_x_1 = ctor(2, [v827_x_3.clone(), v827_x_2.clone(), v827_x_1.clone()], 0).finish();
        let v823_x_1 = c_l_lean_json_jsonfield_closed_0();
        let v823_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v823_x_3 = c_l_lean_json_json_quot_closed_0();
        let v828_x_2 = f_l_lean_name_mkstr3(v823_x_3.clone(), v823_x_2.clone(), v823_x_1.clone());
        let v828_x_3 = c_l_lean_json_jsonfield_closed_0();
        ctor(9, [v828_x_3.clone(), v828_x_2.clone(), v828_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_jsonfield_closed_0 "Lean.Json.jsonField._closed_0" = { s("jsonField") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.jsonIdent", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_jsonident "Lean.Json.jsonIdent" = {
        let v835_x_1 = c_l_lean_json_json_00_closed_4();
        let v833_x_1 = s("ident");
        let v834_x_1 = f_l_lean_name_mkstr1(v833_x_1.clone());
        let v835_x_2 = ctor(0, [v834_x_1.clone()], 0).finish();
        let v831_x_1 = s("orelse");
        let v835_x_3 = f_l_lean_name_mkstr1(v831_x_1.clone());
        let v836_x_1 = ctor(2, [v835_x_3.clone(), v835_x_2.clone(), v835_x_1.clone()], 0).finish();
        let v829_x_1 = c_l_lean_json_jsonident_closed_0();
        let v829_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v829_x_3 = c_l_lean_json_json_quot_closed_0();
        let v836_x_2 = f_l_lean_name_mkstr3(v829_x_3.clone(), v829_x_2.clone(), v829_x_1.clone());
        let v836_x_3 = c_l_lean_json_jsonident_closed_0();
        ctor(9, [v836_x_3.clone(), v836_x_2.clone(), v836_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_jsonident_closed_0 "Lean.Json.jsonIdent._closed_0" = { s("jsonIdent") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.jsonNull", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_jsonnull "Lean.Json.jsonNull" = {
        let v840_x_1 = 0u8;
        let v840_x_2 = s("null");
        let v841_x_1 = ctor(6, [v840_x_2.clone()], 1).u8(0, v840_x_1).finish();
        let v841_x_2 = nat(1024);
        let v838_x_1 = s("jsonNull");
        let v838_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v838_x_3 = c_l_lean_json_json_quot_closed_0();
        let v841_x_3 = f_l_lean_name_mkstr3(v838_x_3.clone(), v838_x_2.clone(), v838_x_1.clone());
        ctor(3, [v841_x_3.clone(), v841_x_2.clone(), v841_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_jsonnull_closed_0 "Lean.Json.jsonNull._closed_0" = { s("Json") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.jsonTrue", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_jsontrue "Lean.Json.jsonTrue" = {
        let v845_x_1 = 0u8;
        let v845_x_2 = s("true");
        let v846_x_1 = ctor(6, [v845_x_2.clone()], 1).u8(0, v845_x_1).finish();
        let v846_x_2 = nat(1024);
        let v843_x_1 = s("jsonTrue");
        let v843_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v843_x_3 = c_l_lean_json_json_quot_closed_0();
        let v846_x_3 = f_l_lean_name_mkstr3(v843_x_3.clone(), v843_x_2.clone(), v843_x_1.clone());
        ctor(3, [v846_x_3.clone(), v846_x_2.clone(), v846_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.termJson%_", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_termjson_x25 "Lean.Json.«termJson%_»" = {
        let v851_x_1 = c_l_lean_json_json_quot_closed_12();
        let v850_x_1 = s("json% ");
        let v851_x_2 = ctor(5, [v850_x_1.clone()], 0).finish();
        let v851_x_3 = c_l_lean_json_json_quot_closed_8();
        let v852_x_1 = ctor(2, [v851_x_3.clone(), v851_x_2.clone(), v851_x_1.clone()], 0).finish();
        let v852_x_2 = nat(1022);
        let v848_x_1 = s("termJson%_");
        let v848_x_2 = c_l_lean_json_jsonnull_closed_0();
        let v848_x_3 = c_l_lean_json_json_quot_closed_0();
        let v852_x_3 = f_l_lean_name_mkstr3(v848_x_3.clone(), v848_x_2.clone(), v848_x_1.clone());
        ctor(3, [v852_x_3.clone(), v852_x_2.clone(), v852_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json-__1", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json_x2d_1 "Lean.Json.«json-__1»" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_6();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_0 "Lean.Json.«json-__1»._closed_0" = {
        let x_1 = s("json-__1");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_1 "Lean.Json.«json-__1»._closed_1" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_0();
        let x_2 = c_l_lean_json_jsonnull_closed_0();
        let x_3 = c_l_lean_json_json_quot_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_2 "Lean.Json.«json-__1»._closed_2" = {
        let x_1 = s("scientific");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_3 "Lean.Json.«json-__1»._closed_3" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_4 "Lean.Json.«json-__1»._closed_4" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_3();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_5 "Lean.Json.«json-__1»._closed_5" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_4();
        let x_2 = c_l_lean_json_json_x2d_00_closed_6();
        let x_3 = c_l_lean_json_json_quot_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_1_closed_6 "Lean.Json.«json-__1»._closed_6" = {
        let x_1 = c_l_lean_json_json_x2d_1_closed_5();
        let x_2 = boxed(1022);
        let x_3 = c_l_lean_json_json_x2d_1_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_00_closed_2 "Lean.Json.«json-_»._closed_2" = {
        let x_1 = s("optional");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_00_closed_3 "Lean.Json.«json-_»._closed_3" = {
        let x_1 = c_l_lean_json_json_x2d_00_closed_2();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_00_closed_4 "Lean.Json.«json-_»._closed_4" = {
        let x_1 = s("-");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_00_closed_5 "Lean.Json.«json-_»._closed_5" = {
        let x_1 = c_l_lean_json_json_x2d_00_closed_4();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x2d_00_closed_6 "Lean.Json.«json-_»._closed_6" = {
        let x_1 = c_l_lean_json_json_x2d_00_closed_5();
        let x_2 = c_l_lean_json_json_x2d_00_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json[_]", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json_x5b_x5d "Lean.Json.«json[_]»" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_12();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_0 "Lean.Json.«json[_]»._closed_0" = {
        let x_1 = s("json[_]");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_1 "Lean.Json.«json[_]»._closed_1" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_0();
        let x_2 = c_l_lean_json_jsonnull_closed_0();
        let x_3 = c_l_lean_json_json_quot_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_10 "Lean.Json.«json[_]»._closed_10" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_9();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_11 "Lean.Json.«json[_]»._closed_11" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_10();
        let x_2 = c_l_lean_json_json_x5b_x5d_closed_8();
        let x_3 = c_l_lean_json_json_quot_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_12 "Lean.Json.«json[_]»._closed_12" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_11();
        let x_2 = boxed(1024);
        let x_3 = c_l_lean_json_json_x5b_x5d_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_2 "Lean.Json.«json[_]»._closed_2" = {
        let x_1 = s("[");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_3 "Lean.Json.«json[_]»._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_json_json_x5b_x5d_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_4 "Lean.Json.«json[_]»._closed_4" = {
        let x_1 = s(",");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_5 "Lean.Json.«json[_]»._closed_5" = {
        let x_1 = s(", ");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_6 "Lean.Json.«json[_]»._closed_6" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_5();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_7 "Lean.Json.«json[_]»._closed_7" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_json_json_x5b_x5d_closed_6();
        let x_3 = c_l_lean_json_json_x5b_x5d_closed_4();
        let x_4 = c_l_lean_json_json_quot_closed_12();
        let x_5 = ctor(10, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_8 "Lean.Json.«json[_]»._closed_8" = {
        let x_1 = c_l_lean_json_json_x5b_x5d_closed_7();
        let x_2 = c_l_lean_json_json_x5b_x5d_closed_3();
        let x_3 = c_l_lean_json_json_quot_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x5b_x5d_closed_9 "Lean.Json.«json[_]»._closed_9" = {
        let x_1 = s("]");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.json{_}", module = "Lean.Data.Json.Elab")] pub c_l_lean_json_json_x7b_x7d "Lean.Json.«json{_}»" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_9();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_0 "Lean.Json.«json{_}»._closed_0" = {
        let x_1 = s("json{_}");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_1 "Lean.Json.«json{_}»._closed_1" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_0();
        let x_2 = c_l_lean_json_jsonnull_closed_0();
        let x_3 = c_l_lean_json_json_quot_closed_0();
        let x_4 = f_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_2 "Lean.Json.«json{_}»._closed_2" = {
        let x_1 = s("{");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_3 "Lean.Json.«json{_}»._closed_3" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_json_json_x7b_x7d_closed_2();
        let x_3 = ctor(6, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_4 "Lean.Json.«json{_}»._closed_4" = {
        let x_1 = 0u8;
        let x_2 = c_l_lean_json_json_x5b_x5d_closed_6();
        let x_3 = c_l_lean_json_json_x5b_x5d_closed_4();
        let x_4 = c_l_lean_json_jsonfield();
        let x_5 = ctor(10, [x_4.clone(), x_3.clone(), x_2.clone()], 1).u8(0, x_1).finish();
        x_5
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_5 "Lean.Json.«json{_}»._closed_5" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_4();
        let x_2 = c_l_lean_json_json_x7b_x7d_closed_3();
        let x_3 = c_l_lean_json_json_quot_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_6 "Lean.Json.«json{_}»._closed_6" = {
        let x_1 = s("}");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_7 "Lean.Json.«json{_}»._closed_7" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_6();
        let x_2 = ctor(5, [x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_8 "Lean.Json.«json{_}»._closed_8" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_7();
        let x_2 = c_l_lean_json_json_x7b_x7d_closed_5();
        let x_3 = c_l_lean_json_json_quot_closed_8();
        let x_4 = ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_json_json_x7b_x7d_closed_9 "Lean.Json.«json{_}»._closed_9" = {
        let x_1 = c_l_lean_json_json_x7b_x7d_closed_8();
        let x_2 = boxed(1024);
        let x_3 = c_l_lean_json_json_x7b_x7d_closed_1();
        let x_4 = ctor(3, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
}
