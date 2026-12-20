//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): `raw.check` option and raw term elaborators.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::init::system::io_error::Error as IoError;

fn private_name(parts: &[&str]) -> Name {
    let m = name(&["_private", "Lean", "Elab", "RawTerm"]);
    parts.iter().fold(Name::num(m, Nat::small(0)), |p, s| {
        Name::str(p, LString::new(s))
    })
}

/// `register_builtin_option raw.check : Bool`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.RawTerm.0.Lean.Elab.RawTerm.initFn._@.Lean.Elab.RawTerm.3593490224._hygCtx._hyg.4",
    io,
    boxed
)]
pub fn init_fn_raw_check() -> Result<lean_types::lean::data::options::Option<lean_obj::Obj>, IoError>
{
    crate::data::data::options::register_builtin_bool_option(
        name(&["raw", "check"]),
        false,
        "type check each raw term right away, reporting type errors at the ill-typed subterm",
        private_name(&["Lean", "Elab", "RawTerm", "raw", "check"]),
    )
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_lean_mk_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_array";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.Delab.instInhabitedDoc.default", module = "Lean.Elab.RawTerm.Delab")] pub c_l_lean_elab_rawterm_delab_instinhabiteddoc_default "Lean.Elab.RawTerm.Delab.instInhabitedDoc.default" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.Delab.instInhabitedFrame.default", module = "Lean.Elab.RawTerm.Delab")] pub c_l_lean_elab_rawterm_delab_instinhabitedframe_default "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_0 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_1 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_0();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_2 "Lean.Elab.RawTerm.Delab.instInhabitedFrame.default._closed_2" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = boxed(0);
        let x_4 = ctor(0, [x_3.clone(), x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedDoc", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instinhabiteddoc "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedDoc" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedFrame", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instinhabitedframe "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instInhabitedFrame" = {
        let x_1 = c_l_lean_elab_rawterm_delab_instinhabitedframe_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_34();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_0 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_0" = {
        let x_1 = s("fun");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_1" = {
        let x_1 = s("forall");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_10 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_10" = {
        let x_1 = s("as");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_11 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_11" = {
        let x_1 = s("with");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_12 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_12" = {
        let x_1 = s("return");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_13 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_13" = {
        let x_1 = s("then");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_14 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_14" = {
        let x_1 = s("else");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_15 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_15" = {
        let x_1 = s("_");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_16 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_16" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_15();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_17 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_17" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_16();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_14();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_18 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_18" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_17();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_13();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_19 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_19" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_18();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_12();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_2 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_2" = {
        let x_1 = s("let");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_20 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_20" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_19();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_11();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_21 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_21" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_20();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_10();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_22 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_22" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_21();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_9();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_23 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_23" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_22();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_8();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_24 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_24" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_23();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_7();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_25 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_25" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_24();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_6();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_26 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_26" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_25();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_5();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_27 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_27" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_26();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_4();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_28 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_28" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_27();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_3();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_29 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_29" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_28();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_2();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_3 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_3" = {
        let x_1 = s("have");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_30 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_30" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_29();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_1();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_31 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_31" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_30();
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_0();
        let x_3 = ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_32 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_32" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_33 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_33" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_32();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_34 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_34" = {
        use lean_obj::{LString, Value as _};
        use lean_types::lean_std::data::hash_set::basic::HashSet;
        use slean_rt::containers::hash_set::HashSetExt as _;
        let mut set: HashSet<LString> = HashSet::empty();
        for kw in [
            "fun", "forall", "let", "have", "raw_let", "proj", "Sort", "Type", "Prop", "case",
            "as", "with", "return", "then", "else", "_",
        ] {
            set = set.insert(LString::new(kw));
        }
        set.into_obj()
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_4 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_4" = {
        let x_1 = s("raw_let");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_5 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_5" = {
        let x_1 = s("proj");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_6 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_6" = {
        let x_1 = s("Sort");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_7 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_7" = {
        let x_1 = s("Type");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_8 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_8" = {
        let x_1 = s("Prop");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_keywords_closed_9 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.keywords._closed_9" = {
        let x_1 = s("case");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_0 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_0" = {
        let x_1 = s("_raw_lit");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_1" = {
        let x_1 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_2 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.litMarker._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_litmarker_closed_1();
        let x_3 = f_l_lean_expr_const_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedAppSeg.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedappseg_default "Lean.Elab.RawTerm.instInhabitedAppSeg.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_0 "Lean.Elab.RawTerm.instInhabitedAppSeg.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_1 "Lean.Elab.RawTerm.instInhabitedAppSeg.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default_closed_0();
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_3 = boxed(0);
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedBinder.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedbinder_default "Lean.Elab.RawTerm.instInhabitedBinder.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_3();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_0 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_0" = {
        let x_1 = s("_inhabitedExprDummy");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_1 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_1" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_1();
        let x_3 = f_l_lean_expr_const_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_3 "Lean.Elab.RawTerm.instInhabitedBinder.default._closed_3" = {
        let x_1 = 0u8;
        let x_2 = 0u8;
        let x_3 = boxed(0);
        let x_4 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_5 = boxed(0);
        let x_6 = ctor(0, [x_5.clone(), x_4.clone(), x_3.clone(), x_3.clone()], 2).u8(0, x_2).u8(1, x_1).finish();
        x_6
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default", module = "Lean.Elab.RawTerm.Parser")] pub c_l_lean_elab_rawterm_instinhabitedholeteleentry_default "Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedholeteleentry_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_rawterm_instinhabitedholeteleentry_default_closed_0 "Lean.Elab.RawTerm.instInhabitedHoleTeleEntry.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_rawterm_instinhabitedbinder_default_closed_2();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedAppSeg", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedappseg "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedAppSeg" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedappseg_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedBinder", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedbinder "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedBinder" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedbinder_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedHoleTeleEntry", module = "Lean.Elab.RawTerm.Parser")] pub c_l_private_lean_elab_rawterm_parser_0_lean_elab_rawterm_instinhabitedholeteleentry "_private.Lean.Elab.RawTerm.Parser.0.Lean.Elab.RawTerm.instInhabitedHoleTeleEntry" = {
        let x_1 = c_l_lean_elab_rawterm_instinhabitedholeteleentry_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instanceOf._boxed_const_1", module = "Lean.Elab.RawTerm.Delab")] pub c_l_private_lean_elab_rawterm_delab_0_lean_elab_rawterm_delab_instanceof_boxed_const_1 "_private.Lean.Elab.RawTerm.Delab.0.Lean.Elab.RawTerm.Delab.instanceOf._boxed_const_1" = {
        use lean_obj::Value as _;
        use lean_types::BoxedApi as _;
        lean_types::Boxed::new(1usize).into_obj()
    } }
}
