//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::s;
    lean_obj::import! {
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instImpl._@.Lean.Widget.Basic.173954553._hygCtx._hyg.3", module = "Lean.Widget.Basic")] pub c_l_lean_widget_instimpl_00_x40_lean_widget_basic_173954553_hygctx_hyg_3 "Lean.Widget.instImpl._@.Lean.Widget.Basic.173954553._hygCtx._hyg.3" = {
        let v1811_x_1 = s("TermInfo");
        let v1811_x_2 = c_l_lean_widget_instimpl_closed_1_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        let v1811_x_3 = c_l_lean_widget_instimpl_closed_0_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        f_l_lean_name_mkstr3(v1811_x_3.clone(), v1811_x_2.clone(), v1811_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instImpl._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3", module = "Lean.Widget.Basic")] pub c_l_lean_widget_instimpl_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3 "Lean.Widget.instImpl._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3" = {
        let v1817_x_1 = s("InfoWithCtx");
        let v1817_x_2 = c_l_lean_widget_instimpl_closed_1_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        let v1817_x_3 = c_l_lean_widget_instimpl_closed_0_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        f_l_lean_name_mkstr3(v1817_x_3.clone(), v1817_x_2.clone(), v1817_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instImpl._@.Lean.Widget.Basic.2318528980._hygCtx._hyg.3", module = "Lean.Widget.Basic")] pub c_l_lean_widget_instimpl_00_x40_lean_widget_basic_2318528980_hygctx_hyg_3 "Lean.Widget.instImpl._@.Lean.Widget.Basic.2318528980._hygCtx._hyg.3" = {
        let v1812_x_1 = s("ContextInfo");
        let v1812_x_2 = c_l_lean_widget_instimpl_closed_1_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        let v1812_x_3 = c_l_lean_widget_instimpl_closed_0_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        f_l_lean_name_mkstr3(v1812_x_3.clone(), v1812_x_2.clone(), v1812_x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instImpl._@.Lean.Widget.Basic.4075166457._hygCtx._hyg.3", module = "Lean.Widget.Basic")] pub c_l_lean_widget_instimpl_00_x40_lean_widget_basic_4075166457_hygctx_hyg_3 "Lean.Widget.instImpl._@.Lean.Widget.Basic.4075166457._hygCtx._hyg.3" = {
        let v1813_x_1 = s("LocalContext");
        let v1813_x_2 = c_l_lean_widget_instimpl_closed_0_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3();
        f_l_lean_name_mkstr2(v1813_x_2.clone(), v1813_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instimpl_closed_0_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3 "Lean.Widget.instImpl._closed_0._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_widget_instimpl_closed_1_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3 "Lean.Widget.instImpl._closed_1._@.Lean.Widget.Basic.2038268869._hygCtx._hyg.3" = { s("Elab") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instTypeNameContextInfo", module = "Lean.Widget.Basic")] pub c_l_lean_widget_insttypenamecontextinfo "Lean.Widget.instTypeNameContextInfo" = { c_l_lean_widget_instimpl_00_x40_lean_widget_basic_2318528980_hygctx_hyg_3() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instTypeNameInfoWithCtx", module = "Lean.Widget.Basic")] pub c_l_lean_widget_insttypenameinfowithctx "Lean.Widget.instTypeNameInfoWithCtx" = { c_l_lean_widget_instimpl_00_x40_lean_widget_basic_2038268869_hygctx_hyg_3() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instTypeNameLocalContext", module = "Lean.Widget.Basic")] pub c_l_lean_widget_insttypenamelocalcontext "Lean.Widget.instTypeNameLocalContext" = { c_l_lean_widget_instimpl_00_x40_lean_widget_basic_4075166457_hygctx_hyg_3() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instTypeNameTermInfo", module = "Lean.Widget.Basic")] pub c_l_lean_widget_insttypenameterminfo "Lean.Widget.instTypeNameTermInfo" = { c_l_lean_widget_instimpl_00_x40_lean_widget_basic_173954553_hygctx_hyg_3() } }
}
