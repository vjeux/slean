//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPOST: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPost";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPRE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPre";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command_Builtin_grind_propagator____:=_", module = "Init.Grind.Propagator")] pub c_l_lean_parser_command_builtin_grind_propagator_x3a_x3d "Lean.Parser.«command_Builtin_grind_propagator____:=_»" = {
        let v1720_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_35();
        let v1719_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_31();
        let v1718_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21();
        let v1717_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_17();
        let v1716_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21();
        let v1714_x_1 = s("builtin_grind_propagator ");
        let v1715_x_1 = ctor(5, [v1714_x_1.clone()], 0).finish();
        let v1715_x_2 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_11();
        let v1715_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1716_x_2 = ctor(2, [v1715_x_3.clone(), v1715_x_2.clone(), v1715_x_1.clone()], 0).finish();
        let v1716_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1717_x_2 = ctor(2, [v1716_x_3.clone(), v1716_x_2.clone(), v1716_x_1.clone()], 0).finish();
        let v1717_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1718_x_2 = ctor(2, [v1717_x_3.clone(), v1717_x_2.clone(), v1717_x_1.clone()], 0).finish();
        let v1718_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1719_x_2 = ctor(2, [v1718_x_3.clone(), v1718_x_2.clone(), v1718_x_1.clone()], 0).finish();
        let v1719_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1720_x_2 = ctor(2, [v1719_x_3.clone(), v1719_x_2.clone(), v1719_x_1.clone()], 0).finish();
        let v1720_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1712_x_1 = ctor(2, [v1720_x_3.clone(), v1720_x_2.clone(), v1720_x_1.clone()], 0).finish();
        let v1712_x_2 = nat(1022);
        let v1711_x_1 = s("command_Builtin_grind_propagator____:=_");
        let v1711_x_2 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_1();
        let v1711_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_0();
        let v1712_x_3 = f_l_lean_name_mkstr3(v1711_x_3.clone(), v1711_x_2.clone(), v1711_x_1.clone());
        ctor(3, [v1712_x_3.clone(), v1712_x_2.clone(), v1712_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command_Grind_propagator___(_):=_", module = "Init.Grind.Propagator")] pub c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d "Lean.Parser.«command_Grind_propagator___(_):=_»" = {
        let v1801_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_35();
        let v1798_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_31();
        let v1794_x_1 = s(")");
        let v1795_x_1 = ctor(5, [v1794_x_1.clone()], 0).finish();
        let v1792_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21();
        let v1790_x_1 = s(" (");
        let v1791_x_1 = ctor(5, [v1790_x_1.clone()], 0).finish();
        let v1788_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21();
        let v1784_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_17();
        let v1780_x_1 = s("grind_propagator ");
        let v1781_x_1 = ctor(5, [v1780_x_1.clone()], 0).finish();
        let v1781_x_2 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_11();
        let v1781_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1784_x_2 = ctor(2, [v1781_x_3.clone(), v1781_x_2.clone(), v1781_x_1.clone()], 0).finish();
        let v1784_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1788_x_2 = ctor(2, [v1784_x_3.clone(), v1784_x_2.clone(), v1784_x_1.clone()], 0).finish();
        let v1788_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1791_x_2 = ctor(2, [v1788_x_3.clone(), v1788_x_2.clone(), v1788_x_1.clone()], 0).finish();
        let v1791_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1792_x_2 = ctor(2, [v1791_x_3.clone(), v1791_x_2.clone(), v1791_x_1.clone()], 0).finish();
        let v1792_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1795_x_2 = ctor(2, [v1792_x_3.clone(), v1792_x_2.clone(), v1792_x_1.clone()], 0).finish();
        let v1795_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1798_x_2 = ctor(2, [v1795_x_3.clone(), v1795_x_2.clone(), v1795_x_1.clone()], 0).finish();
        let v1798_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1801_x_2 = ctor(2, [v1798_x_3.clone(), v1798_x_2.clone(), v1798_x_1.clone()], 0).finish();
        let v1801_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1802_x_1 = ctor(2, [v1801_x_3.clone(), v1801_x_2.clone(), v1801_x_1.clone()], 0).finish();
        let v1802_x_2 = nat(1022);
        let v1796_x_1 = s("command_Grind_propagator___(_):=_");
        let v1796_x_2 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_1();
        let v1796_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_0();
        let v1802_x_3 = f_l_lean_name_mkstr3(v1796_x_3.clone(), v1796_x_2.clone(), v1796_x_1.clone());
        ctor(3, [v1802_x_3.clone(), v1802_x_2.clone(), v1802_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_0 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_1 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_11 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_11" = {
        let v1807_x_1 = s("docComment");
        let v1778_x_1 = f_l_lean_name_mkstr1(v1807_x_1.clone());
        let x_1 = ctor(0, [v1778_x_1.clone()], 0).finish();
        let v1805_x_1 = s("optional");
        let x_2 = f_l_lean_name_mkstr1(v1805_x_1.clone());
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_17 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_17" = {
        let x_1 = G_L_LEAN_PARSER_TACTIC_SIMPPOST.get().clone();
        let x_2 = G_L_LEAN_PARSER_TACTIC_SIMPPRE.get().clone();
        let v1783_x_1 = s("orelse");
        let x_3 = f_l_lean_name_mkstr1(v1783_x_1.clone());
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_21" = {
        let v1787_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1787_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_31 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_31" = {
        let x_1 = s(" := ");
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_35 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_35" = {
        let x_1 = nat(0);
        let v1800_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v1800_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5 "Lean.Parser.«command_Grind_propagator___(_):=_»._closed_5" = {
        let x_1 = s("andthen");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.grindPropagatorBuiltinAttr", module = "Init.Grind.Propagator")] pub c_l_lean_parser_grindpropagatorbuiltinattr "Lean.Parser.grindPropagatorBuiltinAttr" = {
        let v1912_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_21();
        let v1911_x_1 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_17();
        let v1910_x_1 = 0u8;
        let v1910_x_2 = s("builtin_grind_propagator");
        let v1911_x_2 = ctor(6, [v1910_x_2.clone()], 1).u8(0, v1910_x_1).finish();
        let v1911_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1912_x_2 = ctor(2, [v1911_x_3.clone(), v1911_x_2.clone(), v1911_x_1.clone()], 0).finish();
        let v1912_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_5();
        let v1913_x_1 = ctor(2, [v1912_x_3.clone(), v1912_x_2.clone(), v1912_x_1.clone()], 0).finish();
        let v1913_x_2 = nat(1022);
        let v1908_x_1 = s("grindPropagatorBuiltinAttr");
        let v1908_x_2 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_1();
        let v1908_x_3 = c_l_lean_parser_command_grind_propagator_x28_x29_x3a_x3d_00_closed_0();
        let v1913_x_3 = f_l_lean_name_mkstr3(v1908_x_3.clone(), v1908_x_2.clone(), v1908_x_1.clone());
        ctor(3, [v1913_x_3.clone(), v1913_x_2.clone(), v1913_x_1.clone()], 0).finish()
    } }
}
