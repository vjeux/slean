//! The closed constants of the Lean module this file stands for (spec 016 FR70).

#![forbid(unsafe_code)]

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPOST: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPost";
        pub static G_L_LEAN_PARSER_TACTIC_SIMPPRE: lean_obj::Obj = "l_Lean_Parser_Tactic_simpPre";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.sevalprocAttr", module = "Init.Simproc")] pub c_l_lean_parser_attr_sevalprocattr "Lean.Parser.Attr.sevalprocAttr" = {
        let v1609_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1608_x_1 = 0u8;
        let v1608_x_2 = s("sevalproc");
        let v1609_x_2 = ctor(6, [v1608_x_2.clone()], 1).u8(0, v1608_x_1).finish();
        let v1609_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1610_x_1 = ctor(2, [v1609_x_3.clone(), v1609_x_2.clone(), v1609_x_1.clone()], 0).finish();
        let v1610_x_2 = nat(1022);
        let v1606_x_1 = s("sevalprocAttr");
        let v1606_x_2 = c_l_lean_parser_attr_simprocattr_closed_0();
        let v1606_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1606_x_4 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1610_x_3 = f_l_lean_name_mkstr4(v1606_x_4.clone(), v1606_x_3.clone(), v1606_x_2.clone(), v1606_x_1.clone());
        ctor(3, [v1610_x_3.clone(), v1610_x_2.clone(), v1610_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.sevalprocBuiltinAttr", module = "Init.Simproc")] pub c_l_lean_parser_attr_sevalprocbuiltinattr "Lean.Parser.Attr.sevalprocBuiltinAttr" = {
        let v1615_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1614_x_1 = 0u8;
        let v1614_x_2 = s("builtin_sevalproc");
        let v1615_x_2 = ctor(6, [v1614_x_2.clone()], 1).u8(0, v1614_x_1).finish();
        let v1615_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1616_x_1 = ctor(2, [v1615_x_3.clone(), v1615_x_2.clone(), v1615_x_1.clone()], 0).finish();
        let v1616_x_2 = nat(1022);
        let v1612_x_1 = s("sevalprocBuiltinAttr");
        let v1612_x_2 = c_l_lean_parser_attr_simprocattr_closed_0();
        let v1612_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1612_x_4 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1616_x_3 = f_l_lean_name_mkstr4(v1612_x_4.clone(), v1612_x_3.clone(), v1612_x_2.clone(), v1612_x_1.clone());
        ctor(3, [v1616_x_3.clone(), v1616_x_2.clone(), v1616_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.simprocAttr", module = "Init.Simproc")] pub c_l_lean_parser_attr_simprocattr "Lean.Parser.Attr.simprocAttr" = {
        let v1633_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1632_x_1 = 0u8;
        let v1632_x_2 = s("simproc");
        let v1633_x_2 = ctor(6, [v1632_x_2.clone()], 1).u8(0, v1632_x_1).finish();
        let v1633_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1634_x_1 = ctor(2, [v1633_x_3.clone(), v1633_x_2.clone(), v1633_x_1.clone()], 0).finish();
        let v1634_x_2 = nat(1022);
        let v1630_x_1 = s("simprocAttr");
        let v1630_x_2 = c_l_lean_parser_attr_simprocattr_closed_0();
        let v1630_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1630_x_4 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1634_x_3 = f_l_lean_name_mkstr4(v1630_x_4.clone(), v1630_x_3.clone(), v1630_x_2.clone(), v1630_x_1.clone());
        ctor(3, [v1634_x_3.clone(), v1634_x_2.clone(), v1634_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_attr_simprocattr_closed_0 "Lean.Parser.Attr.simprocAttr._closed_0" = { s("Attr") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Attr.simprocBuiltinAttr", module = "Init.Simproc")] pub c_l_lean_parser_attr_simprocbuiltinattr "Lean.Parser.Attr.simprocBuiltinAttr" = {
        let v1639_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1638_x_1 = 0u8;
        let v1638_x_2 = s("builtin_simproc");
        let v1639_x_2 = ctor(6, [v1638_x_2.clone()], 1).u8(0, v1638_x_1).finish();
        let v1639_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1640_x_1 = ctor(2, [v1639_x_3.clone(), v1639_x_2.clone(), v1639_x_1.clone()], 0).finish();
        let v1640_x_2 = nat(1022);
        let v1636_x_1 = s("simprocBuiltinAttr");
        let v1636_x_2 = c_l_lean_parser_attr_simprocattr_closed_0();
        let v1636_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1636_x_4 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1640_x_3 = f_l_lean_name_mkstr4(v1636_x_4.clone(), v1636_x_3.clone(), v1636_x_2.clone(), v1636_x_1.clone());
        ctor(3, [v1640_x_3.clone(), v1640_x_2.clone(), v1640_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command__Builtin_dsimproc__[_]_(_):=_", module = "Init.Simproc")] pub c_l_lean_parser_command_builtin_dsimproc_x5b_x5d_x28_x29_x3a_x3d "Lean.Parser.«command__Builtin_dsimproc__[_]_(_):=_»" = {
        let v1700_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1699_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_51();
        let v1698_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_48();
        let v1709_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1708_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_41();
        let v1707_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1706_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_37();
        let v1705_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1703_x_1 = s("builtin_dsimproc ");
        let v1704_x_1 = ctor(5, [v1703_x_1.clone()], 0).finish();
        let v1704_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_15();
        let v1704_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1705_x_2 = ctor(2, [v1704_x_3.clone(), v1704_x_2.clone(), v1704_x_1.clone()], 0).finish();
        let v1705_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1706_x_2 = ctor(2, [v1705_x_3.clone(), v1705_x_2.clone(), v1705_x_1.clone()], 0).finish();
        let v1706_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1707_x_2 = ctor(2, [v1706_x_3.clone(), v1706_x_2.clone(), v1706_x_1.clone()], 0).finish();
        let v1707_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1708_x_2 = ctor(2, [v1707_x_3.clone(), v1707_x_2.clone(), v1707_x_1.clone()], 0).finish();
        let v1708_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1709_x_2 = ctor(2, [v1708_x_3.clone(), v1708_x_2.clone(), v1708_x_1.clone()], 0).finish();
        let v1709_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1698_x_2 = ctor(2, [v1709_x_3.clone(), v1709_x_2.clone(), v1709_x_1.clone()], 0).finish();
        let v1698_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1699_x_2 = ctor(2, [v1698_x_3.clone(), v1698_x_2.clone(), v1698_x_1.clone()], 0).finish();
        let v1699_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1700_x_2 = ctor(2, [v1699_x_3.clone(), v1699_x_2.clone(), v1699_x_1.clone()], 0).finish();
        let v1700_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1701_x_1 = ctor(2, [v1700_x_3.clone(), v1700_x_2.clone(), v1700_x_1.clone()], 0).finish();
        let v1701_x_2 = nat(1022);
        let v1697_x_1 = s("command__Builtin_dsimproc__[_]_(_):=_");
        let v1697_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1697_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1701_x_3 = f_l_lean_name_mkstr3(v1697_x_3.clone(), v1697_x_2.clone(), v1697_x_1.clone());
        ctor(3, [v1701_x_3.clone(), v1701_x_2.clone(), v1701_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command__Builtin_simproc__[_]_(_):=_", module = "Init.Simproc")] pub c_l_lean_parser_command_builtin_simproc_x5b_x5d_x28_x29_x3a_x3d "Lean.Parser.«command__Builtin_simproc__[_]_(_):=_»" = {
        let v1725_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1724_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_51();
        let v1723_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_48();
        let v1734_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1733_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_41();
        let v1732_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1731_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_37();
        let v1730_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1728_x_1 = s("builtin_simproc ");
        let v1729_x_1 = ctor(5, [v1728_x_1.clone()], 0).finish();
        let v1729_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_15();
        let v1729_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1730_x_2 = ctor(2, [v1729_x_3.clone(), v1729_x_2.clone(), v1729_x_1.clone()], 0).finish();
        let v1730_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1731_x_2 = ctor(2, [v1730_x_3.clone(), v1730_x_2.clone(), v1730_x_1.clone()], 0).finish();
        let v1731_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1732_x_2 = ctor(2, [v1731_x_3.clone(), v1731_x_2.clone(), v1731_x_1.clone()], 0).finish();
        let v1732_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1733_x_2 = ctor(2, [v1732_x_3.clone(), v1732_x_2.clone(), v1732_x_1.clone()], 0).finish();
        let v1733_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1734_x_2 = ctor(2, [v1733_x_3.clone(), v1733_x_2.clone(), v1733_x_1.clone()], 0).finish();
        let v1734_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1723_x_2 = ctor(2, [v1734_x_3.clone(), v1734_x_2.clone(), v1734_x_1.clone()], 0).finish();
        let v1723_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1724_x_2 = ctor(2, [v1723_x_3.clone(), v1723_x_2.clone(), v1723_x_1.clone()], 0).finish();
        let v1724_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1725_x_2 = ctor(2, [v1724_x_3.clone(), v1724_x_2.clone(), v1724_x_1.clone()], 0).finish();
        let v1725_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1726_x_1 = ctor(2, [v1725_x_3.clone(), v1725_x_2.clone(), v1725_x_1.clone()], 0).finish();
        let v1726_x_2 = nat(1022);
        let v1722_x_1 = s("command__Builtin_simproc__[_]_(_):=_");
        let v1722_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1722_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1726_x_3 = f_l_lean_name_mkstr3(v1722_x_3.clone(), v1722_x_2.clone(), v1722_x_1.clone());
        ctor(3, [v1726_x_3.clone(), v1726_x_2.clone(), v1726_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command__Dsimproc__[_]_(_):=_", module = "Init.Simproc")] pub c_l_lean_parser_command_dsimproc_x5b_x5d_x28_x29_x3a_x3d "Lean.Parser.«command__Dsimproc__[_]_(_):=_»" = {
        let v1768_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1767_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_51();
        let v1766_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_48();
        let v1777_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1776_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_41();
        let v1775_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1774_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_37();
        let v1773_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1771_x_1 = s("dsimproc ");
        let v1772_x_1 = ctor(5, [v1771_x_1.clone()], 0).finish();
        let v1772_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_15();
        let v1772_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1773_x_2 = ctor(2, [v1772_x_3.clone(), v1772_x_2.clone(), v1772_x_1.clone()], 0).finish();
        let v1773_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1774_x_2 = ctor(2, [v1773_x_3.clone(), v1773_x_2.clone(), v1773_x_1.clone()], 0).finish();
        let v1774_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1775_x_2 = ctor(2, [v1774_x_3.clone(), v1774_x_2.clone(), v1774_x_1.clone()], 0).finish();
        let v1775_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1776_x_2 = ctor(2, [v1775_x_3.clone(), v1775_x_2.clone(), v1775_x_1.clone()], 0).finish();
        let v1776_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1777_x_2 = ctor(2, [v1776_x_3.clone(), v1776_x_2.clone(), v1776_x_1.clone()], 0).finish();
        let v1777_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1766_x_2 = ctor(2, [v1777_x_3.clone(), v1777_x_2.clone(), v1777_x_1.clone()], 0).finish();
        let v1766_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1767_x_2 = ctor(2, [v1766_x_3.clone(), v1766_x_2.clone(), v1766_x_1.clone()], 0).finish();
        let v1767_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1768_x_2 = ctor(2, [v1767_x_3.clone(), v1767_x_2.clone(), v1767_x_1.clone()], 0).finish();
        let v1768_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1769_x_1 = ctor(2, [v1768_x_3.clone(), v1768_x_2.clone(), v1768_x_1.clone()], 0).finish();
        let v1769_x_2 = nat(1022);
        let v1765_x_1 = s("command__Dsimproc__[_]_(_):=_");
        let v1765_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1765_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1769_x_3 = f_l_lean_name_mkstr3(v1765_x_3.clone(), v1765_x_2.clone(), v1765_x_1.clone());
        ctor(3, [v1769_x_3.clone(), v1769_x_2.clone(), v1769_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.command__Simproc__[_]_(_):=_", module = "Init.Simproc")] pub c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d "Lean.Parser.«command__Simproc__[_]_(_):=_»" = {
        let v1890_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1889_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_51();
        let v1887_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_48();
        let v1885_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1882_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_41();
        let v1879_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1878_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_37();
        let v1864_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22();
        let v1858_x_1 = s("simproc ");
        let v1859_x_1 = ctor(5, [v1858_x_1.clone()], 0).finish();
        let v1859_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_15();
        let v1859_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1864_x_2 = ctor(2, [v1859_x_3.clone(), v1859_x_2.clone(), v1859_x_1.clone()], 0).finish();
        let v1864_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1878_x_2 = ctor(2, [v1864_x_3.clone(), v1864_x_2.clone(), v1864_x_1.clone()], 0).finish();
        let v1878_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1879_x_2 = ctor(2, [v1878_x_3.clone(), v1878_x_2.clone(), v1878_x_1.clone()], 0).finish();
        let v1879_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1882_x_2 = ctor(2, [v1879_x_3.clone(), v1879_x_2.clone(), v1879_x_1.clone()], 0).finish();
        let v1882_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1885_x_2 = ctor(2, [v1882_x_3.clone(), v1882_x_2.clone(), v1882_x_1.clone()], 0).finish();
        let v1885_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1887_x_2 = ctor(2, [v1885_x_3.clone(), v1885_x_2.clone(), v1885_x_1.clone()], 0).finish();
        let v1887_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1889_x_2 = ctor(2, [v1887_x_3.clone(), v1887_x_2.clone(), v1887_x_1.clone()], 0).finish();
        let v1889_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1890_x_2 = ctor(2, [v1889_x_3.clone(), v1889_x_2.clone(), v1889_x_1.clone()], 0).finish();
        let v1890_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1891_x_1 = ctor(2, [v1890_x_3.clone(), v1890_x_2.clone(), v1890_x_1.clone()], 0).finish();
        let v1891_x_2 = nat(1022);
        let v1870_x_1 = s("command__Simproc__[_]_(_):=_");
        let v1870_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1870_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1891_x_3 = f_l_lean_name_mkstr3(v1870_x_3.clone(), v1870_x_2.clone(), v1870_x_1.clone());
        ctor(3, [v1891_x_3.clone(), v1891_x_2.clone(), v1891_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_15 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_15" = {
        let v1855_x_1 = s("attrKind");
        let v1856_x_1 = f_l_lean_name_mkstr1(v1855_x_1.clone());
        let x_1 = ctor(0, [v1856_x_1.clone()], 0).finish();
        let v1894_x_1 = s("docComment");
        let v1852_x_1 = f_l_lean_name_mkstr1(v1894_x_1.clone());
        let v1853_x_1 = ctor(0, [v1852_x_1.clone()], 0).finish();
        let v1853_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_7();
        let x_2 = ctor(1, [v1853_x_2.clone(), v1853_x_1.clone()], 0).finish();
        let x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        ctor(2, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_22 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_22" = {
        let v1863_x_1 = G_L_LEAN_PARSER_TACTIC_SIMPPOST.get().clone();
        let v1863_x_2 = G_L_LEAN_PARSER_TACTIC_SIMPPRE.get().clone();
        let v1862_x_1 = s("orelse");
        let v1863_x_3 = f_l_lean_name_mkstr1(v1862_x_1.clone());
        let x_1 = ctor(2, [v1863_x_3.clone(), v1863_x_2.clone(), v1863_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_7();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_28" = {
        let v1868_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1868_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_37 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_37" = {
        let v1876_x_1 = s("]");
        let v1877_x_1 = ctor(5, [v1876_x_1.clone()], 0).finish();
        let v1873_x_1 = 0u8;
        let v1872_x_1 = s(", ");
        let v1873_x_2 = ctor(5, [v1872_x_1.clone()], 0).finish();
        let v1873_x_3 = s(",");
        let v1873_x_4 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1874_x_1 = ctor(10, [v1873_x_4.clone(), v1873_x_3.clone(), v1873_x_2.clone()], 1).u8(0, v1873_x_1).finish();
        let v1866_x_1 = s("[");
        let v1874_x_2 = ctor(5, [v1866_x_1.clone()], 0).finish();
        let v1874_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1877_x_2 = ctor(2, [v1874_x_3.clone(), v1874_x_2.clone(), v1874_x_1.clone()], 0).finish();
        let v1877_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let x_1 = ctor(2, [v1877_x_3.clone(), v1877_x_2.clone(), v1877_x_1.clone()], 0).finish();
        let x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_7();
        ctor(1, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_41 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_41" = {
        let x_1 = s(" (");
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_45" = {
        let x_1 = nat(0);
        let v1884_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v1884_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_48 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_48" = {
        let x_1 = s(")");
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_5" = {
        let x_1 = s("andthen");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_51 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_51" = {
        let x_1 = s(" := ");
        ctor(5, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_7 "Lean.Parser.«command__Simproc__[_]_(_):=_»._closed_7" = {
        let x_1 = s("optional");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.simprocPattern", module = "Init.Simproc")] pub c_l_lean_parser_simprocpattern "Lean.Parser.simprocPattern" = {
        let v1926_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1925_x_1 = c_l_lean_parser_simprocpattern_closed_6();
        let v1923_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1922_x_1 = s("simproc_pattern% ");
        let v1923_x_2 = ctor(5, [v1922_x_1.clone()], 0).finish();
        let v1923_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1925_x_2 = ctor(2, [v1923_x_3.clone(), v1923_x_2.clone(), v1923_x_1.clone()], 0).finish();
        let v1925_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1926_x_2 = ctor(2, [v1925_x_3.clone(), v1925_x_2.clone(), v1925_x_1.clone()], 0).finish();
        let v1926_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1927_x_1 = ctor(2, [v1926_x_3.clone(), v1926_x_2.clone(), v1926_x_1.clone()], 0).finish();
        let v1927_x_2 = nat(1022);
        let v1920_x_1 = s("simprocPattern");
        let v1920_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1920_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1927_x_3 = f_l_lean_name_mkstr3(v1920_x_3.clone(), v1920_x_2.clone(), v1920_x_1.clone());
        ctor(3, [v1927_x_3.clone(), v1927_x_2.clone(), v1927_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_simprocpattern_closed_6 "Lean.Parser.simprocPattern._closed_6" = { let x_1 = s(" => "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.simprocPatternBuiltin", module = "Init.Simproc")] pub c_l_lean_parser_simprocpatternbuiltin "Lean.Parser.simprocPatternBuiltin" = {
        let v1934_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_28();
        let v1933_x_1 = c_l_lean_parser_simprocpattern_closed_6();
        let v1932_x_1 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_45();
        let v1931_x_1 = s("builtin_simproc_pattern% ");
        let v1932_x_2 = ctor(5, [v1931_x_1.clone()], 0).finish();
        let v1932_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1933_x_2 = ctor(2, [v1932_x_3.clone(), v1932_x_2.clone(), v1932_x_1.clone()], 0).finish();
        let v1933_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1934_x_2 = ctor(2, [v1933_x_3.clone(), v1933_x_2.clone(), v1933_x_1.clone()], 0).finish();
        let v1934_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_5();
        let v1935_x_1 = ctor(2, [v1934_x_3.clone(), v1934_x_2.clone(), v1934_x_1.clone()], 0).finish();
        let v1935_x_2 = nat(1022);
        let v1929_x_1 = s("simprocPatternBuiltin");
        let v1929_x_2 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_1();
        let v1929_x_3 = c_l_lean_parser_command_simproc_x5b_x5d_x28_x29_x3a_x3d_00_closed_0();
        let v1935_x_3 = f_l_lean_name_mkstr3(v1929_x_3.clone(), v1929_x_2.clone(), v1929_x_1.clone());
        ctor(3, [v1935_x_3.clone(), v1935_x_2.clone(), v1935_x_1.clone()], 0).finish()
    } }
}
