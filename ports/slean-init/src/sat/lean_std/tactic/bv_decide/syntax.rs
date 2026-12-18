//! Port of `Std.Tactic.BVDecide.Syntax` (`src/Std/Tactic/BVDecide/Syntax.lean`): the parser
//! descriptors of `bv_check`, `bv_decide`, `bv_decide?` and `bv_normalize` (`Lean.Parser.Tactic`)
//! and of the `bv_normalize` and `builtin_bv_normalize_proc` attributes, which its initializer
//! computes.

pub mod lean_consts {
    use crate::tactics::init::tactics::lean_consts::{
        c_l_lean_parser_tactic_optconfig, c_l_lean_parser_tactic_posconfigitem_closed_1,
        c_l_lean_parser_tactic_posconfigitem_closed_2,
        c_l_lean_parser_tactic_posconfigitem_closed_3,
        c_l_lean_parser_tactic_posconfigitem_closed_6, c_l_lean_parser_tactic_simppost,
        c_l_lean_parser_tactic_simppre,
    };
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }

    /// `ParserDescr.symbol tk` (a non-reserved symbol's descriptor, `includeIdent := false`).
    fn symbol(tk: &str) -> lean_obj::Obj {
        ctor(6, [s(tk)], 1).u8(0, 0u8).finish()
    }

    /// `ParserDescr.binary `andthen p q`.
    fn andthen(p: lean_obj::Obj, q: lean_obj::Obj) -> lean_obj::Obj {
        ctor(
            2,
            [c_l_lean_parser_tactic_posconfigitem_closed_6(), p, q],
            0,
        )
        .finish()
    }

    /// `ParserDescr.unary `optional p`.
    fn optional(p: lean_obj::Obj) -> lean_obj::Obj {
        ctor(1, [f_l_lean_name_mkstr1(s("optional")), p], 0).finish()
    }

    /// `ParserDescr.node (Lean.Parser.Tactic.<n>) 1022 body`: a `syntax (name := n) … : tactic`.
    fn tactic(n: &str, body: lean_obj::Obj) -> lean_obj::Obj {
        let kind = f_l_lean_name_mkstr4(
            c_l_lean_parser_tactic_posconfigitem_closed_1(),
            c_l_lean_parser_tactic_posconfigitem_closed_2(),
            c_l_lean_parser_tactic_posconfigitem_closed_3(),
            s(n),
        );
        ctor(3, [kind, nat(1022), body], 0).finish()
    }

    /// `ParserDescr.node (Lean.Parser.<n>) 1022 body`: a `syntax (name := n) … : attr`.
    fn attr(n: &str, body: lean_obj::Obj) -> lean_obj::Obj {
        let kind = f_l_lean_name_mkstr3(
            c_l_lean_parser_tactic_posconfigitem_closed_1(),
            c_l_lean_parser_tactic_posconfigitem_closed_2(),
            s(n),
        );
        ctor(3, [kind, nat(1022), body], 0).finish()
    }

    lean_obj::lean_const! { pub(crate) c_l_lean_parser_bv_normalize_closed_6 "Lean.Parser.bv_normalize._closed_6" = {
        // `(Tactic.simpPre <|> Tactic.simpPost)?`
        let pre_or_post = ctor(
            2,
            [f_l_lean_name_mkstr1(s("orelse")), c_l_lean_parser_tactic_simppre(), c_l_lean_parser_tactic_simppost()],
            0,
        )
        .finish();
        optional(pre_or_post)
    } }

    // `syntax (name := bvCheck) "bv_check " optConfig str : tactic`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvCheck", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_tactic_bvcheck "Lean.Parser.Tactic.bvCheck" = {
        let str_ = ctor(0, [f_l_lean_name_mkstr1(s("str"))], 0).finish();
        tactic("bvCheck", andthen(andthen(symbol("bv_check "), c_l_lean_parser_tactic_optconfig()), str_))
    } }

    // `syntax (name := bvDecide) "bv_decide" optConfig : tactic`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvDecide", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_tactic_bvdecide "Lean.Parser.Tactic.bvDecide" = {
        tactic("bvDecide", andthen(symbol("bv_decide"), c_l_lean_parser_tactic_optconfig()))
    } }

    // `syntax (name := bvTrace) "bv_decide?" optConfig : tactic`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvTrace", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_tactic_bvtrace "Lean.Parser.Tactic.bvTrace" = {
        tactic("bvTrace", andthen(symbol("bv_decide?"), c_l_lean_parser_tactic_optconfig()))
    } }

    // `syntax (name := bvNormalize) "bv_normalize" optConfig : tactic`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Tactic.bvNormalize", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_tactic_bvnormalize "Lean.Parser.Tactic.bvNormalize" = {
        tactic("bvNormalize", andthen(symbol("bv_normalize"), c_l_lean_parser_tactic_optconfig()))
    } }

    // `syntax (name := bv_normalize) "bv_normalize" (Tactic.simpPre <|> Tactic.simpPost)?
    //   unicode("← ", "<- ")? (ppSpace prio)? : attr`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.bv_normalize", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_bv_normalize "Lean.Parser.bv_normalize" = {
        let head = andthen(symbol("bv_normalize"), c_l_lean_parser_bv_normalize_closed_6());
        // `ParserDescr.unicodeSymbol "← " "<- " (preserveForPP := false)`
        let arrow = ctor(12, [s("← "), s("<- ")], 1).u8(0, 0u8).finish();
        let head = andthen(head, optional(arrow));
        let pp_space = ctor(0, [f_l_lean_name_mkstr1(s("ppSpace"))], 0).finish();
        // `ParserDescr.cat `prio 0`
        let prio = ctor(7, [f_l_lean_name_mkstr1(s("prio")), nat(0)], 0).finish();
        attr("bv_normalize", andthen(head, optional(andthen(pp_space, prio))))
    } }

    // `syntax (name := bvNormalizeProcBuiltinAttr) "builtin_bv_normalize_proc"
    //   (Tactic.simpPre <|> Tactic.simpPost)? : attr`
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.bvNormalizeProcBuiltinAttr", module = "Std.Tactic.BVDecide.Syntax")] pub c_l_lean_parser_bvnormalizeprocbuiltinattr "Lean.Parser.bvNormalizeProcBuiltinAttr" = {
        attr(
            "bvNormalizeProcBuiltinAttr",
            andthen(symbol("builtin_bv_normalize_proc"), c_l_lean_parser_bv_normalize_closed_6()),
        )
    } }
}
