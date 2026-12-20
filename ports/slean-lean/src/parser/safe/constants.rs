//! The constants of Lean v4.37.0's `src/Lean/Parser/Types.lean`, `src/Lean/Parser/Basic.lean` and
//! `src/Lean/Parser/Extension.lean` (Copyright Microsoft Corporation, Apache 2.0), built on the
//! safe API from their definitions (spec 002 FR16) instead of copied from the compiled originals'
//! globals: the precedences, the empty syntax stack, `epsilonInfo`, the token parsers without
//! antiquotations, `skip`, `pushNone`, `eoi`, `fieldIdx`, `checkNoImmediateColon`, the
//! antiquotation expression parsers and the `AndThen`, `OrElse`, `Coe String`, `Coe _
//! (AliasValue _)` and `Inhabited ParserFn` instances. Each is built once, when the module's
//! initializer reaches it, as the original's global is.
//!
//! The closures they hold are native (`import!` paps of exported functions, the ported lambdas of
//! `lam_entries` included), never Rust closures: parsers end up in the parser extension's tables,
//! which snapshots compact, and a Rust closure cannot be compacted.

use super::basic::*;
use super::types::push_syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

lean_obj::import! {
    pap fn ident_fn_pap() -> Closure = "l_Lean_Parser_identFn" / 2;
    pap fn num_lit_fn_pap() -> Closure = "l_Lean_Parser_numLitFn" / 2;
    pap fn hexnum_fn_pap() -> Closure = "l_Lean_Parser_hexnumFn" / 2;
    pap fn scientific_lit_fn_pap() -> Closure = "l_Lean_Parser_scientificLitFn" / 2;
    pap fn str_lit_fn_pap() -> Closure = "l_Lean_Parser_strLitFn" / 2;
    pap fn char_lit_fn_pap() -> Closure = "l_Lean_Parser_charLitFn" / 2;
    pap fn name_lit_fn_pap() -> Closure = "l_Lean_Parser_nameLitFn" / 2;
    pap fn hygiene_info_fn_pap() -> Closure = "l_Lean_Parser_hygieneInfoFn___boxed" / 2;
    pap fn eoi_fn_pap() -> Closure = "l_Lean_Parser_eoiFn___boxed" / 2;
    pap fn field_idx_fn_pap() -> Closure = "l_Lean_Parser_fieldIdxFn" / 2;
    pap fn raw_ident_fn_pap(include_whitespace: Obj) -> Closure = "l_Lean_Parser_rawIdentFn___boxed" / 3;
    pap fn symbol_pap() -> Closure = "l_Lean_Parser_symbol" / 1;
    pap fn skip_lam_pap() -> Closure = "l_Lean_Parser_skip___lam__0___boxed" / 2;
    pap fn push_none_lam_pap() -> Closure = "l_Lean_Parser_pushNone___lam__0___boxed" / 2;
    pap fn check_no_immediate_colon_lam_pap() -> Closure =
        "l_Lean_Parser_checkNoImmediateColon___lam__0___boxed" / 2;
    pap fn inst_inhabited_parser_fn_lam_pap() -> Closure =
        "l_Lean_Parser_instInhabitedParserFn___lam__0___boxed" / 2;
    pap fn inst_and_then_parser_lam_pap() -> Closure = "l_Lean_Parser_instAndThenParser___lam__0" / 2;
    pap fn inst_or_else_parser_lam_pap() -> Closure = "l_Lean_Parser_instOrElseParser___lam__0" / 2;
    pap fn inst_and_then_parser_fn_lam_pap() -> Closure = "l_Lean_Parser_instAndThenParserFn___lam__0" / 4;
    pap fn inst_or_else_parser_fn_lam_pap() -> Closure = "l_Lean_Parser_instOrElseParserFn___lam__0" / 4;
    pap fn epsilon_info_lam_0_pap() -> Closure = "l_Lean_Parser_epsilonInfo___lam__0___boxed" / 1;
    pap fn epsilon_info_lam_1_pap() -> Closure = "l_Lean_Parser_epsilonInfo___lam__1___boxed" / 1;
    pap fn coe_const_lam_pap() -> Closure = "l_Lean_Parser_instCoeParserParserAliasValue___lam__0" / 1;
    pap fn coe_unary_lam_pap() -> Closure = "l_Lean_Parser_instCoeForallParserParserAliasValue___lam__0" / 1;
    pap fn coe_binary_lam_pap() -> Closure =
        "l_Lean_Parser_instCoeForallParserForallParserAliasValue___lam__0" / 1;
    pap fn error_to_string_pap() -> Closure = "l_Lean_Parser_Error_toString" / 1;
    pap fn first_tokens_to_str_pap() -> Closure = "l_Lean_Parser_FirstTokens_toStr___boxed" / 1;
    pap fn coe_parser_context_input_context_lam_pap() -> Closure =
        "l_Lean_Parser_instCoeParserContextInputContext___lam__0___boxed" / 1;
    pap fn h_append_syntax_stack_lam_pap() -> Closure =
        "l_Lean_Parser_SyntaxStack_instHAppendArraySyntax___lam__0___boxed" / 2;
}

/// `maxPrec` (`eval_prec max`).
#[lean_obj::lean_export("Lean.Parser.maxPrec", module = "Lean.Parser.Types")]
pub fn max_prec() -> Nat {
    Nat::from_u64(1024)
}
/// `argPrec` (`eval_prec arg`).
#[lean_obj::lean_export("Lean.Parser.argPrec", module = "Lean.Parser.Types")]
pub fn arg_prec() -> Nat {
    Nat::from_u64(1023)
}
/// `leadPrec` (`eval_prec lead`).
#[lean_obj::lean_export("Lean.Parser.leadPrec", module = "Lean.Parser.Types")]
pub fn lead_prec() -> Nat {
    Nat::from_u64(1022)
}
/// `minPrec` (`eval_prec min`).
#[lean_obj::lean_export("Lean.Parser.minPrec", module = "Lean.Parser.Types")]
pub fn min_prec() -> Nat {
    Nat::from_u64(10)
}

/// `SyntaxStack.empty`: `{ raw := #[], drop := 0 }`.
#[lean_obj::lean_export("Lean.Parser.SyntaxStack.empty", module = "Lean.Parser.Types")]
pub fn syntax_stack_empty() -> SyntaxStack {
    SyntaxStack::mk(LArray::new(), Nat::from_u64(0))
}

/// `instInhabitedParserFn`: `default := fun _ s => s`.
#[lean_obj::lean_export("Lean.Parser.instInhabitedParserFn", module = "Lean.Parser.Types")]
pub fn inst_inhabited_parser_fn() -> Obj {
    inst_inhabited_parser_fn_lam_pap().into_obj()
}

/// `epsilonInfo`: `{ firstTokens := FirstTokens.epsilon }` (the identity collectors).
#[lean_obj::lean_export("Lean.Parser.epsilonInfo", module = "Lean.Parser.Basic")]
pub fn epsilon_info_def() -> ParserInfo {
    ParserInfo::mk(
        epsilon_info_lam_0_pap().into_obj(),
        epsilon_info_lam_1_pap().into_obj(),
        FirstTokens::epsilon(),
    )
}

/// `skip`: `{ fn := fun _ s => s, info := epsilonInfo }`.
#[lean_obj::lean_export("Lean.Parser.skip", module = "Lean.Parser.Basic")]
pub fn skip() -> Parser {
    mk_parser(epsilon_info(), skip_lam_pap())
}

/// `pushNone`: `{ fn := fun _ s => s.pushSyntax mkNullNode }`.
#[lean_obj::lean_export("Lean.Parser.pushNone", module = "Lean.Parser.Basic")]
pub fn push_none() -> Parser {
    parser_of(push_none_lam_pap())
}

/// `rawIdentNoAntiquot`: `{ fn := rawIdentFn }` (`includeWhitespace := true`).
#[lean_obj::lean_export("Lean.Parser.rawIdentNoAntiquot", module = "Lean.Parser.Basic")]
pub fn raw_ident_no_antiquot() -> Parser {
    parser_of(raw_ident_fn_pap(Obj::boxed(1)))
}

/// `identNoAntiquot`: `{ fn := identFn, info := mkAtomicInfo "ident" }`.
#[lean_obj::lean_export("Lean.Parser.identNoAntiquot", module = "Lean.Parser.Basic")]
pub fn ident_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("ident"), ident_fn_pap())
}
/// `numLitNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.numLitNoAntiquot", module = "Lean.Parser.Basic")]
pub fn num_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("num"), num_lit_fn_pap())
}
/// `hexnumNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.hexnumNoAntiquot", module = "Lean.Parser.Basic")]
pub fn hexnum_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("hexnum"), hexnum_fn_pap())
}
/// `scientificLitNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.scientificLitNoAntiquot", module = "Lean.Parser.Basic")]
pub fn scientific_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("scientific"), scientific_lit_fn_pap())
}
/// `strLitNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.strLitNoAntiquot", module = "Lean.Parser.Basic")]
pub fn str_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("str"), str_lit_fn_pap())
}
/// `charLitNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.charLitNoAntiquot", module = "Lean.Parser.Basic")]
pub fn char_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("char"), char_lit_fn_pap())
}
/// `nameLitNoAntiquot`.
#[lean_obj::lean_export("Lean.Parser.nameLitNoAntiquot", module = "Lean.Parser.Basic")]
pub fn name_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("name"), name_lit_fn_pap())
}
/// `hygieneInfoNoAntiquot`: `{ fn := hygieneInfoFn, info := nodeInfo hygieneInfoKind epsilonInfo }`.
#[lean_obj::lean_export("Lean.Parser.hygieneInfoNoAntiquot", module = "Lean.Parser.Basic")]
pub fn hygiene_info_no_antiquot() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("hygieneInfo"));
    mk_parser(node_info(&kind, &epsilon_info()), hygiene_info_fn_pap())
}

/// `eoi`: `{ fn := eoiFn }`.
#[lean_obj::lean_export("Lean.Parser.eoi", module = "Lean.Parser.Basic")]
pub fn eoi() -> Parser {
    parser_of(eoi_fn_pap())
}

/// `fieldIdx`: `withAntiquot (mkAntiquot "fieldIdx" `fieldIdx) { fn := fieldIdxFn, info :=
/// mkAtomicInfo "fieldIdx" }` (Parser/Basic.lean:2037). `mkAntiquot`'s defaults: `anonymous :=
/// true`, so `$(e)` is a `fieldIdx` antiquotation too and `Term.proj`'s `fieldIdx <|> rawIdent`
/// merges both into a `choice` node.
#[lean_obj::lean_export("Lean.Parser.fieldIdx", module = "Lean.Parser.Basic")]
pub fn field_idx() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("fieldIdx"));
    let antiquot = mk_antiquot(&LString::new("fieldIdx"), &kind, true, false);
    with_antiquot(
        &antiquot,
        &mk_parser(mk_atomic_info("fieldIdx"), field_idx_fn_pap()),
    )
}

/// Fail if previous token is immediately followed by ':'.
#[lean_obj::builtin_doc(
    decl = "Lean.Parser.checkNoImmediateColon",
    lean_src = "Lean/Parser/Basic.lean:1787",
    doc
)]
#[lean_obj::lean_export("Lean.Parser.checkNoImmediateColon", module = "Lean.Parser.Basic")]
pub fn check_no_immediate_colon() -> Parser {
    parser_of(check_no_immediate_colon_lam_pap())
}

/// `antiquotNestedExpr`: `node `antiquotNestedExpr (symbolNoAntiquot "(" >> decQuotDepth
/// termParser >> symbolNoAntiquot ")")`.
#[lean_obj::lean_export("Lean.Parser.antiquotNestedExpr", module = "Lean.Parser.Basic")]
pub fn antiquot_nested_expr() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("antiquotNestedExpr"));
    let inner = andthen(
        &symbol_no_antiquot(&LString::new("(")),
        &andthen(
            &dec_quot_depth(term_parser(Nat::from_u64(0))),
            &symbol_no_antiquot(&LString::new(")")),
        ),
    );
    node(&kind, &inner)
}

/// `antiquotExpr`: `identNoAntiquot <|> symbolNoAntiquot "_" <|> antiquotNestedExpr` (the
/// globals, as the original reads them).
#[lean_obj::lean_export("Lean.Parser.antiquotExpr", module = "Lean.Parser.Basic")]
pub fn antiquot_expr() -> Parser {
    let ident = crate::lean_globals::lean::parser::basic::IDENT_NO_ANTIQUOT
        .get()
        .clone();
    let nested = crate::lean_globals::lean::parser::basic::ANTIQUOT_NESTED_EXPR
        .get()
        .clone();
    orelse(
        &ident,
        &orelse(&symbol_no_antiquot(&LString::new("_")), &nested),
    )
}

/// `instAndThenParser`: `andThen a b := andthen a (b ())`.
#[lean_obj::lean_export("Lean.Parser.instAndThenParser", module = "Lean.Parser.Basic")]
pub fn inst_and_then_parser() -> Obj {
    inst_and_then_parser_lam_pap().into_obj()
}
/// `instOrElseParser`: `orElse a b := orelse a (b ())`.
#[lean_obj::lean_export("Lean.Parser.instOrElseParser", module = "Lean.Parser.Basic")]
pub fn inst_or_else_parser() -> Obj {
    inst_or_else_parser_lam_pap().into_obj()
}
/// `instAndThenParserFn`: `andThen p1 p2 := andthenFn p1 (p2 ())`.
#[lean_obj::lean_export("Lean.Parser.instAndThenParserFn", module = "Lean.Parser.Basic")]
pub fn inst_and_then_parser_fn() -> Obj {
    inst_and_then_parser_fn_lam_pap().into_obj()
}
/// `instOrElseParserFn`: `orElse p1 p2 := orelseFn p1 (p2 ())`.
#[lean_obj::lean_export("Lean.Parser.instOrElseParserFn", module = "Lean.Parser.Basic")]
pub fn inst_or_else_parser_fn() -> Obj {
    inst_or_else_parser_fn_lam_pap().into_obj()
}
/// `instCoeStringParser`: `coe := symbol`.
#[lean_obj::lean_export("Lean.Parser.instCoeStringParser", module = "Lean.Parser.Basic")]
pub fn inst_coe_string_parser() -> Obj {
    symbol_pap().into_obj()
}

/// `instCoeParserParserAliasValue`: `coe := AliasValue.const`.
#[lean_obj::lean_export(
    "Lean.Parser.instCoeParserParserAliasValue",
    module = "Lean.Parser.Extension"
)]
pub fn inst_coe_parser_alias_value() -> Obj {
    coe_const_lam_pap().into_obj()
}
/// `instCoeForallParserParserAliasValue`: `coe := AliasValue.unary`.
#[lean_obj::lean_export(
    "Lean.Parser.instCoeForallParserParserAliasValue",
    module = "Lean.Parser.Extension"
)]
pub fn inst_coe_forall_parser_alias_value() -> Obj {
    coe_unary_lam_pap().into_obj()
}
/// `instCoeForallParserForallParserAliasValue`: `coe := AliasValue.binary`.
#[lean_obj::lean_export(
    "Lean.Parser.instCoeForallParserForallParserAliasValue",
    module = "Lean.Parser.Extension"
)]
pub fn inst_coe_forall_forall_parser_alias_value() -> Obj {
    coe_binary_lam_pap().into_obj()
}

/// `Error.instToString`: `toString := Error.toString`.
#[lean_obj::lean_export("Lean.Parser.Error.instToString", module = "Lean.Parser.Types")]
pub fn error_inst_to_string() -> Obj {
    error_to_string_pap().into_obj()
}
/// `FirstTokens.instToString`: `toString := toStr`.
#[lean_obj::lean_export("Lean.Parser.FirstTokens.instToString", module = "Lean.Parser.Types")]
pub fn first_tokens_inst_to_string() -> Obj {
    first_tokens_to_str_pap().into_obj()
}
/// `instCoeParserContextInputContext`: `⟨(·.toInputContext)⟩`.
#[lean_obj::lean_export(
    "Lean.Parser.instCoeParserContextInputContext",
    module = "Lean.Parser.Types"
)]
pub fn inst_coe_parser_context_input_context() -> Obj {
    coe_parser_context_input_context_lam_pap().into_obj()
}
/// `SyntaxStack.instHAppendArraySyntax`: `hAppend stack stxs := { stack with raw := stack.raw ++
/// stxs }`.
#[lean_obj::lean_export(
    "Lean.Parser.SyntaxStack.instHAppendArraySyntax",
    module = "Lean.Parser.Types"
)]
pub fn syntax_stack_inst_h_append() -> Obj {
    h_append_syntax_stack_lam_pap().into_obj()
}

/// The lambdas these constants' closures run (`Lean.Parser.<constant>._lam_N`), ported (an aux
/// declaration's parameters are untyped objects).
pub mod lam_entries {
    use super::*;

    /// `skip`'s `fun _ s => s`.
    #[lean_obj::lean_export("Lean.Parser.skip._lam_0", boxed)]
    pub fn skip_lam_0(_c: &Obj, s: &Obj) -> Obj {
        s.clone()
    }
    /// `instInhabitedParserFn`'s `fun _ s => s`.
    #[lean_obj::lean_export("Lean.Parser.instInhabitedParserFn._lam_0", boxed)]
    pub fn inst_inhabited_parser_fn_lam_0(_c: &Obj, s: &Obj) -> Obj {
        s.clone()
    }
    /// `pushNone`'s `fun _ s => s.pushSyntax mkNullNode`.
    #[lean_obj::lean_export("Lean.Parser.pushNone._lam_0", boxed)]
    pub fn push_none_lam_0(_c: &Obj, s: Obj) -> Obj {
        let s = ParserState::from_obj(s);
        push_syntax(
            s,
            Syntax::node(SourceInfo::none(), null_kind(), LArray::new()),
        )
        .into_obj()
    }
    /// `checkNoImmediateColon`'s parser function.
    #[lean_obj::lean_export("Lean.Parser.checkNoImmediateColon._lam_0", boxed)]
    pub fn check_no_immediate_colon_lam_0(c: &Obj, s: Obj) -> Obj {
        check_no_immediate_colon_fn(ParserContext::cast_ref(c), ParserState::from_obj(s)).into_obj()
    }
    /// `instAndThenParser`'s `fun a b => andthen a (b ())`.
    #[lean_obj::lean_export("Lean.Parser.instAndThenParser._lam_0")]
    pub fn inst_and_then_parser_lam_0(a: Obj, b: Obj) -> Obj {
        let b = Parser::from_obj(Closure::from_obj(b).apply1(Obj::boxed(0)));
        andthen(&Parser::from_obj(a), &b).into_obj()
    }
    /// `instOrElseParser`'s `fun a b => orelse a (b ())`.
    #[lean_obj::lean_export("Lean.Parser.instOrElseParser._lam_0")]
    pub fn inst_or_else_parser_lam_0(a: Obj, b: Obj) -> Obj {
        let b = Parser::from_obj(Closure::from_obj(b).apply1(Obj::boxed(0)));
        orelse(&Parser::from_obj(a), &b).into_obj()
    }
    /// `instAndThenParserFn`'s `fun p1 p2 => andthenFn p1 (p2 ())`, applied to `c s`.
    #[lean_obj::lean_export("Lean.Parser.instAndThenParserFn._lam_0")]
    pub fn inst_and_then_parser_fn_lam_0(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
        let q = Closure::from_obj(Closure::from_obj(q).apply1(Obj::boxed(0)));
        let c = ParserContext::from_obj(c);
        andthen_fn(&Closure::from_obj(p), &q, &c, ParserState::from_obj(s)).into_obj()
    }
    /// `instOrElseParserFn`'s `fun p1 p2 => orelseFn p1 (p2 ())`, applied to `c s`.
    #[lean_obj::lean_export("Lean.Parser.instOrElseParserFn._lam_0")]
    pub fn inst_or_else_parser_fn_lam_0(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
        let q = Closure::from_obj(Closure::from_obj(q).apply1(Obj::boxed(0)));
        let c = ParserContext::from_obj(c);
        orelse_fn(&Closure::from_obj(p), &q, &c, ParserState::from_obj(s)).into_obj()
    }
    /// `epsilonInfo`'s first collector: `id`.
    #[lean_obj::lean_export("Lean.Parser.epsilonInfo._lam_0", boxed)]
    pub fn epsilon_info_lam_0(x: &Obj) -> Obj {
        x.clone()
    }
    /// `epsilonInfo`'s second collector: `id`.
    #[lean_obj::lean_export("Lean.Parser.epsilonInfo._lam_1", boxed)]
    pub fn epsilon_info_lam_1(x: &Obj) -> Obj {
        x.clone()
    }
    /// `instCoeParserParserAliasValue`'s `AliasValue.const`.
    #[lean_obj::lean_export("Lean.Parser.instCoeParserParserAliasValue._lam_0")]
    pub fn coe_const_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::r#const(p).into_obj()
    }
    /// `instCoeForallParserParserAliasValue`'s `AliasValue.unary`.
    #[lean_obj::lean_export("Lean.Parser.instCoeForallParserParserAliasValue._lam_0")]
    pub fn coe_unary_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::unary(p).into_obj()
    }
    /// `instCoeForallParserForallParserAliasValue`'s `AliasValue.binary`.
    #[lean_obj::lean_export("Lean.Parser.instCoeForallParserForallParserAliasValue._lam_0")]
    pub fn coe_binary_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::binary(p).into_obj()
    }
    /// `instCoeParserContextInputContext`'s `(·.toInputContext)`.
    #[lean_obj::lean_export("Lean.Parser.instCoeParserContextInputContext._lam_0", boxed)]
    pub fn coe_parser_context_input_context_lam_0(c: &Obj) -> Obj {
        use lean_types::lean::parser::types::{ParserContextApi as _, ParserContextCoreApi as _};
        ParserContext::cast_ref(c)
            .to_parser_context_core()
            .to_input_context()
            .clone()
            .into_obj()
    }
    /// `SyntaxStack.instHAppendArraySyntax`'s `{ stack with raw := stack.raw ++ stxs }`.
    #[lean_obj::lean_export("Lean.Parser.SyntaxStack.instHAppendArraySyntax._lam_0", boxed)]
    pub fn h_append_syntax_stack_lam_0(stack: Obj, stxs: &Obj) -> Obj {
        use lean_types::lean::parser::types::SyntaxStackApi as _;
        let st = SyntaxStack::from_obj(stack);
        let raw: Vec<Syntax> = st
            .raw()
            .iter()
            .cloned()
            .chain(LArray::<Syntax>::cast_ref(stxs).iter().cloned())
            .collect();
        st.with_raw(LArray::from_vec(raw)).into_obj()
    }
}
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_parser_mkatomicinfo(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_mkAtomicInfo";
        pap fn p_l_lean_parser_bytestrlitfn_0() -> lean_obj::closure::Closure = "l_Lean_Parser_byteStrLitFn" / 2;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_bytestrlitfnaux_closed_2 "Lean.Parser.byteStrLitFnAux._closed_2" = {
        let x_1 = s("byteStr");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.byteStrLitNoAntiquot", module = "Lean.Parser.Basic")] pub c_l_lean_parser_bytestrlitnoantiquot "Lean.Parser.byteStrLitNoAntiquot" = {
        let x_1 = c_l_lean_parser_bytestrlitnoantiquot_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_bytestrlitnoantiquot_closed_0 "Lean.Parser.byteStrLitNoAntiquot._closed_0" = {
        let x_1 = c_l_lean_parser_bytestrlitfnaux_closed_2();
        let x_2 = f_l_lean_parser_mkatomicinfo(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_bytestrlitnoantiquot_closed_1 "Lean.Parser.byteStrLitNoAntiquot._closed_1" = {
        let x_1 = obj(p_l_lean_parser_bytestrlitfn_0());
        let x_2 = c_l_lean_parser_bytestrlitnoantiquot_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
