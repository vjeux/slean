//! The constants of Lean v4.36.0's `src/Lean/Parser/Types.lean`, `src/Lean/Parser/Basic.lean` and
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
pub fn max_prec() -> Nat {
    Nat::from_u64(1024)
}
/// `argPrec` (`eval_prec arg`).
pub fn arg_prec() -> Nat {
    Nat::from_u64(1023)
}
/// `leadPrec` (`eval_prec lead`).
pub fn lead_prec() -> Nat {
    Nat::from_u64(1022)
}
/// `minPrec` (`eval_prec min`).
pub fn min_prec() -> Nat {
    Nat::from_u64(10)
}

/// `SyntaxStack.empty`: `{ raw := #[], drop := 0 }`.
pub fn syntax_stack_empty() -> SyntaxStack {
    SyntaxStack::mk(LArray::new(), Nat::from_u64(0))
}

/// `instInhabitedParserFn`: `default := fun _ s => s`.
pub fn inst_inhabited_parser_fn() -> Obj {
    inst_inhabited_parser_fn_lam_pap().into_obj()
}

/// `epsilonInfo`: `{ firstTokens := FirstTokens.epsilon }` (the identity collectors).
pub fn epsilon_info_def() -> ParserInfo {
    ParserInfo::mk(
        epsilon_info_lam_0_pap().into_obj(),
        epsilon_info_lam_1_pap().into_obj(),
        FirstTokens::epsilon(),
    )
}

/// `skip`: `{ fn := fun _ s => s, info := epsilonInfo }`.
pub fn skip() -> Parser {
    mk_parser(epsilon_info(), skip_lam_pap())
}

/// `pushNone`: `{ fn := fun _ s => s.pushSyntax mkNullNode }`.
pub fn push_none() -> Parser {
    parser_of(push_none_lam_pap())
}

/// `rawIdentNoAntiquot`: `{ fn := rawIdentFn }` (`includeWhitespace := true`).
pub fn raw_ident_no_antiquot() -> Parser {
    parser_of(raw_ident_fn_pap(Obj::boxed(1)))
}

/// `identNoAntiquot`: `{ fn := identFn, info := mkAtomicInfo "ident" }`.
pub fn ident_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("ident"), ident_fn_pap())
}
/// `numLitNoAntiquot`.
pub fn num_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("num"), num_lit_fn_pap())
}
/// `hexnumNoAntiquot`.
pub fn hexnum_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("hexnum"), hexnum_fn_pap())
}
/// `scientificLitNoAntiquot`.
pub fn scientific_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("scientific"), scientific_lit_fn_pap())
}
/// `strLitNoAntiquot`.
pub fn str_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("str"), str_lit_fn_pap())
}
/// `charLitNoAntiquot`.
pub fn char_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("char"), char_lit_fn_pap())
}
/// `nameLitNoAntiquot`.
pub fn name_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("name"), name_lit_fn_pap())
}
/// `hygieneInfoNoAntiquot`: `{ fn := hygieneInfoFn, info := nodeInfo hygieneInfoKind epsilonInfo }`.
pub fn hygiene_info_no_antiquot() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("hygieneInfo"));
    mk_parser(node_info(&kind, &epsilon_info()), hygiene_info_fn_pap())
}

/// `eoi`: `{ fn := eoiFn }`.
pub fn eoi() -> Parser {
    parser_of(eoi_fn_pap())
}

/// `fieldIdx`: `withAntiquot (mkAntiquot "fieldIdx" `fieldIdx) { fn := fieldIdxFn, info :=
/// mkAtomicInfo "fieldIdx" }` (Parser/Basic.lean:2037). `mkAntiquot`'s defaults: `anonymous :=
/// true`, so `$(e)` is a `fieldIdx` antiquotation too and `Term.proj`'s `fieldIdx <|> rawIdent`
/// merges both into a `choice` node.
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
pub fn check_no_immediate_colon() -> Parser {
    parser_of(check_no_immediate_colon_lam_pap())
}

/// `antiquotNestedExpr`: `node `antiquotNestedExpr (symbolNoAntiquot "(" >> decQuotDepth
/// termParser >> symbolNoAntiquot ")")`.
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
pub fn inst_and_then_parser() -> Obj {
    inst_and_then_parser_lam_pap().into_obj()
}
/// `instOrElseParser`: `orElse a b := orelse a (b ())`.
pub fn inst_or_else_parser() -> Obj {
    inst_or_else_parser_lam_pap().into_obj()
}
/// `instAndThenParserFn`: `andThen p1 p2 := andthenFn p1 (p2 ())`.
pub fn inst_and_then_parser_fn() -> Obj {
    inst_and_then_parser_fn_lam_pap().into_obj()
}
/// `instOrElseParserFn`: `orElse p1 p2 := orelseFn p1 (p2 ())`.
pub fn inst_or_else_parser_fn() -> Obj {
    inst_or_else_parser_fn_lam_pap().into_obj()
}
/// `instCoeStringParser`: `coe := symbol`.
pub fn inst_coe_string_parser() -> Obj {
    symbol_pap().into_obj()
}

/// `instCoeParserParserAliasValue`: `coe := AliasValue.const`.
pub fn inst_coe_parser_alias_value() -> Obj {
    coe_const_lam_pap().into_obj()
}
/// `instCoeForallParserParserAliasValue`: `coe := AliasValue.unary`.
pub fn inst_coe_forall_parser_alias_value() -> Obj {
    coe_unary_lam_pap().into_obj()
}
/// `instCoeForallParserForallParserAliasValue`: `coe := AliasValue.binary`.
pub fn inst_coe_forall_forall_parser_alias_value() -> Obj {
    coe_binary_lam_pap().into_obj()
}

/// `Error.instToString`: `toString := Error.toString`.
pub fn error_inst_to_string() -> Obj {
    error_to_string_pap().into_obj()
}
/// `FirstTokens.instToString`: `toString := toStr`.
pub fn first_tokens_inst_to_string() -> Obj {
    first_tokens_to_str_pap().into_obj()
}
/// `instCoeParserContextInputContext`: `⟨(·.toInputContext)⟩`.
pub fn inst_coe_parser_context_input_context() -> Obj {
    coe_parser_context_input_context_lam_pap().into_obj()
}
/// `SyntaxStack.instHAppendArraySyntax`: `hAppend stack stxs := { stack with raw := stack.raw ++
/// stxs }`.
pub fn syntax_stack_inst_h_append() -> Obj {
    h_append_syntax_stack_lam_pap().into_obj()
}

/// The lambdas these constants' closures run (`Lean.Parser.<constant>._lam_N`), ported (an aux
/// declaration's parameters are untyped objects).
pub mod lam_entries {
    use super::*;

    /// `skip`'s `fun _ s => s`.
    pub fn skip_lam_0(_c: &Obj, s: &Obj) -> Obj {
        s.clone()
    }
    /// `instInhabitedParserFn`'s `fun _ s => s`.
    pub fn inst_inhabited_parser_fn_lam_0(_c: &Obj, s: &Obj) -> Obj {
        s.clone()
    }
    /// `pushNone`'s `fun _ s => s.pushSyntax mkNullNode`.
    pub fn push_none_lam_0(_c: &Obj, s: Obj) -> Obj {
        let s = ParserState::from_obj(s);
        push_syntax(
            s,
            Syntax::node(SourceInfo::none(), null_kind(), LArray::new()),
        )
        .into_obj()
    }
    /// `checkNoImmediateColon`'s parser function.
    pub fn check_no_immediate_colon_lam_0(c: &Obj, s: Obj) -> Obj {
        check_no_immediate_colon_fn(ParserContext::cast_ref(c), ParserState::from_obj(s)).into_obj()
    }
    /// `instAndThenParser`'s `fun a b => andthen a (b ())`.
    pub fn inst_and_then_parser_lam_0(a: Obj, b: Obj) -> Obj {
        let b = Parser::from_obj(Closure::from_obj(b).apply1(Obj::boxed(0)));
        andthen(&Parser::from_obj(a), &b).into_obj()
    }
    /// `instOrElseParser`'s `fun a b => orelse a (b ())`.
    pub fn inst_or_else_parser_lam_0(a: Obj, b: Obj) -> Obj {
        let b = Parser::from_obj(Closure::from_obj(b).apply1(Obj::boxed(0)));
        orelse(&Parser::from_obj(a), &b).into_obj()
    }
    /// `instAndThenParserFn`'s `fun p1 p2 => andthenFn p1 (p2 ())`, applied to `c s`.
    pub fn inst_and_then_parser_fn_lam_0(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
        let q = Closure::from_obj(Closure::from_obj(q).apply1(Obj::boxed(0)));
        let c = ParserContext::from_obj(c);
        andthen_fn(&Closure::from_obj(p), &q, &c, ParserState::from_obj(s)).into_obj()
    }
    /// `instOrElseParserFn`'s `fun p1 p2 => orelseFn p1 (p2 ())`, applied to `c s`.
    pub fn inst_or_else_parser_fn_lam_0(p: Obj, q: Obj, c: Obj, s: Obj) -> Obj {
        let q = Closure::from_obj(Closure::from_obj(q).apply1(Obj::boxed(0)));
        let c = ParserContext::from_obj(c);
        orelse_fn(&Closure::from_obj(p), &q, &c, ParserState::from_obj(s)).into_obj()
    }
    /// `epsilonInfo`'s first collector: `id`.
    pub fn epsilon_info_lam_0(x: &Obj) -> Obj {
        x.clone()
    }
    /// `epsilonInfo`'s second collector: `id`.
    pub fn epsilon_info_lam_1(x: &Obj) -> Obj {
        x.clone()
    }
    /// `instCoeParserParserAliasValue`'s `AliasValue.const`.
    pub fn coe_const_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::r#const(p).into_obj()
    }
    /// `instCoeForallParserParserAliasValue`'s `AliasValue.unary`.
    pub fn coe_unary_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::unary(p).into_obj()
    }
    /// `instCoeForallParserForallParserAliasValue`'s `AliasValue.binary`.
    pub fn coe_binary_lam_0(p: Obj) -> Obj {
        use lean_types::lean::parser::extension::{AliasValue, AliasValueApi};
        <AliasValue<Obj> as AliasValueApi<Obj>>::binary(p).into_obj()
    }
    /// `instCoeParserContextInputContext`'s `(·.toInputContext)`.
    pub fn coe_parser_context_input_context_lam_0(c: &Obj) -> Obj {
        use lean_types::lean::parser::types::{ParserContextApi as _, ParserContextCoreApi as _};
        ParserContext::cast_ref(c)
            .to_parser_context_core()
            .to_input_context()
            .clone()
            .into_obj()
    }
    /// `SyntaxStack.instHAppendArraySyntax`'s `{ stack with raw := stack.raw ++ stxs }`.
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
