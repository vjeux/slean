//! The constants of Lean v4.36.0's `src/Lean/Parser/Types.lean` and `src/Lean/Parser/Basic.lean`
//! (Copyright Microsoft Corporation, Apache 2.0), built on the safe API from their definitions
//! (spec 002 FR16) instead of copied from the compiled originals' globals: the precedences, the
//! empty syntax stack, `epsilonInfo`, the token parsers without antiquotations, `skip`,
//! `pushNone`, `eoi`, `fieldIdx`, the antiquotation expression parsers and the `AndThen`,
//! `OrElse`, `Coe String` and `Inhabited ParserFn` instances. Each is built once, when the
//! module's initializer reaches it, as the original's global is.

use super::basic::*;
use super::types::push_syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;

/// A parser function (`ParserFn`, a closure of arity 2) running `f c s`.
fn parser_fn(f: fn(&ParserContext, ParserState) -> ParserState) -> Closure {
    Closure::from_fn(2, move |args| {
        let mut it = args.into_iter();
        let c = ParserContext::from_obj(it.next().expect("context"));
        let s = ParserState::from_obj(it.next().expect("state"));
        f(&c, s).into_obj()
    })
}

/// `id` (the default collectors of a `ParserInfo`).
fn id_fn() -> Obj {
    Closure::from_fn(1, |mut args| args.remove(0)).into_obj()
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
    Closure::from_fn(2, |mut args| args.remove(1)).into_obj()
}

/// `epsilonInfo`: `{ firstTokens := FirstTokens.epsilon }` (the identity collectors).
pub fn epsilon_info_def() -> ParserInfo {
    ParserInfo::mk(id_fn(), id_fn(), FirstTokens::epsilon())
}

/// `skip`: `{ fn := fun _ s => s, info := epsilonInfo }`.
pub fn skip() -> Parser {
    mk_parser(
        epsilon_info(),
        Closure::from_fn(2, |mut args| args.remove(1)),
    )
}

/// `pushNone`: `{ fn := fun _ s => s.pushSyntax mkNullNode }`.
pub fn push_none() -> Parser {
    parser_of(parser_fn(|_, s| {
        push_syntax(
            s,
            Syntax::node(SourceInfo::none(), null_kind(), LArray::new()),
        )
    }))
}

/// `rawIdentNoAntiquot`: `{ fn := rawIdentFn }` (`includeWhitespace := true`).
pub fn raw_ident_no_antiquot() -> Parser {
    parser_of(parser_fn(|c, s| raw_ident_fn(true, c, s)))
}

/// `identNoAntiquot`: `{ fn := identFn, info := mkAtomicInfo "ident" }`.
pub fn ident_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("ident"), parser_fn(ident_fn))
}
/// `numLitNoAntiquot`.
pub fn num_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("num"), parser_fn(num_lit_fn))
}
/// `hexnumNoAntiquot`.
pub fn hexnum_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("hexnum"), parser_fn(hexnum_fn))
}
/// `scientificLitNoAntiquot`.
pub fn scientific_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("scientific"), parser_fn(scientific_lit_fn))
}
/// `strLitNoAntiquot`.
pub fn str_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("str"), parser_fn(str_lit_fn))
}
/// `charLitNoAntiquot`.
pub fn char_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("char"), parser_fn(char_lit_fn))
}
/// `nameLitNoAntiquot`.
pub fn name_lit_no_antiquot() -> Parser {
    mk_parser(mk_atomic_info("name"), parser_fn(name_lit_fn))
}
/// `hygieneInfoNoAntiquot`: `{ fn := hygieneInfoFn, info := nodeInfo hygieneInfoKind epsilonInfo }`.
pub fn hygiene_info_no_antiquot() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("hygieneInfo"));
    mk_parser(
        node_info(&kind, &epsilon_info()),
        parser_fn(hygiene_info_fn),
    )
}

/// `eoi`: `{ fn := eoiFn }`.
pub fn eoi() -> Parser {
    parser_of(parser_fn(eoi_fn))
}

/// `fieldIdx`: `withAntiquot (mkAntiquot "fieldIdx" `fieldIdx) { fn := fieldIdxFn, info :=
/// mkAtomicInfo "fieldIdx" }`.
pub fn field_idx() -> Parser {
    let kind = Name::str(Name::anonymous(), LString::new("fieldIdx"));
    let antiquot = mk_antiquot(&LString::new("fieldIdx"), &kind, false, false);
    with_antiquot(
        &antiquot,
        &mk_parser(mk_atomic_info("fieldIdx"), parser_fn(field_idx_fn)),
    )
}

/// `checkNoImmediateColon`: fails on a `:` right after the previous token.
pub fn check_no_immediate_colon() -> Parser {
    parser_of(parser_fn(check_no_immediate_colon_fn))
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
    let ident = lean_calls::lean::parser::basic::IDENT_NO_ANTIQUOT
        .get()
        .clone();
    let nested = lean_calls::lean::parser::basic::ANTIQUOT_NESTED_EXPR
        .get()
        .clone();
    orelse(
        &ident,
        &orelse(&symbol_no_antiquot(&LString::new("_")), &nested),
    )
}

/// `instAndThenParser`: `andThen a b := andthen a (b ())`.
pub fn inst_and_then_parser() -> Obj {
    Closure::from_fn(2, |args| {
        let mut it = args.into_iter();
        let a = Parser::from_obj(it.next().expect("a"));
        let b = Closure::from_obj(it.next().expect("b"));
        let b = Parser::from_obj(b.apply1(Obj::boxed(0)));
        andthen(&a, &b).into_obj()
    })
    .into_obj()
}

/// `instOrElseParser`: `orElse a b := orelse a (b ())`.
pub fn inst_or_else_parser() -> Obj {
    Closure::from_fn(2, |args| {
        let mut it = args.into_iter();
        let a = Parser::from_obj(it.next().expect("a"));
        let b = Closure::from_obj(it.next().expect("b"));
        let b = Parser::from_obj(b.apply1(Obj::boxed(0)));
        orelse(&a, &b).into_obj()
    })
    .into_obj()
}

/// `instAndThenParserFn`: `andThen p1 p2 := andthenFn p1 (p2 ())`.
pub fn inst_and_then_parser_fn() -> Obj {
    Closure::from_fn(2, |args| {
        let mut it = args.into_iter();
        let p = Closure::from_obj(it.next().expect("p1"));
        let q = Closure::from_obj(Closure::from_obj(it.next().expect("p2")).apply1(Obj::boxed(0)));
        Closure::from_fn(2, move |args| {
            let mut it = args.into_iter();
            let c = ParserContext::from_obj(it.next().expect("context"));
            let s = ParserState::from_obj(it.next().expect("state"));
            andthen_fn(&p, &q, &c, s).into_obj()
        })
        .into_obj()
    })
    .into_obj()
}

/// `instOrElseParserFn`: `orElse p1 p2 := orelseFn p1 (p2 ())`.
pub fn inst_or_else_parser_fn() -> Obj {
    Closure::from_fn(2, |args| {
        let mut it = args.into_iter();
        let p = Closure::from_obj(it.next().expect("p1"));
        let q = Closure::from_obj(Closure::from_obj(it.next().expect("p2")).apply1(Obj::boxed(0)));
        Closure::from_fn(2, move |args| {
            let mut it = args.into_iter();
            let c = ParserContext::from_obj(it.next().expect("context"));
            let s = ParserState::from_obj(it.next().expect("state"));
            orelse_fn(&p, &q, &c, s).into_obj()
        })
        .into_obj()
    })
    .into_obj()
}

/// `instCoeStringParser`: `coe := symbol`.
pub fn inst_coe_string_parser() -> Obj {
    Closure::from_fn(1, |mut args| {
        let sym = LString::from_obj(args.remove(0));
        symbol(&sym).into_obj()
    })
    .into_obj()
}
