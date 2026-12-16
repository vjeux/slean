//! Hand-written ports of the grammar constants `cargo xtask grammar-gen` does not generate (a
//! function value, a lambda or a structure literal in their definitions), from Lean v4.36.0's
//! `src/Lean/Parser/Term/Basic.lean`, `src/Lean/Parser/Term.lean` and `src/Lean/Parser/Command.lean`
//! (Copyright Microsoft Corporation, Apache 2.0). Each builds the parser compiled Lean's
//! initializer builds, with the same closures (`paps`).

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::lean::parser::types::{Parser, ParserApi, ParserInfo, ParserInfoApi};
use lean_types::prelude::*;

mod paps {
    lean_obj::import! {
        pub pap fn is_ident() -> lean_obj::closure::Closure = "l_Lean_Parser_Term_isIdent___boxed" / 1;
        pub pap fn is_ident_or_dot_ident_or_proj() -> lean_obj::closure::Closure = "l_Lean_Parser_Term_isIdentOrDotIdentOrProj___boxed" / 1;
        pub pap fn skip_until_lam_2() -> lean_obj::closure::Closure = "l___private_Lean_Parser_Command_0__Lean_Parser_Command_skipUntil___lam__2___boxed" / 1;
        pub pap fn skip_until_ws_or_delim_lam_0() -> lean_obj::closure::Closure = "l___private_Lean_Parser_Command_0__Lean_Parser_Command_skipUntilWsOrDelim___lam__0___boxed" / 1;
        pub pap fn decl_id_lam_0(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_Command_declId___lam__0___boxed" / 2;
        pub pap fn verso_comment_body_fn() -> lean_obj::closure::Closure = "l_Lean_Parser_Command_versoCommentBodyFn" / 2;
        pub pap fn verso_comment_body_lam_0(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_Command_versoCommentBody___lam__0" / 2;
        pub pap fn take_until_fn(pred: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_takeUntilFn___boxed" / 3;
        pub pap fn take_while_fn(pred: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_takeWhileFn___boxed" / 3;
        pub pap fn andthen_fn(p: lean_obj::Obj, q: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenFn" / 4;
    }

    pub fn comment_body_fn() -> lean_obj::closure::Closure {
        slean_version::if_else_ge_4_36!({
            {
                lean_obj::import! {
                    pap fn p() -> lean_obj::closure::Closure = "l_Lean_Parser_Command_commentBodyFn" / 2;
                }
                p()
            }
        } else {
            lean_obj::closure::Closure::from_fn(2, |args| {
                use lean_obj::Value as _;
                use lean_types::lean::parser::types::{ParserContext, ParserState};
                crate::parser::safe::term_comments::comment_body_fn(
                    ParserContext::cast_ref(&args[0]),
                    ParserState::from_obj(args[1].clone()),
                )
                .into_obj()
            })
        })
    }
}

fn s(x: &str) -> LString {
    LString::new(x)
}

/// `_private.Lean.Parser.Term.Basic.0.Lean.Parser.Term.binderDefaultM := binderDefault`.
pub fn binder_default_m() -> Parser {
    crate::grammar::term_basic::term_binder_default()
}

/// `x@e` or `x@h:e` matches the pattern `e` and binds its value to the identifier `x`.
/// If present, the identifier `h` is bound to a proof of `x = e`.
#[lean_obj::builtin_parser(
    "term",
    trailing,
    decl = "Lean.Parser.Term.namedPattern",
    lean_src = "Lean/Parser/Term.lean:804",
    doc,
    range = "804:23-807:56",
    selection = "804:27-804:39"
)]
pub fn term_named_pattern() -> Parser {
    let body = crate::parser::safe::entries::andthen(
        crate::parser::safe::entries::check_stack_top(
            paps::is_ident().into_obj(),
            s("expected preceding identifier"),
        ),
        crate::parser::safe::entries::andthen(
            crate::parser::safe::entries::check_no_ws_before(s("no space before '@'")),
            crate::parser::safe::entries::andthen(
                crate::parser::safe::entries::symbol(s("@")),
                crate::parser::safe::entries::andthen(
                    crate::grammar::extra::optional(crate::parser::safe::entries::atomic(
                        crate::parser::safe::entries::andthen(
                            crate::grammar::term::term_ident(),
                            crate::parser::safe::entries::symbol(s(":")),
                        ),
                    )),
                    crate::parser::safe::entries::term_parser(Nat::small(1024)),
                ),
            ),
        ),
    );
    crate::parser::safe::entries::trailing_node(
        name(&["Lean", "Parser", "Term", "namedPattern"]),
        Nat::small(1024),
        Nat::small(0),
        body,
    )
}

/// `x.{u, ...}` explicitly specifies the universes `u, ...` of the constant `x`.
#[lean_obj::builtin_parser(
    "term",
    trailing,
    decl = "Lean.Parser.Term.explicitUniv",
    lean_src = "Lean/Parser/Term.lean:798",
    doc,
    range = "798:23-801:32",
    selection = "798:27-798:39"
)]
pub fn term_explicit_univ() -> Parser {
    let body = crate::parser::safe::entries::andthen(
        crate::parser::safe::entries::check_stack_top(
            paps::is_ident_or_dot_ident_or_proj().into_obj(),
            s("expected preceding identifier"),
        ),
        crate::grammar::term::term_explicit_univ_suffix(),
    );
    crate::parser::safe::entries::trailing_node(
        name(&["Lean", "Parser", "Term", "explicitUniv"]),
        Nat::small(1024),
        Nat::small(0),
        body,
    )
}

/// `_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWs := skipUntil Char.isWhitespace`.
pub fn skip_until_ws() -> Parser {
    skip_until(paps::skip_until_lam_2().into_obj())
}

/// `_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWsOrDelim`: `skipUntil` until
/// whitespace or one of `()`, `:`, `{}`, `|`.
pub fn skip_until_ws_or_delim() -> Parser {
    skip_until(paps::skip_until_ws_or_delim_lam_0().into_obj())
}

/// `Lean.Parser.Command.declId`: `leading_parser ident >> optional (checkNoWsBefore "no space before
/// '.{'" >> ".{" >> sepBy1 (recover ident (skipUntil (fun c => c.isWhitespace || c ∈ [',', '}'])))
/// ", " >> "}")`.
pub fn command_decl_id() -> Parser {
    let k = name(&["Lean", "Parser", "Command", "declId"]);
    let ident = || {
        crate::lean_globals::lean::parser::extra::IDENT
            .get()
            .clone()
    };
    // the compiled closure's fixed argument is `true`, the value of `c.isWhitespace ||` (4.36's
    // `declId._lam_0` keeps `[',', '}']` as a closed term of its own)
    let recover_to = skip_until(paps::decl_id_lam_0(Obj::boxed(1)).into_obj());
    let univs = crate::parser::safe::entries::andthen(
        crate::parser::safe::entries::check_no_ws_before(s("no space before '.{'")),
        crate::parser::safe::entries::andthen(
            crate::parser::safe::entries::symbol(s(".{")),
            crate::parser::safe::entries::andthen(
                crate::parser::safe::entries::sep_by1(
                    crate::parser::safe::entries::recover(ident(), recover_to),
                    s(", "),
                    crate::parser::safe::entries::symbol(s(", ")),
                    false,
                ),
                crate::parser::safe::entries::symbol(s("}")),
            ),
        ),
    );
    let body =
        crate::parser::safe::entries::andthen(ident(), crate::grammar::extra::optional(univs));
    crate::parser::safe::entries::with_cache(
        k.clone(),
        crate::parser::safe::entries::with_antiquot(
            crate::parser::safe::entries::mk_antiquot(s("declId"), k.clone(), true, false),
            crate::parser::safe::entries::leading_node(k, Nat::small(1024), body),
        ),
    )
}

/// The default `ParserInfo` (`{}`): identity collectors and unknown first tokens, as epsilonInfo's
/// collectors.
fn default_info() -> ParserInfo {
    let eps = crate::lean_globals::lean::parser::basic::EPSILON_INFO.get();
    ParserInfo::mk(
        eps.collect_tokens().clone(),
        eps.collect_kinds().clone(),
        lean_types::lean::parser::types::FirstTokens::unknown(),
    )
}

/// `Lean.Parser.Command.commentBody`: `node `Lean.Parser.Command.commentBody { fn := commentBodyFn }`
/// on >= v4.36; in <= v4.35 (`Lean/Parser/Term.lean`), bare `{ fn := rawFn (finishCommentBlock true 1) true }`.
pub fn command_comment_body() -> Parser {
    slean_version::if_else_ge_4_36!({
        crate::parser::safe::entries::node(
            name(&["Lean", "Parser", "Command", "commentBody"]),
            Parser::mk(default_info(), paps::comment_body_fn().into_obj()),
        )
    } else {
        {
            let f = lean_obj::closure::Closure::from_fn(2, |args| {
                use lean_obj::Value as _;
                use lean_types::lean::parser::types::{ParserContext, ParserState};
                let inner = lean_obj::closure::Closure::from_fn(2, |ia| {
                    crate::parser::safe::basic::finish_comment_block(
                        true,
                        1,
                        ParserContext::cast_ref(&ia[0]),
                        ParserState::from_obj(ia[1].clone()),
                    )
                    .into_obj()
                });
                crate::parser::safe::basic::raw_fn(
                    &inner,
                    true,
                    ParserContext::cast_ref(&args[0]),
                    ParserState::from_obj(args[1].clone()),
                )
                .into_obj()
            });
            Parser::mk(default_info(), f.into_obj())
        }
    })
}

/// `Lean.Parser.Command.versoCommentBody`: `node `Lean.Parser.Command.versoCommentBody { info, fn :=
/// versoCommentBodyFn }`, where `info` is `Doc.Parser.documentInfo` collecting
/// `Doc.parseFailureKind` too (compiled Lean's lambda over documentInfo's collectKinds).
pub fn command_verso_comment_body() -> Parser {
    let doc = slean_version::if_else_ge_4_36!({
        crate::lean_globals::lean::doc_string::parser::DOCUMENT_INFO
            .get()
            .clone()
    } else {
        crate::parser::safe::doc_parser_rest::document_info()
    });
    let info = ParserInfo::mk(
        doc.collect_tokens().clone(),
        paps::verso_comment_body_lam_0(doc.collect_kinds().clone()).into_obj(),
        doc.first_tokens().clone(),
    );
    crate::parser::safe::entries::node(
        name(&["Lean", "Parser", "Command", "versoCommentBody"]),
        Parser::mk(info, paps::verso_comment_body_fn().into_obj()),
    )
}

/// Port entries of the lambdas Lean.Parser.Command's and Lean.Parser.Term's parsers close over
/// (src/Lean/Parser/Command.lean, src/Lean/Parser/Term.lean), so their closures are native.
pub mod aux_lams {
    /// `Char.isWhitespace`: space, tab, carriage return, line feed.
    fn is_whitespace(c: u32) -> bool {
        c == 32 || c == 9 || c == 13 || c == 10
    }

    /// `skipUntil._lam_2`: `Char.isWhitespace` (its `takeWhileFn`'s predicate).
    pub fn skip_until_lam_2(c: u32) -> u8 {
        is_whitespace(c) as u8
    }

    /// `skipUntilWsOrDelim._lam_0`: `fun c => c.isWhitespace || c == '(' || c == ')' || c == ':'
    /// || c == '{' || c == '}' || c == '|'`.
    pub fn skip_until_ws_or_delim_lam_0(c: u32) -> u8 {
        (is_whitespace(c)
            || [b'(', b')', b':', b'{', b'}', b'|']
                .iter()
                .any(|&d| c == d as u32)) as u8
    }

    /// `declId._lam_0`: `fun c => c.isWhitespace || c ∈ [',', '}']`, the closure's `true` passed
    /// as `x`.
    pub fn decl_id_lam_0(x: u8, c: u32) -> u8 {
        if is_whitespace(c) {
            x
        } else {
            (c == b',' as u32 || c == b'}' as u32) as u8
        }
    }

    /// `versoCommentBody._lam_0`: `(Doc.Parser.documentInfo.collectKinds · |>.insert
    /// Doc.parseFailureKind)`, `collectKinds` captured.
    pub fn verso_comment_body_lam_0(
        collect_kinds: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let s = lean_obj::closure::Closure::from_obj(collect_kinds).apply1(x);
        let parse_failure = slean_version::if_else_ge_4_36!({
            crate::lean_globals::lean::doc_string::syntax::PARSE_FAILURE_KIND
                .get()
                .clone()
        } else {
            crate::core::rt::names::name(&["Lean", "Doc", "parseFailure"])
        });
        crate::parser::safe::entries::syntax_node_kind_set_insert(
            lean_obj::Value::from_obj(s),
            parse_failure,
        )
        .into_obj()
    }
}

/// `_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntil pred` (src/Lean/Parser/Command.lean:28):
/// `andthenFn (takeUntilFn pred) (takeWhileFn Char.isWhitespace)` with the default info, as partial
/// applications of the exported functions (a parser stored in an environment extension is
/// compacted into .olean snapshots, where a native Rust closure cannot go).
pub fn skip_until(pred: Obj) -> Parser {
    let f = paps::andthen_fn(
        paps::take_until_fn(pred).into_obj(),
        paps::take_while_fn(paps::skip_until_lam_2().into_obj()).into_obj(),
    );
    crate::parser::safe::basic::parser_of(f)
}

slean_version::if_lt_4_36! {
    /// `<= v4.35` `Lean.Parser.Command.docComment.parenthesizer`: delegate to v4.35's compiled
    /// parenthesizer (bare-Atom `commentBody`, spec 036 FR4).
    pub fn command_doc_comment_parenthesizer_v435(
        m: &mut lean_types::monad::ParenthesizerM<'_>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        lean_obj::import! {
            fn f(
                m: &mut lean_types::monad::ParenthesizerM<'_>,
            ) -> Result<Obj, lean_types::lean::exception::Exception> =
                "slean_lean_l_Lean_Parser_Command_docComment_parenthesizer"(m..4);
        }
        f(m).map(drop)
    }

    /// `<= v4.35` `Lean.Parser.Command.docComment.formatter`: delegate to v4.35's compiled
    /// formatter (bare-Atom `commentBody`, spec 036 FR4).
    pub fn command_doc_comment_formatter_v435(
        m: &mut lean_types::monad::FormatterM<'_>,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        lean_obj::import! {
            fn f(
                m: &mut lean_types::monad::FormatterM<'_>,
            ) -> Result<Obj, lean_types::lean::exception::Exception> =
                "slean_lean_l_Lean_Parser_Command_docComment_formatter"(m..4);
        }
        f(m).map(drop)
    }

    /// `<= v4.35` `Lean.Parser.Command.contractDeclVal`: in v4.35 (`Lean/Parser/Command.lean:210`),
    /// `optional givenClause >> optional requiresClause >> optional ensuresClause >> withoutInfo declVal`
    /// (without v4.36's `throwsClause`, which does not exist in v4.35; spec 036 FR4).
    pub fn command_contract_decl_val_v435() -> Parser {
        crate::parser::safe::entries::with_cache(
            name(&["Lean", "Parser", "Command", "contractDeclVal"]),
            crate::parser::safe::entries::with_antiquot(
                crate::parser::safe::entries::mk_antiquot(
                    LString::new("contractDeclVal"),
                    name(&["Lean", "Parser", "Command", "contractDeclVal"]),
                    true,
                    false,
                ),
                crate::parser::safe::entries::leading_node(
                    name(&["Lean", "Parser", "Command", "contractDeclVal"]),
                    Nat::small(1024),
                    crate::parser::safe::entries::andthen(
                        crate::grammar::extra::optional(
                            lean_calls::lean::parser::command::GIVEN_CLAUSE // lean-calls: spec 036 FR4 (v4.35 contractDeclVal)
                                .get()
                                .clone(),
                        ),
                        crate::parser::safe::entries::andthen(
                            crate::grammar::extra::optional(
                                lean_calls::lean::parser::command::REQUIRES_CLAUSE // lean-calls: spec 036 FR4 (v4.35 contractDeclVal)
                                    .get()
                                    .clone(),
                            ),
                            crate::parser::safe::entries::andthen(
                                crate::grammar::extra::optional(
                                    lean_calls::lean::parser::command::ENSURES_CLAUSE // lean-calls: spec 036 FR4 (v4.35 contractDeclVal)
                                        .get()
                                        .clone(),
                                ),
                                crate::parser::safe::entries::without_info(
                                    lean_calls::lean::parser::command::DECL_VAL // lean-calls: spec 036 FR4 (v4.35 contractDeclVal)
                                        .get()
                                        .clone(),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
    }
}
