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
        {
            lean_obj::import! {
                pap fn p() -> lean_obj::closure::Closure = "l_Lean_Parser_Command_commentBodyFn" / 2;
            }
            p()
        }
    }
}

fn s(x: &str) -> LString {
    LString::new(x)
}

/// `_private.Lean.Parser.Term.Basic.0.Lean.Parser.Term.binderDefaultM := binderDefault`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Term.Basic.0.Lean.Parser.Term.binderDefaultM",
    module = "Lean.Parser.Term.Basic"
)]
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
#[lean_obj::lean_export("Lean.Parser.Term.namedPattern", module = "Lean.Parser.Term")]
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
#[lean_obj::lean_export("Lean.Parser.Term.explicitUniv", module = "Lean.Parser.Term")]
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
#[lean_obj::lean_export(
    "_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWs",
    module = "Lean.Parser.Command"
)]
pub fn skip_until_ws() -> Parser {
    skip_until(paps::skip_until_lam_2().into_obj())
}

/// `_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWsOrDelim`: `skipUntil` until
/// whitespace or one of `()`, `:`, `{}`, `|`.
#[lean_obj::lean_export(
    "_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWsOrDelim",
    module = "Lean.Parser.Command"
)]
pub fn skip_until_ws_or_delim() -> Parser {
    skip_until(paps::skip_until_ws_or_delim_lam_0().into_obj())
}

/// `Lean.Parser.Command.declId`: `leading_parser ident >> optional (checkNoWsBefore "no space before
/// '.{'" >> ".{" >> sepBy1 (recover ident (skipUntil (fun c => c.isWhitespace || c ∈ [',', '}'])))
/// ", " >> "}")`.
#[lean_obj::lean_export("Lean.Parser.Command.declId", module = "Lean.Parser.Command")]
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
#[lean_obj::lean_export("Lean.Parser.Command.commentBody", module = "Lean.Parser.Term")]
pub fn command_comment_body() -> Parser {
    crate::parser::safe::entries::node(
        name(&["Lean", "Parser", "Command", "commentBody"]),
        Parser::mk(default_info(), paps::comment_body_fn().into_obj()),
    )
}

/// `Lean.Parser.Command.versoCommentBody`: `node `Lean.Parser.Command.versoCommentBody { info, fn :=
/// versoCommentBodyFn }`, where `info` is `Doc.Parser.documentInfo` collecting
/// `Doc.parseFailureKind` too (compiled Lean's lambda over documentInfo's collectKinds).
#[lean_obj::lean_export("Lean.Parser.Command.versoCommentBody", module = "Lean.Parser.Term")]
pub fn command_verso_comment_body() -> Parser {
    let doc = crate::lean_globals::lean::doc_string::parser::DOCUMENT_INFO
        .get()
        .clone();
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
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntil._lam_2",
        boxed
    )]
    pub fn skip_until_lam_2(c: u32) -> u8 {
        is_whitespace(c) as u8
    }

    /// `skipUntilWsOrDelim._lam_0`: `fun c => c.isWhitespace || c == '(' || c == ')' || c == ':'
    /// || c == '{' || c == '}' || c == '|'`.
    #[lean_obj::lean_export(
        "_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWsOrDelim._lam_0",
        boxed
    )]
    pub fn skip_until_ws_or_delim_lam_0(c: u32) -> u8 {
        (is_whitespace(c)
            || [b'(', b')', b':', b'{', b'}', b'|']
                .iter()
                .any(|&d| c == d as u32)) as u8
    }

    /// `declId._lam_0`: `fun c => c.isWhitespace || c ∈ [',', '}']`, the closure's `true` passed
    /// as `x`.
    #[lean_obj::lean_export("Lean.Parser.Command.declId._lam_0", boxed)]
    pub fn decl_id_lam_0(x: u8, c: u32) -> u8 {
        if is_whitespace(c) {
            x
        } else {
            (c == b',' as u32 || c == b'}' as u32) as u8
        }
    }

    /// `versoCommentBody._lam_0`: `(Doc.Parser.documentInfo.collectKinds · |>.insert
    /// Doc.parseFailureKind)`, `collectKinds` captured.
    #[lean_obj::lean_export("Lean.Parser.Command.versoCommentBody._lam_0")]
    pub fn verso_comment_body_lam_0(
        collect_kinds: lean_obj::Obj,
        x: lean_obj::Obj,
    ) -> lean_obj::Obj {
        use lean_obj::Value as _;
        let s = lean_obj::closure::Closure::from_obj(collect_kinds).apply1(x);
        let parse_failure = crate::lean_globals::lean::doc_string::syntax::PARSE_FAILURE_KIND
            .get()
            .clone();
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
#[lean_obj::lean_export("_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntil")]
pub fn skip_until(pred: Obj) -> Parser {
    let f = paps::andthen_fn(
        paps::take_until_fn(pred).into_obj(),
        paps::take_while_fn(paps::skip_until_lam_2().into_obj()).into_obj(),
    );
    crate::parser::safe::basic::parser_of(f)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent. With Lean.Parser.Do's, Term's and Command's and
/// Lean.PrettyPrinter.Delaborator.DeclWithSig's that grammar-gen's generated files cannot hold.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
        fn f_l_lean_parser_andthen(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_andthen";
        fn f_l_lean_parser_leadingnode(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_leadingNode";
        fn f_l_lean_parser_mkantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: u8, a3: u8) -> lean_obj::Obj = "l_Lean_Parser_mkAntiquot";
        fn f_l_lean_parser_termparser(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_termParser";
        fn f_l_lean_parser_withantiquot(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withAntiquot";
        fn f_l_lean_parser_withcache(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Parser_withCache";
    }
    lean_obj::global! {
        pub static G_L_LEAN_PARSER_COMMAND_DECLSIG: lean_obj::Obj = "l_Lean_Parser_Command_declSig";
        pub static G_L_LEAN_PARSER_MAXPREC: lean_obj::Obj = "l_Lean_Parser_maxPrec";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Term.InternalSyntax.doSkip", module = "Lean.Parser.Do")] pub c_l_lean_parser_term_internalsyntax_doskip "Lean.Parser.Term.InternalSyntax.doSkip" = {
        let v1493_x_1 = s("skip");
        let v1494_x_1 = ctor(5, [v1493_x_1.clone()], 0).finish();
        let v1494_x_2 = nat(1024);
        let v1491_x_1 = s("doSkip");
        let v1491_x_2 = s("InternalSyntax");
        let v1491_x_3 = s("Term");
        let v1491_x_4 = s("Parser");
        let v1491_x_5 = s("Lean");
        let v1494_x_3 = f_l_lean_name_mkstr5(v1491_x_5.clone(), v1491_x_4.clone(), v1491_x_3.clone(), v1491_x_2.clone(), v1491_x_1.clone());
        ctor(3, [v1494_x_3.clone(), v1494_x_2.clone(), v1494_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Term.doubleQuotedName.formatter._closed_3._boxed_const_1", module = "Lean.Parser.Term")] pub c_l_lean_parser_term_doublequotedname_formatter_closed_3_boxed_const_1 "Lean.Parser.Term.doubleQuotedName.formatter._closed_3._boxed_const_1" = {
        let x_1 = 96u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.declId._lam_0._closed_0._boxed_const_1", module = "Lean.Parser.Command")] pub c_l_lean_parser_command_declid_lam_0_closed_0_boxed_const_1 "Lean.Parser.Command.declId._lam_0._closed_0._boxed_const_1" = { let x_1 = 125u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.declId._lam_0._closed_1._boxed_const_1", module = "Lean.Parser.Command")] pub c_l_lean_parser_command_declid_lam_0_closed_1_boxed_const_1 "Lean.Parser.Command.declId._lam_0._closed_1._boxed_const_1" = { let x_1 = 44u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.InternalSyntax.end_local_scope", module = "Lean.Parser.Command")] pub c_l_lean_parser_command_internalsyntax_end_local_scope "Lean.Parser.Command.InternalSyntax.end_local_scope" = {
        let v1310_x_1 = s("num");
        let v1311_x_1 = f_l_lean_name_mkstr1(v1310_x_1.clone());
        let v1312_x_1 = ctor(0, [v1311_x_1.clone()], 0).finish();
        let v1308_x_1 = c_l_lean_parser_command_internalsyntax_end_local_scope_closed_1();
        let v1312_x_2 = ctor(5, [v1308_x_1.clone()], 0).finish();
        let v1307_x_1 = s("andthen");
        let v1312_x_3 = f_l_lean_name_mkstr1(v1307_x_1.clone());
        let v1304_x_1 = ctor(2, [v1312_x_3.clone(), v1312_x_2.clone(), v1312_x_1.clone()], 0).finish();
        let v1304_x_2 = nat(1022);
        let v1305_x_1 = c_l_lean_parser_command_internalsyntax_end_local_scope_closed_1();
        let v1305_x_2 = s("InternalSyntax");
        let v1305_x_3 = s("Command");
        let v1305_x_4 = s("Parser");
        let v1305_x_5 = s("Lean");
        let v1304_x_3 = f_l_lean_name_mkstr5(v1305_x_5.clone(), v1305_x_4.clone(), v1305_x_3.clone(), v1305_x_2.clone(), v1305_x_1.clone());
        ctor(3, [v1304_x_3.clone(), v1304_x_2.clone(), v1304_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_parser_command_internalsyntax_end_local_scope_closed_1 "Lean.Parser.Command.InternalSyntax.end_local_scope._closed_1" = { s("end_local_scope") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Parser.Command.InternalSyntax.without_check_deprecated", module = "Lean.Parser.Command")] pub c_l_lean_parser_command_internalsyntax_without_check_deprecated "Lean.Parser.Command.InternalSyntax.without_check_deprecated" = {
        // `scoped syntax (name := without_check_deprecated) "without_check_deprecated " command :
        // command` (Lean v4.37.0's Parser/Command.lean).
        let command = f_l_lean_name_mkstr1(s("command"));
        let cat = ctor(7, [command, nat(0)], 0).finish();
        let symbol = ctor(5, [s("without_check_deprecated ")], 0).finish();
        let andthen = f_l_lean_name_mkstr1(s("andthen"));
        let body = ctor(2, [andthen, symbol, cat], 0).finish();
        let kind = f_l_lean_name_mkstr5(s("Lean"), s("Parser"), s("Command"), s("InternalSyntax"), s("without_check_deprecated"));
        ctor(3, [kind, nat(1022), body], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.declSigWithId", module = "Lean.PrettyPrinter.Delaborator.DeclWithSig")] pub c_l_lean_prettyprinter_delaborator_declsigwithid "Lean.PrettyPrinter.Delaborator.declSigWithId" = {
        let v1626_x_1 = G_L_LEAN_PARSER_COMMAND_DECLSIG.get().clone();
        let v1625_x_1 = G_L_LEAN_PARSER_MAXPREC.get().clone();
        let v1626_x_2 = f_l_lean_parser_termparser(v1625_x_1.clone());
        let v1627_x_1 = f_l_lean_parser_andthen(v1626_x_2.clone(), v1626_x_1.clone());
        let v1627_x_2 = nat(1024);
        let v1627_x_3 = c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_4();
        let v1628_x_1 = f_l_lean_parser_leadingnode(v1627_x_3.clone(), v1627_x_2.clone(), v1627_x_1.clone());
        let v1624_x_1 = 0u8;
        let v1624_x_2 = 1u8;
        let v1624_x_3 = c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_4();
        let v1624_x_4 = c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_3();
        let v1628_x_2 = f_l_lean_parser_mkantiquot(v1624_x_4.clone(), v1624_x_3.clone(), v1624_x_2, v1624_x_1);
        let v1629_x_1 = f_l_lean_parser_withantiquot(v1628_x_2.clone(), v1628_x_1.clone());
        let v1629_x_2 = c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_4();
        f_l_lean_parser_withcache(v1629_x_2.clone(), v1629_x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_3 "Lean.PrettyPrinter.Delaborator.declSigWithId.formatter._closed_3" = { s("declSigWithId") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_4 "Lean.PrettyPrinter.Delaborator.declSigWithId.formatter._closed_4" = {
        let x_1 = c_l_lean_prettyprinter_delaborator_declsigwithid_formatter_closed_3();
        let x_2 = s("Delaborator");
        let x_3 = s("PrettyPrinter");
        let x_4 = s("Lean");
        f_l_lean_name_mkstr4(x_4.clone(), x_3.clone(), x_2.clone(), x_1.clone())
    } }
}
