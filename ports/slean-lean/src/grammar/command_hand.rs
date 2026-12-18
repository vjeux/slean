//! Port of `Lean.Parser.Command.InternalSyntax.endLocalScopeSyntax` (Lean v4.36.0's
//! `src/Lean/Parser/Command.lean`, Copyright Microsoft Corporation, Apache 2.0) on lean-obj's
//! safe API.

use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, SourceInfo, SourceInfoApi as _, Syntax};
use lean_types::prelude::*;

/// `endLocalScopeSyntax depth`: `Unhygienic.run `(end_local_scope $(Syntax.mkNumLit (toString
/// depth)))`, whose reference is `missing` (so every info is `none`).
pub fn end_local_scope_syntax(depth: &Nat) -> Syntax {
    let kind = [
        "Lean",
        "Parser",
        "Command",
        "InternalSyntax",
        "end_local_scope",
    ]
    .iter()
    .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    let atom = Syntax::atom(SourceInfo::none(), LString::new("end_local_scope"));
    let digits = slean_init::core_data::init::data::repr::nat_repr_fast(depth.clone());
    // `TSyntax numLitKind` is its syntax at runtime
    let num = Syntax::from_obj(lean_obj::Value::into_obj(
        slean_init::core_data::init::meta::defs::syntax_mk_num_lit(digits, SourceInfo::none()),
    ));
    Syntax::node(SourceInfo::none(), kind, LArray::from_vec(vec![atom, num]))
}

/// Port entry of `endLocalScopeSyntax`.
#[lean_obj::lean_export("Lean.Parser.Command.InternalSyntax.endLocalScopeSyntax")]
pub fn end_local_scope_syntax_entry(depth: Nat) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(lean_obj::Value::into_obj(end_local_scope_syntax(
        &depth,
    )))
}

// Constants of `src/Lean/Parser/Term.lean` built from their definitions (spec 002 FR16).

/// `Term.identProjKind`: `` `Lean.Parser.Term.identProj ``.
#[lean_obj::lean_export("Lean.Parser.Term.identProjKind", module = "Lean.Parser.Term")]
pub fn ident_proj_kind() -> Name {
    ["Lean", "Parser", "Term", "identProj"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

lean_obj::import! {
    pap fn coe_lean_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Parser_Term_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean___lam__0___boxed" / 1;
    pap fn coe_lean_1_lam_pap() -> lean_obj::closure::Closure =
        "l_Lean_Parser_Term_instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil__lean__1___lam__0___boxed" / 1;
}

/// The identity coercion `coe stx := ⟨stx.raw⟩` of `matchAltExpr`/`matchExprAltExpr`, one closed
/// term for both instances, as Lean's closed-term cache shares it.
static COE_LEAN: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| lean_obj::Value::into_obj(coe_lean_lam_pap()));

/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean` (`matchAltExpr` to `matchAlt`).
#[lean_obj::lean_export(
    "Lean.Parser.Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean",
    module = "Lean.Parser.Term"
)]
pub fn inst_coe_tsyntax_lean() -> lean_obj::Obj {
    COE_LEAN.get().clone()
}
/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_1` (`bracketedBinderF` to
/// `bracketedBinder`: `coe s := ⟨s⟩`).
#[lean_obj::lean_export(
    "Lean.Parser.Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_1",
    module = "Lean.Parser.Term"
)]
pub fn inst_coe_tsyntax_lean_1() -> lean_obj::Obj {
    lean_obj::Value::into_obj(coe_lean_1_lam_pap())
}
/// `Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_2` (`matchExprAltExpr` to `matchExprAlt`).
#[lean_obj::lean_export(
    "Lean.Parser.Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_2",
    module = "Lean.Parser.Term"
)]
pub fn inst_coe_tsyntax_lean_2() -> lean_obj::Obj {
    COE_LEAN.get().clone()
}

/// The coercions' lambdas: the syntax itself.
#[lean_obj::lean_export(
    "Lean.Parser.Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean._lam_0",
    boxed
)]
pub fn coe_tsyntax_lam_0(stx: &lean_obj::Obj) -> lean_obj::Obj {
    stx.clone()
}
/// The `bracketedBinderF` coercion's lambda: the syntax itself (its own entry: one exported
/// function per declaration).
#[lean_obj::lean_export(
    "Lean.Parser.Term.instCoeTSyntaxConsSyntaxNodeKindMkStr4Nil_lean_1._lam_0",
    boxed
)]
pub fn coe_tsyntax_1_lam_0(stx: &lean_obj::Obj) -> lean_obj::Obj {
    stx.clone()
}

// The `scoped syntax` declarations' descriptions (spec 002 FR16): what `syntax (name := k) … : cat`
// elaborates to.

fn dotted(n: &str) -> Name {
    n.split('.')
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `Command.InternalSyntax.end_local_scope`: `scoped syntax (name := end_local_scope)
/// "end_local_scope" num : command` (`leadPrec`).
pub fn end_local_scope_descr() -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    ParserDescr::node(
        dotted("Lean.Parser.Command.InternalSyntax.end_local_scope"),
        lean_obj::Nat::from_u64(1022),
        ParserDescr::binary(
            dotted("andthen"),
            ParserDescr::symbol(LString::new("end_local_scope")),
            ParserDescr::r#const(dotted("num")),
        ),
    )
}

/// `Term.InternalSyntax.doSkip`: `scoped syntax (name := doSkip) "skip" : doElem` (`maxPrec`).
pub fn do_skip_descr() -> lean_types::init::prelude::ParserDescr {
    use lean_types::init::prelude::{ParserDescr, ParserDescrApi};
    ParserDescr::node(
        dotted("Lean.Parser.Term.InternalSyntax.doSkip"),
        lean_obj::Nat::from_u64(1024),
        ParserDescr::symbol(LString::new("skip")),
    )
}

/// `Lean.Parser.Term.dropParens` (src/Lean/Parser/Term.lean): `(($stx))` is `stx`, repeatedly (the
/// quotation pattern: a `Term.paren` node of three arguments).
#[lean_obj::lean_export("Lean.Parser.Term.dropParens")]
pub fn drop_parens(stx: Syntax) -> Syntax {
    use lean_types::init::prelude::SyntaxView;
    let paren = dotted("Lean.Parser.Term.paren");
    let mut s = stx;
    loop {
        let inner = match s.view() {
            SyntaxView::Node { args, .. }
                if args.len() == 3
                    && slean_init::core_data::init::prelude::syntax_is_of_kind(
                        s.clone(),
                        &paren,
                    ) =>
            {
                args.get(1).expect("three arguments").clone()
            }
            _ => return s,
        };
        s = inner;
    }
}

fn doc_comment_open_ws() -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn(1, |args| {
        lean_obj::Obj::boxed(
            doc_comment_open_entries::ws(args[0].unbox().unwrap_or(0) as u32) as usize,
        )
    })
}

fn doc_comment_open_fn(sym: LString, ws: lean_obj::closure::Closure) -> lean_obj::closure::Closure {
    {
        use lean_obj::Value as _;
        lean_obj::closure::Closure::from_fn_with(
            vec![sym.into_obj(), ws.into_obj()],
            2,
            |caps, args| {
                doc_comment_open_entries::run(
                    caps[0].clone(),
                    caps[1].clone(),
                    args[0].clone(),
                    args[1].clone(),
                )
            },
        )
    }
}

/// `Lean.Parser.Command.docCommentOpen sym` (src/Lean/Parser/Term.lean): the token `sym`, its
/// trailing whitespace cut back to the delimiter when a comment follows it on the same line.
#[lean_obj::lean_export("Lean.Parser.Command.docCommentOpen")]
pub fn doc_comment_open(sym: LString) -> lean_types::lean::parser::types::Parser {
    use lean_obj::Value as _;
    use lean_types::lean::parser::types::{Parser, ParserApi};
    let f = doc_comment_open_fn(sym.clone(), doc_comment_open_ws());
    Parser::mk(crate::parser::safe::basic::symbol_info(&sym), f.into_obj())
}

/// `docCommentOpen`'s lambdas: its `fn` and the whitespace test.
pub mod doc_comment_open_entries {
    use super::*;
    use crate::parser::safe::basic::{CharPred, is_whitespace, symbol_fn, take_while_fn};
    use crate::parser::safe::types::{
        has_error, input_substring, mk_empty_substring_at, pop_syntax, pos_usize, push_syntax,
        set_pos, stack_back, state_pos,
    };
    use lean_obj::{Obj, Value};
    use lean_types::init::prelude::{SourceInfoView, SyntaxView};
    use lean_types::lean::parser::types::{ParserContext, ParserState};

    /// `(·.isWhitespace)`.
    #[lean_obj::lean_export("Lean.Parser.Command.docCommentOpen._lam_0", boxed)]
    pub fn ws(ch: u32) -> u8 {
        is_whitespace(ch) as u8
    }

    /// `fn c s`.
    #[lean_obj::lean_export("Lean.Parser.Command.docCommentOpen._lam_1")]
    pub fn run(sym: Obj, _ws: Obj, c: Obj, s: Obj) -> Obj {
        let sym = LString::from_obj(sym);
        let c = ParserContext::from_obj(c);
        let s = ParserState::from_obj(s);
        let start = state_pos(&s);
        let s = symbol_fn(&sym, &c, s);
        if has_error(&s) {
            return s.into_obj();
        }
        let back = stack_back(s.stx_stack());
        let all_ws = match back.view() {
            SyntaxView::Atom { info, .. } => match info.view() {
                SourceInfoView::Original { trailing, .. } => {
                    let (b, e) = (
                        pos_usize(trailing.start_pos()),
                        pos_usize(trailing.stop_pos()),
                    );
                    trailing
                        .str()
                        .as_str()
                        .get(b..e)
                        .unwrap_or("")
                        .chars()
                        .all(|ch| is_whitespace(ch as u32))
                }
                _ => return s.into_obj(),
            },
            _ => return s.into_obj(),
        };
        if all_ws {
            return s.into_obj();
        }
        let stop = start + sym.as_str().len();
        let s = take_while_fn(CharPred::Rust(is_whitespace), &c, set_pos(s, stop));
        let ic = c.to_parser_context_core().to_input_context();
        let info = SourceInfo::original(
            mk_empty_substring_at(ic, start),
            crate::parser::safe::types::pos(start),
            input_substring(ic, stop, state_pos(&s)),
            crate::parser::safe::types::pos(stop),
        );
        push_syntax(pop_syntax(s), Syntax::atom(info, sym)).into_obj()
    }
}
