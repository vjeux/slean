//! The contents parsers of `{given}`, `{givenInstance}` and `{assert}` (Lean.Elab.DocString.Builtin:
//! `givenContents`, `givenInstanceContents`, `assertTermContents`), built from the parser
//! primitives as their compiled closed terms are: `p >> q` is `andthenFn p q`.

use lean_obj::{LString, LeanLazy, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::parser::types::{ParserApi as _, ParserContext, ParserState};

mod paps {
    lean_obj::import! {
        /// `whitespace`, as a `ParserFn`.
        pub pap fn whitespace() -> lean_obj::closure::Closure = "l_Lean_Parser_whitespace" / 2;
        /// `identFn`, as a `ParserFn`.
        pub pap fn ident_fn() -> lean_obj::closure::Closure = "l_Lean_Parser_identFn" / 2;
        /// `symbolFn sym`, as a `ParserFn`.
        pub pap fn symbol_fn(sym: lean_obj::LString) -> lean_obj::closure::Closure = "l_Lean_Parser_symbolFn" / 3;
        /// `p >> q` on `ParserFn`s.
        pub pap fn andthen_fn(p: lean_obj::Obj, q: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenFn" / 4;
        /// `optionalFn p`.
        pub pap fn optional_fn(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_optionalFn" / 3;
        /// `atomicFn p`.
        pub pap fn atomic_fn(p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_atomicFn" / 3;
        /// `nodeFn n p`.
        pub pap fn node_fn(n: lean_types::init::prelude::Name, p: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_nodeFn" / 4;
    }
}

fn null_kind() -> Name {
    Name::str(Name::anonymous(), LString::new("null"))
}

/// `termParser.fn`.
fn term_fn() -> Obj {
    crate::parser::safe::entries::term_parser(Nat::small(0))
        .r#fn()
        .clone()
}

/// `symbolFn s`.
fn sym(s: &str) -> Obj {
    paps::symbol_fn(LString::new(s)).into_obj()
}

fn then(p: Obj, q: Obj) -> Obj {
    paps::andthen_fn(p, q).into_obj()
}

/// `whitespace >> rest`, as compiled: `andthenFn whitespace rest c s`.
fn after_whitespace(rest: &Obj, c: ParserContext, s: ParserState) -> ParserState {
    crate::parser::safe::basic::andthen_fn(paps::whitespace(), lean_obj::retype(rest.clone()), c, s)
}

/// `sepBy1Fn false (nodeFn nullKind item) (symbolFn ",")`.
fn comma_items(item: Obj) -> Obj {
    sep_by1(paps::node_fn(null_kind(), item).into_obj())
}

mod sep_paps {
    lean_obj::import! {
        /// `sepBy1Fn allowTrailingSep p sep`.
        pub pap fn sep_by1_fn(allow_trailing_sep: bool, p: lean_obj::Obj, sep: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_sepBy1Fn___boxed" / 5;
    }
}

fn sep_by1_comma() -> Obj {
    sym(",")
}

fn sep_by1(p: Obj) -> Obj {
    sep_paps::sep_by1_fn(false, p, sep_by1_comma()).into_obj()
}

/// `sepBy1Fn false (nodeFn nullKind (identFn >> optionalFn (symbolFn ":=" >> termParser.fn) >>
/// optionalFn (symbolFn ":" >> termParser.fn))) (symbolFn ",")`.
static GIVEN_REST: LeanLazy<Obj> = LeanLazy::new(|| {
    let opt_val = paps::optional_fn(then(sym(":="), term_fn())).into_obj();
    let opt_ty = paps::optional_fn(then(sym(":"), term_fn())).into_obj();
    comma_items(then(paps::ident_fn().into_obj(), then(opt_val, opt_ty)))
});

/// `sepBy1Fn false (nodeFn nullKind (optionalFn (atomicFn (identFn >> symbolFn ":")) >>
/// termParser.fn)) (symbolFn ",")`.
static GIVEN_INSTANCE_REST: LeanLazy<Obj> = LeanLazy::new(|| {
    let name =
        paps::optional_fn(paps::atomic_fn(then(paps::ident_fn().into_obj(), sym(":"))).into_obj())
            .into_obj();
    comma_items(then(name, term_fn()))
});

/// `givenContents`: `whitespace >> sepBy1Fn false (nodeFn nullKind (identFn >> optionalFn
/// (symbolFn ":=" >> termParser.fn) >> optionalFn (symbolFn ":" >> termParser.fn))) (symbolFn
/// ",")`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.givenContents")]
pub fn given_contents(c: ParserContext, s: ParserState) -> ParserState {
    after_whitespace(GIVEN_REST.get(), c, s)
}

/// `givenInstanceContents`: `whitespace >> sepBy1Fn false (nodeFn nullKind (optionalFn (atomicFn
/// (identFn >> symbolFn ":")) >> termParser.fn)) (symbolFn ",")`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.givenInstanceContents")]
pub fn given_instance_contents(c: ParserContext, s: ParserState) -> ParserState {
    after_whitespace(GIVEN_INSTANCE_REST.get(), c, s)
}

/// `assertTermContents`: `whitespace >> termParser.fn`.
#[lean_obj::lean_export("_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.assertTermContents")]
pub fn assert_term_contents(c: ParserContext, s: ParserState) -> ParserState {
    crate::parser::safe::basic::andthen_fn(paps::whitespace(), lean_obj::retype(term_fn()), c, s)
}
