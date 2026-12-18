//! Port of Lean v4.35.0's `src/Lean/DocString/Syntax.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! the Verso document grammar as syntax categories and `syntax` declarations, a specification of
//! the trees `Lean.Doc.Parser` builds and the quotation patterns that match them. Each
//! declaration's parser descriptor, as its `syntax` command elaborates it.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, ParserDescr};
use lean_types::prelude::*;

fn ls(s: &str) -> LString {
    LString::new(s)
}

/// A dotted name.
fn qn(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |p, x| Name::str(p, LString::new(x)))
}

/// `Lean.Parser.Category.arg_val`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.arg_val", module = "Lean.DocString.Syntax")]
pub fn category_arg_val() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.block`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.block", module = "Lean.DocString.Syntax")]
pub fn category_block() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.desc_item`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.desc_item", module = "Lean.DocString.Syntax")]
pub fn category_desc_item() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.doc_arg`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.doc_arg", module = "Lean.DocString.Syntax")]
pub fn category_doc_arg() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.inline`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.inline", module = "Lean.DocString.Syntax")]
pub fn category_inline() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.link_target`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.link_target", module = "Lean.DocString.Syntax")]
pub fn category_link_target() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Parser.Category.list_item`: `declare_syntax_cat`'s category (`Category.mk`, a structure without fields).
#[lean_obj::lean_export("Lean.Parser.Category.list_item", module = "Lean.DocString.Syntax")]
pub fn category_list_item() -> lean_obj::Obj {
    lean_obj::Obj::boxed(0)
}

/// `Lean.Doc.Syntax.anon`.
#[lean_obj::lean_export("Lean.Doc.Syntax.anon", module = "Lean.DocString.Syntax")]
pub fn anon() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.anon"),
        Nat::small(1022),
        ParserDescr::cat(qn("arg_val"), Nat::small(0)),
    )
}

/// `Lean.Doc.Syntax.arg_ident`.
#[lean_obj::lean_export("Lean.Doc.Syntax.arg_ident", module = "Lean.DocString.Syntax")]
pub fn arg_ident() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.arg_ident"),
        Nat::small(1022),
        ParserDescr::r#const(qn("ident")),
    )
}

/// `Lean.Doc.Syntax.arg_num`.
#[lean_obj::lean_export("Lean.Doc.Syntax.arg_num", module = "Lean.DocString.Syntax")]
pub fn arg_num() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.arg_num"),
        Nat::small(1022),
        ParserDescr::r#const(qn("num")),
    )
}

/// `Lean.Doc.Syntax.arg_str`.
#[lean_obj::lean_export("Lean.Doc.Syntax.arg_str", module = "Lean.DocString.Syntax")]
pub fn arg_str() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.arg_str"),
        Nat::small(1022),
        ParserDescr::r#const(qn("str")),
    )
}

/// `Lean.Doc.Syntax.arg_val.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.arg_val.quot", module = "Lean.DocString.Syntax")]
pub fn arg_val_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("arg_val.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(arg_val| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("arg_val"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.block.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.block.quot", module = "Lean.DocString.Syntax")]
pub fn block_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("block.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(block| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("block"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.blockquote`.
#[lean_obj::lean_export("Lean.Doc.Syntax.blockquote", module = "Lean.DocString.Syntax")]
pub fn blockquote() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.blockquote"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls(">")),
            ParserDescr::unary(qn("many"), ParserDescr::cat(qn("block"), Nat::small(0))),
        ),
    )
}

/// `Lean.Doc.Syntax.bold`.
#[lean_obj::lean_export("Lean.Doc.Syntax.bold", module = "Lean.DocString.Syntax")]
pub fn bold() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.bold"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("*[")),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("]")),
        ),
    )
}

/// `Lean.Doc.Syntax.code`.
#[lean_obj::lean_export("Lean.Doc.Syntax.code", module = "Lean.DocString.Syntax")]
pub fn code() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.code"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("code(")),
                ParserDescr::r#const(qn("str")),
            ),
            ParserDescr::symbol(ls(")")),
        ),
    )
}

/// `Lean.Doc.Syntax.codeblock`.
#[lean_obj::lean_export("Lean.Doc.Syntax.codeblock", module = "Lean.DocString.Syntax")]
pub fn codeblock() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.codeblock"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::symbol(ls("```")),
                        ParserDescr::unary(
                            qn("optional"),
                            ParserDescr::binary(
                                qn("andthen"),
                                ParserDescr::r#const(qn("ident")),
                                ParserDescr::unary(
                                    qn("many"),
                                    ParserDescr::cat(qn("doc_arg"), Nat::small(0)),
                                ),
                            ),
                        ),
                    ),
                    ParserDescr::symbol(ls("|")),
                ),
                ParserDescr::r#const(qn("str")),
            ),
            ParserDescr::symbol(ls("```")),
        ),
    )
}

/// `Lean.Doc.Syntax.command`.
#[lean_obj::lean_export("Lean.Doc.Syntax.command", module = "Lean.DocString.Syntax")]
pub fn command() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.command"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls("command{")),
                    ParserDescr::r#const(qn("rawIdent")),
                ),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("doc_arg"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.desc`.
#[lean_obj::lean_export("Lean.Doc.Syntax.desc", module = "Lean.DocString.Syntax")]
pub fn desc() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.desc"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls(":")),
                    ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
                ),
                ParserDescr::symbol(ls("=>")),
            ),
            ParserDescr::unary(qn("many"), ParserDescr::cat(qn("block"), Nat::small(0))),
        ),
    )
}

/// `Lean.Doc.Syntax.desc_item.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.desc_item.quot", module = "Lean.DocString.Syntax")]
pub fn desc_item_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("desc_item.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(desc_item| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("desc_item"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.directive`.
#[lean_obj::lean_export("Lean.Doc.Syntax.directive", module = "Lean.DocString.Syntax")]
pub fn directive() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.directive"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::binary(
                            qn("andthen"),
                            ParserDescr::symbol(ls(":::")),
                            ParserDescr::r#const(qn("rawIdent")),
                        ),
                        ParserDescr::unary(
                            qn("many"),
                            ParserDescr::cat(qn("doc_arg"), Nat::small(0)),
                        ),
                    ),
                    ParserDescr::symbol(ls("{")),
                ),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("block"), Nat::small(1024))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.display_math`.
#[lean_obj::lean_export("Lean.Doc.Syntax.display_math", module = "Lean.DocString.Syntax")]
pub fn display_math() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.display_math"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("\\displaymath")),
            ParserDescr::node(
                qn("Lean.Doc.Syntax.code"),
                Nat::small(1024),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::symbol(ls("code(")),
                        ParserDescr::r#const(qn("str")),
                    ),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.dl`.
#[lean_obj::lean_export("Lean.Doc.Syntax.dl", module = "Lean.DocString.Syntax")]
pub fn dl() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.dl"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("dl{")),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("desc_item"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.doc_arg.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.doc_arg.quot", module = "Lean.DocString.Syntax")]
pub fn doc_arg_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("doc_arg.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(doc_arg| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("doc_arg"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.emph`.
#[lean_obj::lean_export("Lean.Doc.Syntax.emph", module = "Lean.DocString.Syntax")]
pub fn emph() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.emph"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("_[")),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("]")),
        ),
    )
}

/// `Lean.Doc.Syntax.flag_off`.
#[lean_obj::lean_export("Lean.Doc.Syntax.flag_off", module = "Lean.DocString.Syntax")]
pub fn flag_off() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.flag_off"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("-")),
            ParserDescr::r#const(qn("ident")),
        ),
    )
}

/// `Lean.Doc.Syntax.flag_on`.
#[lean_obj::lean_export("Lean.Doc.Syntax.flag_on", module = "Lean.DocString.Syntax")]
pub fn flag_on() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.flag_on"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("+")),
            ParserDescr::r#const(qn("ident")),
        ),
    )
}

/// `Lean.Doc.Syntax.footnote`.
#[lean_obj::lean_export("Lean.Doc.Syntax.footnote", module = "Lean.DocString.Syntax")]
pub fn footnote() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.footnote"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("footnote(")),
                ParserDescr::r#const(qn("str")),
            ),
            ParserDescr::symbol(ls(")")),
        ),
    )
}

/// `Lean.Doc.Syntax.footnote_ref`.
#[lean_obj::lean_export("Lean.Doc.Syntax.footnote_ref", module = "Lean.DocString.Syntax")]
pub fn footnote_ref() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.footnote_ref"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls("[^")),
                    ParserDescr::r#const(qn("str")),
                ),
                ParserDescr::symbol(ls("]:")),
            ),
            ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
        ),
    )
}

/// `Lean.Doc.Syntax.header`.
#[lean_obj::lean_export("Lean.Doc.Syntax.header", module = "Lean.DocString.Syntax")]
pub fn header() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.header"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::binary(
                            qn("andthen"),
                            ParserDescr::symbol(ls("header(")),
                            ParserDescr::r#const(qn("num")),
                        ),
                        ParserDescr::symbol(ls(")")),
                    ),
                    ParserDescr::symbol(ls("{")),
                ),
                ParserDescr::unary(qn("many1"), ParserDescr::cat(qn("inline"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.image`.
#[lean_obj::lean_export("Lean.Doc.Syntax.image", module = "Lean.DocString.Syntax")]
pub fn image() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.image"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls("image(")),
                    ParserDescr::r#const(qn("str")),
                ),
                ParserDescr::symbol(ls(")")),
            ),
            ParserDescr::cat(qn("link_target"), Nat::small(0)),
        ),
    )
}

/// `Lean.Doc.Syntax.inline.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.inline.quot", module = "Lean.DocString.Syntax")]
pub fn inline_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("inline.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(inline| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("inline"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.inline_math`.
#[lean_obj::lean_export("Lean.Doc.Syntax.inline_math", module = "Lean.DocString.Syntax")]
pub fn inline_math() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.inline_math"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("\\math")),
            ParserDescr::node(
                qn("Lean.Doc.Syntax.code"),
                Nat::small(1024),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::symbol(ls("code(")),
                        ParserDescr::r#const(qn("str")),
                    ),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.li`.
#[lean_obj::lean_export("Lean.Doc.Syntax.li", module = "Lean.DocString.Syntax")]
pub fn li() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.li"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("*")),
            ParserDescr::unary(qn("many"), ParserDescr::cat(qn("block"), Nat::small(0))),
        ),
    )
}

/// `Lean.Doc.Syntax.linebreak`.
#[lean_obj::lean_export("Lean.Doc.Syntax.linebreak", module = "Lean.DocString.Syntax")]
pub fn linebreak() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.linebreak"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::symbol(ls("line!")),
            ParserDescr::r#const(qn("str")),
        ),
    )
}

/// `Lean.Doc.Syntax.link`.
#[lean_obj::lean_export("Lean.Doc.Syntax.link", module = "Lean.DocString.Syntax")]
pub fn link() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.link"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls("link[")),
                    ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
                ),
                ParserDescr::symbol(ls("]")),
            ),
            ParserDescr::cat(qn("link_target"), Nat::small(0)),
        ),
    )
}

/// `Lean.Doc.Syntax.link_ref`.
#[lean_obj::lean_export("Lean.Doc.Syntax.link_ref", module = "Lean.DocString.Syntax")]
pub fn link_ref() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.link_ref"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::symbol(ls("[")),
                    ParserDescr::r#const(qn("str")),
                ),
                ParserDescr::symbol(ls("]:")),
            ),
            ParserDescr::r#const(qn("str")),
        ),
    )
}

/// `Lean.Doc.Syntax.link_target.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.link_target.quot", module = "Lean.DocString.Syntax")]
pub fn link_target_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("link_target.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(link_target| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("link_target"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.list_item.quot`.
#[lean_obj::lean_export("Lean.Doc.Syntax.list_item.quot", module = "Lean.DocString.Syntax")]
pub fn list_item_quot() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Parser.Term.quot"),
        Nat::small(1024),
        ParserDescr::node(
            qn("list_item.quot"),
            Nat::small(1024),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("`(list_item| ")),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::cat(qn("list_item"), Nat::small(0)),
                    ParserDescr::symbol(ls(")")),
                ),
            ),
        ),
    )
}

/// `Lean.Doc.Syntax.metadata_block`.
#[lean_obj::lean_export("Lean.Doc.Syntax.metadata_block", module = "Lean.DocString.Syntax")]
pub fn metadata_block() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.metadata_block"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("%%%")),
                ParserDescr::parser(qn("Lean.Doc.Syntax.metadataContents")),
            ),
            ParserDescr::symbol(ls("%%%")),
        ),
    )
}

/// `Lean.Doc.Syntax.named`.
#[lean_obj::lean_export("Lean.Doc.Syntax.named", module = "Lean.DocString.Syntax")]
pub fn named() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.named"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::symbol(ls("(")),
                        ParserDescr::r#const(qn("ident")),
                    ),
                    ParserDescr::symbol(ls(" := ")),
                ),
                ParserDescr::cat(qn("arg_val"), Nat::small(0)),
            ),
            ParserDescr::symbol(ls(")")),
        ),
    )
}

/// `Lean.Doc.Syntax.named_no_paren`.
#[lean_obj::lean_export("Lean.Doc.Syntax.named_no_paren", module = "Lean.DocString.Syntax")]
pub fn named_no_paren() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.named_no_paren"),
        Nat::small(1022),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::r#const(qn("ident")),
                ParserDescr::symbol(ls(" := ")),
            ),
            ParserDescr::cat(qn("arg_val"), Nat::small(0)),
        ),
    )
}

/// `Lean.Doc.Syntax.ol`.
#[lean_obj::lean_export("Lean.Doc.Syntax.ol", module = "Lean.DocString.Syntax")]
pub fn ol() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.ol"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::binary(
                            qn("andthen"),
                            ParserDescr::symbol(ls("ol(")),
                            ParserDescr::r#const(qn("num")),
                        ),
                        ParserDescr::symbol(ls(")")),
                    ),
                    ParserDescr::symbol(ls("{")),
                ),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("list_item"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.para`.
#[lean_obj::lean_export("Lean.Doc.Syntax.para", module = "Lean.DocString.Syntax")]
pub fn para() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.para"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("para[")),
                ParserDescr::unary(qn("many1"), ParserDescr::cat(qn("inline"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("]")),
        ),
    )
}

/// `Lean.Doc.Syntax.ref`.
#[lean_obj::lean_export("Lean.Doc.Syntax.ref", module = "Lean.DocString.Syntax")]
pub fn r#ref() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.ref"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("[")),
                ParserDescr::r#const(qn("str")),
            ),
            ParserDescr::symbol(ls("]")),
        ),
    )
}

/// `Lean.Doc.Syntax.role`.
#[lean_obj::lean_export("Lean.Doc.Syntax.role", module = "Lean.DocString.Syntax")]
pub fn role() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.role"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::binary(
                    qn("andthen"),
                    ParserDescr::binary(
                        qn("andthen"),
                        ParserDescr::binary(
                            qn("andthen"),
                            ParserDescr::binary(
                                qn("andthen"),
                                ParserDescr::symbol(ls("role{")),
                                ParserDescr::r#const(qn("ident")),
                            ),
                            ParserDescr::unary(
                                qn("many"),
                                ParserDescr::cat(qn("doc_arg"), Nat::small(0)),
                            ),
                        ),
                        ParserDescr::symbol(ls("}")),
                    ),
                    ParserDescr::symbol(ls("[")),
                ),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("inline"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("]")),
        ),
    )
}

/// `Lean.Doc.Syntax.text`.
#[lean_obj::lean_export("Lean.Doc.Syntax.text", module = "Lean.DocString.Syntax")]
pub fn text() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.text"),
        Nat::small(1022),
        ParserDescr::r#const(qn("str")),
    )
}

/// `Lean.Doc.Syntax.ul`.
#[lean_obj::lean_export("Lean.Doc.Syntax.ul", module = "Lean.DocString.Syntax")]
pub fn ul() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.ul"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("ul{")),
                ParserDescr::unary(qn("many"), ParserDescr::cat(qn("list_item"), Nat::small(0))),
            ),
            ParserDescr::symbol(ls("}")),
        ),
    )
}

/// `Lean.Doc.Syntax.url`.
#[lean_obj::lean_export("Lean.Doc.Syntax.url", module = "Lean.DocString.Syntax")]
pub fn url() -> ParserDescr {
    ParserDescr::node(
        qn("Lean.Doc.Syntax.url"),
        Nat::small(1024),
        ParserDescr::binary(
            qn("andthen"),
            ParserDescr::binary(
                qn("andthen"),
                ParserDescr::symbol(ls("(")),
                ParserDescr::r#const(qn("str")),
            ),
            ParserDescr::symbol(ls(")")),
        ),
    )
}

/// `Lean.Doc.Syntax.metadataContents`: a metadata block's fields, those of a structure instance
/// (the same parser as `Lean.Doc.Parser.metadataContents`).
#[lean_obj::lean_export("Lean.Doc.Syntax.metadataContents", module = "Lean.DocString.Syntax")]
pub fn metadata_contents() -> lean_types::lean::parser::types::Parser {
    super::doc_parser_rest::metadata_contents()
}

/// `Lean.Doc.Syntax.metadataContents.formatter`.
#[lean_obj::lean_export("Lean.Doc.Syntax.metadataContents.formatter", boxed)]
pub fn metadata_contents_formatter(
    m: &mut lean_types::monad::FormatterM<'_>,
) -> Result<(), lean_types::lean::exception::Exception> {
    crate::parser::gen_pp_doc_parser::lean_doc_parser_metadata_contents_formatter(m)
}

/// `Lean.Doc.Syntax.metadataContents.parenthesizer`.
#[lean_obj::lean_export("Lean.Doc.Syntax.metadataContents.parenthesizer", boxed)]
pub fn metadata_contents_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
) -> Result<(), lean_types::lean::exception::Exception> {
    crate::parser::gen_pp_doc_parser::lean_doc_parser_metadata_contents_parenthesizer(m)
}
