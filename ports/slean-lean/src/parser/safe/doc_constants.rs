//! The `onFirstUse` parsers of Lean v4.37.0's `src/Lean/DocString/Syntax.lean` (Copyright Lean FRO,
//! LLC, Apache 2.0) built from their definitions (spec 002 FR16): `onFirstUse fun _ => p` is
//! `{ fn := fun c s => p.fn c s }`, its `p` a closed term built on first use (Lean's `_lam_0`
//! closed term, once); the default `info` the module's one closed term (`versoText`'s identity
//! collectors). Every closure is native: `import!` paps of the ported lambdas.

use super::basic::{
    andthen, atomic, mk_antiquot, mk_parser, node_with_antiquot, orelse, symbol, with_antiquot,
};
use lean_obj::closure::Closure;
use lean_obj::{LString, LeanLazy, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::parser::types::*;
use lean_types::prelude::*;
use slean_base::names::NameLit;

fn s(x: &str) -> LString {
    LString::new(x)
}
/// `decl_name%` of `Lean.Doc.Parser.<x>`.
fn n(x: NameLit) -> Name {
    lean_types::names::append(lean_name!("Lean.Doc.Parser"), x)
}
/// A string as a parser (`Coe String Parser`: `symbol`).
fn sym(x: &str) -> Parser {
    symbol(&LString::new(x))
}
/// `p₁ >> … >> pₙ` (right-associated).
fn seq(ps: &[Parser]) -> Parser {
    let (last, init) = ps.split_last().expect("parsers");
    init.iter()
        .rev()
        .fold(last.clone(), |acc, p| andthen(p, &acc))
}
/// `p₁ <|> … <|> pₙ` (right-associated).
fn alts(ps: &[Parser]) -> Parser {
    let (last, init) = ps.split_last().expect("parsers");
    init.iter()
        .rev()
        .fold(last.clone(), |acc, p| orelse(p, &acc))
}
/// `p.fn c s`.
fn run(p: &Parser, c: Obj, s: Obj) -> Obj {
    Closure::from_obj(p.r#fn().clone()).into_apply(vec![c, s])
}

lean_obj::import! {
    pap fn default_info_lam_1() -> Closure = "l_Lean_Doc_Parser_versoText___lam__1___boxed" / 1;
    pap fn default_info_lam_2() -> Closure = "l_Lean_Doc_Parser_versoText___lam__2___boxed" / 1;
    pap fn verso_text_lam() -> Closure = "l_Lean_Doc_Parser_versoText___lam__0" / 2;
    pap fn verso_ref_lam() -> Closure = "l_Lean_Doc_Parser_versoRef___lam__0" / 2;
    pap fn verso_link_url_lam() -> Closure = "l_Lean_Doc_Parser_versoLinkUrl___lam__0" / 2;
    pap fn verso_link_ref_url_lam() -> Closure = "l_Lean_Doc_Parser_versoLinkRefUrl___lam__0" / 2;
    pap fn verso_image_alt_lam() -> Closure = "l_Lean_Doc_Parser_versoImageAlt___lam__0" / 2;
    pap fn verso_code_lam() -> Closure = "l_Lean_Doc_Parser_versoCode___lam__0" / 2;
    pap fn verso_code_line_lam() -> Closure = "l_Lean_Doc_Parser_versoCodeLine___lam__0" / 2;
    pap fn verso_code_block_lam() -> Closure = "l_Lean_Doc_Parser_versoCodeBlock___lam__0" / 2;
    pap fn arg_val_str_lam() -> Closure = "l_Lean_Doc_Parser_ArgVal_str___lam__0" / 2;
    pap fn arg_val_ident_lam() -> Closure = "l_Lean_Doc_Parser_ArgVal_ident___lam__0" / 2;
    pap fn arg_val_num_lam() -> Closure = "l_Lean_Doc_Parser_ArgVal_num___lam__0" / 2;
    pap fn arg_val_lam() -> Closure = "l_Lean_Doc_Parser_argVal___lam__0" / 2;
    pap fn arg_anon_lam() -> Closure = "l_Lean_Doc_Parser_Arg_anon___lam__0" / 2;
    pap fn arg_named_lam() -> Closure = "l_Lean_Doc_Parser_Arg_named___lam__0" / 2;
    pap fn arg_named_no_paren_lam() -> Closure = "l_Lean_Doc_Parser_Arg_named__no__paren___lam__0" / 2;
    pap fn arg_flag_on_lam() -> Closure = "l_Lean_Doc_Parser_Arg_flag__on___lam__0" / 2;
    pap fn arg_flag_off_lam() -> Closure = "l_Lean_Doc_Parser_Arg_flag__off___lam__0" / 2;
    pap fn arg_lam() -> Closure = "l_Lean_Doc_Parser_arg___lam__0" / 2;
    pap fn link_target_url_lam() -> Closure = "l_Lean_Doc_Parser_LinkTarget_url___lam__0" / 2;
    pap fn link_target_ref_lam() -> Closure = "l_Lean_Doc_Parser_LinkTarget_ref___lam__0" / 2;
    pap fn link_target_lam() -> Closure = "l_Lean_Doc_Parser_linkTarget___lam__0" / 2;
}

/// `{}`: the default info every `onFirstUse` parser shares.
static DEFAULT_INFO: LeanLazy<ParserInfo> = LeanLazy::new(|| {
    ParserInfo::mk(
        default_info_lam_1().into_obj(),
        default_info_lam_2().into_obj(),
        FirstTokens::unknown(),
    )
});

/// The default info, for the parsers of `doc_quot`.
pub(crate) fn default_info() -> ParserInfo {
    DEFAULT_INFO.get().clone()
}

static VERSO_TEXT: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoText"), &n(name!("versoText")), true, false));
/// `versoText`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoText", module = "Lean.DocString.Syntax")]
pub fn verso_text() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_text_lam())
}

static VERSO_REF: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoRef"), &n(name!("versoRef")), true, false));
/// `versoRef`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoRef", module = "Lean.DocString.Syntax")]
pub fn verso_ref() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_ref_lam())
}

static VERSO_LINK_URL: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoLinkUrl"), &n(name!("versoLinkUrl")), true, false));
/// `versoLinkUrl`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoLinkUrl", module = "Lean.DocString.Syntax")]
pub fn verso_link_url() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_link_url_lam())
}

static VERSO_LINK_REF_URL: LeanLazy<Parser> = LeanLazy::new(|| {
    mk_antiquot(
        &s("versoLinkRefUrl"),
        &n(name!("versoLinkRefUrl")),
        true,
        false,
    )
});
/// `versoLinkRefUrl`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoLinkRefUrl", module = "Lean.DocString.Syntax")]
pub fn verso_link_ref_url() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_link_ref_url_lam())
}

static VERSO_IMAGE_ALT: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoImageAlt"), &n(name!("versoImageAlt")), true, false));
/// `versoImageAlt`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoImageAlt", module = "Lean.DocString.Syntax")]
pub fn verso_image_alt() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_image_alt_lam())
}

static VERSO_CODE: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoCode"), &n(name!("versoCode")), true, false));
/// `versoCode`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoCode", module = "Lean.DocString.Syntax")]
pub fn verso_code() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_code_lam())
}

static VERSO_CODE_LINE: LeanLazy<Parser> =
    LeanLazy::new(|| mk_antiquot(&s("versoCodeLine"), &n(name!("versoCodeLine")), true, false));
/// `versoCodeLine`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoCodeLine", module = "Lean.DocString.Syntax")]
pub fn verso_code_line() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_code_line_lam())
}

static VERSO_CODE_BLOCK: LeanLazy<Parser> = LeanLazy::new(|| {
    mk_antiquot(
        &s("versoCodeBlock"),
        &n(name!("versoCodeBlock")),
        true,
        false,
    )
});
/// `versoCodeBlock`.
#[lean_obj::lean_export("Lean.Doc.Parser.versoCodeBlock", module = "Lean.DocString.Syntax")]
pub fn verso_code_block() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), verso_code_block_lam())
}

static ARG_VAL_STR: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("ArgVal.str"),
        &n(name!("ArgVal.str")),
        crate::lean_globals::lean::parser::extra::STR_LIT.get(),
        false,
    )
});
/// `ArgVal.str`.
#[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.str", module = "Lean.DocString.Syntax")]
pub fn arg_val_str() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_val_str_lam())
}

static ARG_VAL_IDENT: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("ArgVal.ident"),
        &n(name!("ArgVal.ident")),
        crate::lean_globals::lean::parser::extra::IDENT.get(),
        false,
    )
});
/// `ArgVal.ident`.
#[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.ident", module = "Lean.DocString.Syntax")]
pub fn arg_val_ident() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_val_ident_lam())
}

static ARG_VAL_NUM: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("ArgVal.num"),
        &n(name!("ArgVal.num")),
        crate::lean_globals::lean::parser::extra::NUM_LIT.get(),
        false,
    )
});
/// `ArgVal.num`.
#[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.num", module = "Lean.DocString.Syntax")]
pub fn arg_val_num() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_val_num_lam())
}

static ARG_VAL: LeanLazy<Parser> = LeanLazy::new(|| {
    with_antiquot(
        &mk_antiquot(&s("argVal"), &n(name!("argVal")), true, true),
        &orelse(
            crate::lean_globals::lean::doc_string::syntax::STR.get(),
            &orelse(
                crate::lean_globals::lean::doc_string::syntax::IDENT.get(),
                crate::lean_globals::lean::doc_string::syntax::NUM.get(),
            ),
        ),
    )
});
/// `argVal`.
#[lean_obj::lean_export("Lean.Doc.Parser.argVal", module = "Lean.DocString.Syntax")]
pub fn arg_val() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_val_lam())
}

static ARG_ANON: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("anon"),
        &n(name!("Arg.anon")),
        crate::lean_globals::lean::doc_string::syntax::ARG_VAL.get(),
        false,
    )
});
/// Anonymous positional argument
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Arg.anon",
    lean_src = "Lean/DocString/Syntax.lean:404",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Arg.anon", module = "Lean.DocString.Syntax")]
pub fn arg_anon() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_anon_lam())
}

static ARG_NAMED: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("named"),
        &n(name!("Arg.named")),
        &seq(&[
            sym("("),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
            sym(" := "),
            crate::lean_globals::lean::doc_string::syntax::ARG_VAL
                .get()
                .clone(),
            sym(")"),
        ]),
        false,
    )
});
/// Named argument
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Arg.named",
    lean_src = "Lean/DocString/Syntax.lean:408",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Arg.named", module = "Lean.DocString.Syntax")]
pub fn arg_named() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_named_lam())
}

static ARG_NAMED_NO_PAREN: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("named_no_paren"),
        &n(name!("Arg.named_no_paren")),
        &seq(&[
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
            sym(" := "),
            crate::lean_globals::lean::doc_string::syntax::ARG_VAL
                .get()
                .clone(),
        ]),
        false,
    )
});
/// Named argument
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Arg.named_no_paren",
    lean_src = "Lean/DocString/Syntax.lean:412",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Arg.named_no_paren", module = "Lean.DocString.Syntax")]
pub fn arg_named_no_paren() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_named_no_paren_lam())
}

static ARG_FLAG_ON: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("flag_on"),
        &n(name!("Arg.flag_on")),
        &seq(&[
            sym("+"),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
        ]),
        false,
    )
});
/// Boolean flag, turned on
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Arg.flag_on",
    lean_src = "Lean/DocString/Syntax.lean:417",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Arg.flag_on", module = "Lean.DocString.Syntax")]
pub fn arg_flag_on() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_flag_on_lam())
}

static ARG_FLAG_OFF: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("flag_off"),
        &n(name!("Arg.flag_off")),
        &seq(&[
            sym("-"),
            crate::lean_globals::lean::parser::extra::IDENT
                .get()
                .clone(),
        ]),
        false,
    )
});
/// Boolean flag, turned off
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.Arg.flag_off",
    lean_src = "Lean/DocString/Syntax.lean:422",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.Arg.flag_off", module = "Lean.DocString.Syntax")]
pub fn arg_flag_off() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_flag_off_lam())
}

static ARG: LeanLazy<Parser> = LeanLazy::new(|| {
    with_antiquot(
        &mk_antiquot(&s("arg"), &n(name!("arg")), true, true),
        &alts(&[
            crate::lean_globals::lean::doc_string::syntax::NAMED
                .get()
                .clone(),
            crate::lean_globals::lean::doc_string::syntax::FLAG_ON
                .get()
                .clone(),
            crate::lean_globals::lean::doc_string::syntax::FLAG_OFF
                .get()
                .clone(),
            atomic(
                crate::lean_globals::lean::doc_string::syntax::NAMED_NO_PAREN
                    .get()
                    .clone(),
            ),
            crate::lean_globals::lean::doc_string::syntax::ANON
                .get()
                .clone(),
        ]),
    )
});
/// `arg`.
#[lean_obj::lean_export("Lean.Doc.Parser.arg", module = "Lean.DocString.Syntax")]
pub fn arg() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), arg_lam())
}

static LINK_TARGET_URL: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("url"),
        &n(name!("LinkTarget.url")),
        &seq(&[
            sym("("),
            crate::lean_globals::lean::doc_string::syntax::VERSO_LINK_URL
                .get()
                .clone(),
            sym(")"),
        ]),
        false,
    )
});
/// A URL target, written explicitly. Use square brackets for a named target.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.LinkTarget.url",
    lean_src = "Lean/DocString/Syntax.lean:441",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.LinkTarget.url", module = "Lean.DocString.Syntax")]
pub fn link_target_url() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), link_target_url_lam())
}

static LINK_TARGET_REF: LeanLazy<Parser> = LeanLazy::new(|| {
    node_with_antiquot(
        &s("ref"),
        &n(name!("LinkTarget.ref")),
        &seq(&[
            sym("["),
            crate::lean_globals::lean::doc_string::syntax::VERSO_REF
                .get()
                .clone(),
            sym("]"),
        ]),
        false,
    )
});
/// A named reference to a URL defined elsewhere. Use parentheses to write the URL here.
#[lean_obj::builtin_doc(
    decl = "Lean.Doc.Parser.LinkTarget.ref",
    lean_src = "Lean/DocString/Syntax.lean:446",
    doc
)]
#[lean_obj::lean_export("Lean.Doc.Parser.LinkTarget.ref", module = "Lean.DocString.Syntax")]
pub fn link_target_ref() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), link_target_ref_lam())
}

/// The ported lambdas: `fun c s => p.fn c s`, and the default info's identity collectors.
pub mod lam_entries {
    use super::*;

    /// `versoText._lam_1`: `id`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoText._lam_1", boxed)]
    pub fn default_info_lam_1(x: &Obj) -> Obj {
        x.clone()
    }
    /// `versoText._lam_2`: `id`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoText._lam_2", boxed)]
    pub fn default_info_lam_2(x: &Obj) -> Obj {
        x.clone()
    }
    /// `versoText._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoText._lam_0")]
    pub fn verso_text_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_TEXT.get(), c, s)
    }
    /// `versoRef._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoRef._lam_0")]
    pub fn verso_ref_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_REF.get(), c, s)
    }
    /// `versoLinkUrl._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoLinkUrl._lam_0")]
    pub fn verso_link_url_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_LINK_URL.get(), c, s)
    }
    /// `versoLinkRefUrl._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoLinkRefUrl._lam_0")]
    pub fn verso_link_ref_url_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_LINK_REF_URL.get(), c, s)
    }
    /// `versoImageAlt._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoImageAlt._lam_0")]
    pub fn verso_image_alt_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_IMAGE_ALT.get(), c, s)
    }
    /// `versoCode._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoCode._lam_0")]
    pub fn verso_code_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_CODE.get(), c, s)
    }
    /// `versoCodeLine._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoCodeLine._lam_0")]
    pub fn verso_code_line_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_CODE_LINE.get(), c, s)
    }
    /// `versoCodeBlock._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.versoCodeBlock._lam_0")]
    pub fn verso_code_block_lam_0(c: Obj, s: Obj) -> Obj {
        run(VERSO_CODE_BLOCK.get(), c, s)
    }
    /// `ArgVal.str._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.str._lam_0")]
    pub fn arg_val_str_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_VAL_STR.get(), c, s)
    }
    /// `ArgVal.ident._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.ident._lam_0")]
    pub fn arg_val_ident_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_VAL_IDENT.get(), c, s)
    }
    /// `ArgVal.num._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.ArgVal.num._lam_0")]
    pub fn arg_val_num_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_VAL_NUM.get(), c, s)
    }
    /// `argVal._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.argVal._lam_0")]
    pub fn arg_val_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_VAL.get(), c, s)
    }
    /// `Arg.anon._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.Arg.anon._lam_0")]
    pub fn arg_anon_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_ANON.get(), c, s)
    }
    /// `Arg.named._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.Arg.named._lam_0")]
    pub fn arg_named_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_NAMED.get(), c, s)
    }
    /// `Arg.named_no_paren._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.Arg.named_no_paren._lam_0")]
    pub fn arg_named_no_paren_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_NAMED_NO_PAREN.get(), c, s)
    }
    /// `Arg.flag_on._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.Arg.flag_on._lam_0")]
    pub fn arg_flag_on_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_FLAG_ON.get(), c, s)
    }
    /// `Arg.flag_off._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.Arg.flag_off._lam_0")]
    pub fn arg_flag_off_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG_FLAG_OFF.get(), c, s)
    }
    /// `arg._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.arg._lam_0")]
    pub fn arg_lam_0(c: Obj, s: Obj) -> Obj {
        run(ARG.get(), c, s)
    }
    /// `LinkTarget.url._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.LinkTarget.url._lam_0")]
    pub fn link_target_url_lam_0(c: Obj, s: Obj) -> Obj {
        run(LINK_TARGET_URL.get(), c, s)
    }
    /// `LinkTarget.ref._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.LinkTarget.ref._lam_0")]
    pub fn link_target_ref_lam_0(c: Obj, s: Obj) -> Obj {
        run(LINK_TARGET_REF.get(), c, s)
    }
    /// `linkTarget._lam_0`.
    #[lean_obj::lean_export("Lean.Doc.Parser.linkTarget._lam_0")]
    pub fn link_target_lam_0(c: Obj, s: Obj) -> Obj {
        run(LINK_TARGET.get(), c, s)
    }
}

static LINK_TARGET: LeanLazy<Parser> = LeanLazy::new(|| {
    with_antiquot(
        &mk_antiquot(&s("linkTarget"), &n(name!("linkTarget")), true, true),
        &orelse(
            crate::lean_globals::lean::doc_string::syntax::URL.get(),
            crate::lean_globals::lean::doc_string::syntax::R_REF.get(),
        ),
    )
});
/// `linkTarget`: `withAntiquot (mkAntiquot "linkTarget" decl_name% (isPseudoKind := true)) <|
/// LinkTarget.url <|> LinkTarget.ref`.
#[lean_obj::lean_export("Lean.Doc.Parser.linkTarget", module = "Lean.DocString.Syntax")]
pub fn link_target() -> Parser {
    mk_parser(DEFAULT_INFO.get().clone(), link_target_lam())
}

/// `stx[i]`: a node's argument `i`, `missing` otherwise.
fn syntax_arg(
    stx: &lean_types::init::prelude::Syntax,
    i: usize,
) -> lean_types::init::prelude::Syntax {
    super::basic::node_args(stx)
        .get(i)
        .cloned()
        .unwrap_or_else(lean_types::init::prelude::Syntax::missing)
}

/// `TSyntax.getVersoBlocks doc` (src/Lean/DocString/Syntax.lean): the blocks, grouped in a null
/// node by the repetition that reads them.
#[lean_obj::lean_export("Lean.TSyntax.getVersoBlocks", boxed)]
pub fn get_verso_blocks(
    doc: &lean_types::init::prelude::TSyntax,
) -> lean_obj::LArray<lean_types::init::prelude::Syntax> {
    super::basic::node_args(&syntax_arg(doc.raw(), 0))
}

/// `TSyntax.getVersoDelimiter delim`: the delimiter's characters (`delim[0].getAtomVal`).
#[lean_obj::lean_export("Lean.TSyntax.getVersoDelimiter", boxed)]
pub fn get_verso_delimiter(delim: &lean_types::init::prelude::TSyntax) -> LString {
    use lean_types::init::prelude::SyntaxView;
    match syntax_arg(delim.raw(), 0).view() {
        SyntaxView::Atom { val, .. } => val.clone(),
        _ => LString::new(""),
    }
}
