//! Port of Lean v4.36.0's `src/Lean/DocString/View.lean` (Copyright Lean FRO, LLC, Apache 2.0) on
//! lean-obj's safe API: the views of the concrete syntax of Verso documents. Each `of` function
//! follows the compiled syntax-quotation match: the node's kind, then the kinds of the token and
//! node antiquotations (`ident`, `str`, `num`, Verso token kinds, delimiters), then the arguments
//! by position; category antiquotations (`argVal`, `inline`, `block`) are not checked.

#![forbid(unsafe_code)]

use crate::core::rt::names::name;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::containers::Prod;
use lean_types::init::prelude::{
    Name, SourceInfo, SourceInfoApi, SourceInfoView, SubstringRaw, SubstringRawApi, Syntax,
    TSyntax, TSyntaxApi,
};
use lean_types::lean::doc_string::types::MathMode;
use lean_types::lean::doc_string::view::*;
use lean_types::prelude::*;

fn ls(s: &str) -> LString {
    LString::new(s)
}

/// A kind of `Lean.Doc.Parser`.
fn pk(parts: &[&str]) -> Name {
    let mut v = vec!["Lean", "Doc", "Parser"];
    v.extend_from_slice(parts);
    name(&v)
}

fn of_kind(stx: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(stx.clone(), k)
}

fn arg(stx: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(i))
}

fn args(stx: &Syntax) -> lean_obj::Obj {
    slean_init::core_data::init::prelude::syntax_get_args(stx).into_obj()
}

fn ts(stx: Syntax) -> TSyntax {
    TSyntax::mk(stx)
}

fn matches_null(stx: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(stx.clone(), &Nat::small(n))
}

fn ident_kind() -> Name {
    name(&["ident"])
}

/// `TSyntax.getVersoDelimiter`: the atom of the delimiter node.
fn verso_delimiter(stx: &Syntax) -> String {
    crate::data::vocab::syntax::get_atom_val(&arg(stx, 0))
        .as_str()
        .to_owned()
}

/// `ArgValView.of`.
pub fn arg_val_view_of(stx: &Syntax) -> Option<ArgValView> {
    if of_kind(stx, &pk(&["ArgVal", "ident"])) {
        let x = arg(stx, 0);
        of_kind(&x, &ident_kind()).then(|| ArgValView::name(ts(x)))
    } else if of_kind(stx, &pk(&["ArgVal", "num"])) {
        let n = arg(stx, 0);
        if !of_kind(&n, &name(&["num"])) {
            return None;
        }
        let v = slean_init::core_data::init::meta::defs::tsyntax_get_nat(&ts(n.clone()));
        Some(ArgValView::num(ts(n), v))
    } else if of_kind(stx, &pk(&["ArgVal", "str"])) {
        let s = arg(stx, 0);
        if !of_kind(&s, &name(&["str"])) {
            return None;
        }
        let v = slean_init::core_data::init::meta::defs::tsyntax_get_string(&ts(s.clone()));
        Some(ArgValView::str(ts(s), v))
    } else {
        None
    }
}

/// `ArgView.of`.
pub fn arg_view_of(stx: &Syntax) -> Option<ArgView> {
    let t = || ts(stx.clone());
    if of_kind(stx, &pk(&["Arg", "anon"])) {
        Some(ArgView::anon(t(), ts(arg(stx, 0))))
    } else if of_kind(stx, &pk(&["Arg", "named"])) {
        let x = arg(stx, 1);
        if !of_kind(&x, &ident_kind()) {
            return None;
        }
        let parens = Prod::new(arg(stx, 0), arg(stx, 4));
        Some(ArgView::named(
            t(),
            lean_types::Option::some(parens),
            ts(x),
            arg(stx, 2),
            ts(arg(stx, 3)),
        ))
    } else if of_kind(stx, &pk(&["Arg", "named_no_paren"])) {
        let x = arg(stx, 0);
        if !of_kind(&x, &ident_kind()) {
            return None;
        }
        Some(ArgView::named(
            t(),
            lean_types::Option::none(),
            ts(x),
            arg(stx, 1),
            ts(arg(stx, 2)),
        ))
    } else {
        let on = if of_kind(stx, &pk(&["Arg", "flag_on"])) {
            true
        } else if of_kind(stx, &pk(&["Arg", "flag_off"])) {
            false
        } else {
            return None;
        };
        let x = arg(stx, 1);
        if !of_kind(&x, &ident_kind()) {
            return None;
        }
        Some(ArgView::flag(t(), arg(stx, 0), ts(x), on))
    }
}

/// `LinkTargetView.of`.
pub fn link_target_view_of(stx: &Syntax) -> Option<LinkTargetView> {
    if of_kind(stx, &pk(&["LinkTarget", "url"])) {
        let u = arg(stx, 1);
        if !of_kind(&u, &super::doc_syntax::verso_link_url_kind()) {
            return None;
        }
        Some(LinkTargetView::url(
            ts(stx.clone()),
            arg(stx, 0),
            ts(u),
            arg(stx, 2),
        ))
    } else if of_kind(stx, &pk(&["LinkTarget", "ref"])) {
        let n = arg(stx, 1);
        if !of_kind(&n, &super::doc_syntax::verso_ref_kind()) {
            return None;
        }
        Some(LinkTargetView::r#ref(
            ts(stx.clone()),
            arg(stx, 0),
            ts(n),
            arg(stx, 2),
        ))
    } else {
        None
    }
}

/// `TextView.of`.
pub fn text_view_of(stx: &Syntax) -> Option<TextView> {
    if !of_kind(stx, &pk(&["Inline", "text"])) {
        return None;
    }
    let s = arg(stx, 0);
    of_kind(&s, &super::doc_syntax::verso_text_kind()).then(|| TextView::mk(ts(stx.clone()), ts(s)))
}

fn delimited(
    stx: &Syntax,
    kind: &[&str],
    delim: &[&str],
) -> Option<(TSyntax, lean_obj::Obj, TSyntax)> {
    if !of_kind(stx, &pk(kind)) {
        return None;
    }
    let d = pk(delim);
    let o = arg(stx, 0);
    if !of_kind(&o, &d) {
        return None;
    }
    let c = arg(stx, 2);
    if !of_kind(&c, &d) {
        return None;
    }
    Some((ts(o), args(&arg(stx, 1)), ts(c)))
}

/// `EmphView.of`.
pub fn emph_view_of(stx: &Syntax) -> Option<EmphView> {
    let (o, inl, c) = delimited(stx, &["Inline", "emph"], &["emphDelimiter"])?;
    Some(EmphView::mk(ts(stx.clone()), o, inl, c))
}

/// `BoldView.of`.
pub fn bold_view_of(stx: &Syntax) -> Option<BoldView> {
    let (o, inl, c) = delimited(stx, &["Inline", "bold"], &["boldDelimiter"])?;
    Some(BoldView::mk(ts(stx.clone()), o, inl, c))
}

/// `CodeView.of`.
pub fn code_view_of(stx: &Syntax) -> Option<CodeView> {
    if !of_kind(stx, &pk(&["Inline", "code"])) {
        return None;
    }
    let d = pk(&["codeDelimiter"]);
    let o = arg(stx, 0);
    if !of_kind(&o, &d) {
        return None;
    }
    let s = arg(stx, 1);
    if !of_kind(&s, &super::doc_syntax::verso_code_kind()) {
        return None;
    }
    let c = arg(stx, 2);
    if !of_kind(&c, &d) {
        return None;
    }
    Some(CodeView::mk(ts(stx.clone()), ts(o), ts(s), ts(c)))
}

/// `MathView.of`.
pub fn math_view_of(stx: &Syntax) -> Option<MathView> {
    let (mode, marker) = if of_kind(stx, &pk(&["Inline", "inline_math"])) {
        (MathMode::Inline, "inlineMathMarker")
    } else if of_kind(stx, &pk(&["Inline", "display_math"])) {
        (MathMode::Display, "displayMathMarker")
    } else {
        return None;
    };
    let m = arg(stx, 0);
    if !of_kind(&m, &pk(&[marker])) {
        return None;
    }
    let c = arg(stx, 1);
    if !of_kind(&c, &pk(&["Inline", "code"])) {
        return None;
    }
    let code = code_view_of(&c)?;
    Some(MathView::mk(ts(stx.clone()), mode, ts(m), code))
}

/// `LinkView.of`.
pub fn link_view_of(stx: &Syntax) -> Option<LinkView> {
    if !of_kind(stx, &pk(&["Inline", "link"])) {
        return None;
    }
    let target = link_target_view_of(&arg(stx, 3))?;
    Some(LinkView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        args(&arg(stx, 1)),
        arg(stx, 2),
        target,
    ))
}

/// `ImageView.of`.
pub fn image_view_of(stx: &Syntax) -> Option<ImageView> {
    if !of_kind(stx, &pk(&["Inline", "image"])) {
        return None;
    }
    let alt = arg(stx, 1);
    if !of_kind(&alt, &super::doc_syntax::verso_image_alt_kind()) {
        return None;
    }
    let target = link_target_view_of(&arg(stx, 3))?;
    Some(ImageView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(alt),
        arg(stx, 2),
        target,
    ))
}

/// `FootnoteView.of`.
pub fn footnote_view_of(stx: &Syntax) -> Option<FootnoteView> {
    if !of_kind(stx, &pk(&["Inline", "footnote"])) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &super::doc_syntax::verso_ref_kind()) {
        return None;
    }
    Some(FootnoteView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(n),
        arg(stx, 2),
    ))
}

/// `LinebreakView.of`.
pub fn linebreak_view_of(stx: &Syntax) -> Option<LinebreakView> {
    if !of_kind(stx, &pk(&["Inline", "linebreak"])) {
        return None;
    }
    Some(LinebreakView::mk(ts(stx.clone()), arg(stx, 0)))
}

/// `RoleView.of`: with or without brackets around the content.
pub fn role_view_of(stx: &Syntax) -> Option<RoleView> {
    if !of_kind(stx, &pk(&["Inline", "role"])) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &ident_kind()) {
        return None;
    }
    let (bo, args_stx, bc, x4, x6) = (
        arg(stx, 0),
        arg(stx, 2),
        arg(stx, 3),
        arg(stx, 4),
        arg(stx, 6),
    );
    let brackets = if matches_null(&x4, 1) {
        if !matches_null(&x6, 1) {
            return None;
        }
        lean_types::Option::some(Prod::new(arg(&x4, 0), arg(&x6, 0)))
    } else if matches_null(&x4, 0) {
        if !matches_null(&x6, 0) {
            return None;
        }
        lean_types::Option::none()
    } else {
        return None;
    };
    Some(RoleView::mk(
        ts(stx.clone()),
        bo,
        ts(n),
        args(&args_stx),
        bc,
        brackets,
        args(&arg(stx, 5)),
    ))
}

/// `InlineView.of`: the first view whose shape matches.
pub fn inline_view_of(stx: &Syntax) -> Option<InlineView> {
    text_view_of(stx)
        .map(InlineView::text)
        .or_else(|| emph_view_of(stx).map(InlineView::emph))
        .or_else(|| bold_view_of(stx).map(InlineView::bold))
        .or_else(|| code_view_of(stx).map(InlineView::code))
        .or_else(|| math_view_of(stx).map(InlineView::math))
        .or_else(|| link_view_of(stx).map(InlineView::link))
        .or_else(|| image_view_of(stx).map(InlineView::image))
        .or_else(|| footnote_view_of(stx).map(InlineView::footnote))
        .or_else(|| linebreak_view_of(stx).map(InlineView::linebreak))
        .or_else(|| role_view_of(stx).map(InlineView::role))
}

fn list_item(
    stx: &Syntax,
    front_ok: impl Fn(char) -> bool,
) -> Option<(TSyntax, TSyntax, lean_obj::Obj)> {
    if !of_kind(stx, &pk(&["ListItem", "item"])) {
        return None;
    }
    let m = arg(stx, 0);
    if !of_kind(&m, &pk(&["listMarker"])) {
        return None;
    }
    if !verso_delimiter(&m).chars().next().is_some_and(front_ok) {
        return None;
    }
    Some((ts(stx.clone()), ts(m), args(&arg(stx, 1))))
}

/// `UnorderedListItemView.of`.
pub fn unordered_list_item_view_of(stx: &Syntax) -> Option<UnorderedListItemView> {
    let (s, m, bs) = list_item(stx, |c| matches!(c, '*' | '-' | '+'))?;
    Some(UnorderedListItemView::mk(s, m, bs))
}

/// `OrderedListItemView.of`.
pub fn ordered_list_item_view_of(stx: &Syntax) -> Option<OrderedListItemView> {
    let (s, m, bs) = list_item(stx, |c| c.is_ascii_digit())?;
    Some(OrderedListItemView::mk(s, m, bs))
}

/// `OrderedListItemView.number`: the marker's leading digits.
pub fn ordered_list_item_number(marker: &Syntax) -> Option<Nat> {
    let d = verso_delimiter(marker);
    let digits: String = d.chars().take_while(|c| c.is_ascii_digit()).collect();
    // `String.toNat?` rejects the empty string
    if digits.is_empty() {
        return None;
    }
    let ten = Nat::small(10);
    Some(digits.bytes().fold(Nat::small(0), |acc, b| {
        acc.mul(&ten).add(&Nat::small((b - b'0') as usize))
    }))
}

/// `DescItemView.of`.
pub fn desc_item_view_of(stx: &Syntax) -> Option<DescItemView> {
    if !of_kind(stx, &pk(&["DescItem", "item"])) {
        return None;
    }
    Some(DescItemView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        args(&arg(stx, 1)),
        args(&arg(stx, 2)),
    ))
}

/// `ParaView.of`.
pub fn para_view_of(stx: &Syntax) -> Option<ParaView> {
    if !of_kind(stx, &pk(&["Block", "para"])) {
        return None;
    }
    Some(ParaView::mk(ts(stx.clone()), args(&arg(stx, 0))))
}

fn items<T: Value>(
    stx: &Syntax,
    kind: &[&str],
    f: impl Fn(&Syntax) -> Option<T>,
) -> Option<Vec<T>> {
    if !of_kind(stx, &pk(kind)) {
        return None;
    }
    slean_init::core_data::init::prelude::syntax_get_args(&arg(stx, 0))
        .iter()
        .map(|i| f(i))
        .collect()
}

/// `UnorderedListView.of`.
pub fn unordered_list_view_of(stx: &Syntax) -> Option<UnorderedListView> {
    let v = items(stx, &["Block", "ul"], unordered_list_item_view_of)?;
    Some(UnorderedListView::mk(ts(stx.clone()), LArray::from_vec(v)))
}

/// `OrderedListView.of`: the start is the first item's number, else 1.
pub fn ordered_list_view_of(stx: &Syntax) -> Option<OrderedListView> {
    let v = items(stx, &["Block", "ol"], ordered_list_item_view_of)?;
    let start = v
        .first()
        .and_then(|i| ordered_list_item_number(i.marker().raw()))
        .unwrap_or_else(|| Nat::small(1));
    Some(OrderedListView::mk(
        ts(stx.clone()),
        start,
        LArray::from_vec(v),
    ))
}

/// `DescListView.of`.
pub fn desc_list_view_of(stx: &Syntax) -> Option<DescListView> {
    let v = items(stx, &["Block", "dl"], desc_item_view_of)?;
    Some(DescListView::mk(ts(stx.clone()), LArray::from_vec(v)))
}

/// `BlockquoteView.of`.
pub fn blockquote_view_of(stx: &Syntax) -> Option<BlockquoteView> {
    if !of_kind(stx, &pk(&["Block", "blockquote"])) {
        return None;
    }
    Some(BlockquoteView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        args(&arg(stx, 1)),
    ))
}

/// `emptyContentInfo tok` (private): an empty range at the token's start.
fn empty_content_info(tok: &Syntax) -> SourceInfo {
    let info = slean_init::core_data::init::prelude::syntax_get_head_info(tok);
    let Some(b) = slean_init::core_data::init::prelude::syntax_get_pos_q(tok, false)
        .get()
        .cloned()
    else {
        return SourceInfo::none();
    };
    match info.view() {
        SourceInfoView::Original { leading, .. } => {
            let sub = || SubstringRaw::mk(leading.str().clone(), b.clone(), b.clone());
            SourceInfo::original(sub(), b.clone(), sub(), b.clone())
        }
        SourceInfoView::Synthetic { canonical, .. } => {
            SourceInfo::synthetic(b.clone(), b.clone(), canonical)
        }
        _ => SourceInfo::none(),
    }
}

/// `CodeBlockView.of`.
pub fn code_block_view_of(stx: &Syntax) -> Option<CodeBlockView> {
    if !of_kind(stx, &pk(&["Block", "codeblock"])) {
        return None;
    }
    let fence = pk(&["codeBlockFence"]);
    let open = arg(stx, 0);
    if !of_kind(&open, &fence) {
        return None;
    }
    let x1 = arg(stx, 1);
    let (name_q, args_v) = if slean_init::core_data::init::meta::defs::syntax_is_none(&x1) {
        (
            lean_types::Option::none(),
            LArray::<Syntax>::from_vec(Vec::new()).into_obj(),
        )
    } else if matches_null(&x1, 2) {
        let n = arg(&x1, 0);
        if !of_kind(&n, &ident_kind()) {
            return None;
        }
        (lean_types::Option::some(ts(n)), args(&arg(&x1, 1)))
    } else {
        return None;
    };
    let s = arg(stx, 2);
    if !of_kind(&s, &super::doc_syntax::verso_code_block_kind()) {
        return None;
    }
    let close = arg(stx, 3);
    if !of_kind(&close, &fence) {
        return None;
    }
    let content = if slean_init::core_data::init::prelude::syntax_get_pos_q(&s, false)
        .get()
        .is_some()
    {
        s
    } else {
        slean_init::core_data::init::meta::defs::syntax_set_info(empty_content_info(&close), s)
    };
    Some(CodeBlockView::mk(
        ts(stx.clone()),
        ts(open),
        name_q,
        args_v,
        ts(content),
        ts(close),
    ))
}

/// `DirectiveView.of`.
pub fn directive_view_of(stx: &Syntax) -> Option<DirectiveView> {
    if !of_kind(stx, &pk(&["Block", "directive"])) {
        return None;
    }
    let d = pk(&["directiveDelimiter"]);
    let o = arg(stx, 0);
    if !of_kind(&o, &d) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &ident_kind()) {
        return None;
    }
    let c = arg(stx, 4);
    if !of_kind(&c, &d) {
        return None;
    }
    Some(DirectiveView::mk(
        ts(stx.clone()),
        ts(o),
        ts(n),
        args(&arg(stx, 2)),
        args(&arg(stx, 3)),
        ts(c),
    ))
}

/// `CommandView.of`.
pub fn command_view_of(stx: &Syntax) -> Option<CommandView> {
    if !of_kind(stx, &pk(&["Block", "command"])) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &ident_kind()) {
        return None;
    }
    Some(CommandView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(n),
        args(&arg(stx, 2)),
        arg(stx, 3),
    ))
}

/// `HeaderView.of`: the level is the marker's length minus one.
pub fn header_view_of(stx: &Syntax) -> Option<HeaderView> {
    if !of_kind(stx, &pk(&["Block", "header"])) {
        return None;
    }
    let m = arg(stx, 0);
    if !of_kind(&m, &pk(&["headerMarker"])) {
        return None;
    }
    let content = args(&arg(stx, 1));
    let level = verso_delimiter(&m).chars().count().saturating_sub(1);
    Some(HeaderView::mk(
        ts(stx.clone()),
        ts(m),
        Nat::small(level),
        content,
    ))
}

/// `LinkRefView.of`.
pub fn link_ref_view_of(stx: &Syntax) -> Option<LinkRefView> {
    if !of_kind(stx, &pk(&["Block", "link_ref"])) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &super::doc_syntax::verso_ref_kind()) {
        return None;
    }
    let url = arg(stx, 3);
    if !of_kind(&url, &super::doc_syntax::verso_link_ref_url_kind()) {
        return None;
    }
    Some(LinkRefView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(n),
        arg(stx, 2),
        ts(url),
    ))
}

/// `FootnoteRefView.of`.
pub fn footnote_ref_view_of(stx: &Syntax) -> Option<FootnoteRefView> {
    if !of_kind(stx, &pk(&["Block", "footnote_ref"])) {
        return None;
    }
    let n = arg(stx, 1);
    if !of_kind(&n, &super::doc_syntax::verso_ref_kind()) {
        return None;
    }
    Some(FootnoteRefView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(n),
        arg(stx, 2),
        args(&arg(stx, 3)),
    ))
}

/// `MetadataView.of`.
pub fn metadata_view_of(stx: &Syntax) -> Option<MetadataView> {
    if !of_kind(stx, &pk(&["Block", "metadata_block"])) {
        return None;
    }
    let c = arg(stx, 1);
    if !of_kind(&c, &name(&["Lean", "Parser", "Term", "structInstFields"])) {
        return None;
    }
    Some(MetadataView::mk(
        ts(stx.clone()),
        arg(stx, 0),
        ts(c),
        arg(stx, 2),
    ))
}

/// `BlockView.of`: the first view whose shape matches.
pub fn block_view_of(stx: &Syntax) -> Option<BlockView> {
    para_view_of(stx)
        .map(BlockView::para)
        .or_else(|| unordered_list_view_of(stx).map(BlockView::ul))
        .or_else(|| ordered_list_view_of(stx).map(BlockView::ol))
        .or_else(|| desc_list_view_of(stx).map(BlockView::dl))
        .or_else(|| blockquote_view_of(stx).map(BlockView::blockquote))
        .or_else(|| code_block_view_of(stx).map(BlockView::codeblock))
        .or_else(|| directive_view_of(stx).map(BlockView::directive))
        .or_else(|| command_view_of(stx).map(BlockView::command))
        .or_else(|| header_view_of(stx).map(BlockView::header))
        .or_else(|| link_ref_view_of(stx).map(BlockView::link_ref))
        .or_else(|| footnote_ref_view_of(stx).map(BlockView::footnote_ref))
        .or_else(|| metadata_view_of(stx).map(BlockView::metadata))
}

/// `escapeVersoText value` (private): backslashes doubled.
pub fn escape_verso_text(value: &str) -> String {
    value.replace('\\', "\\\\")
}

fn from_ref(src: &Syntax, canonical: bool) -> SourceInfo {
    slean_init::core_data::init::prelude::source_info_from_ref(src, canonical)
}

/// `mkVersoTextFrom src value canonical`.
pub fn mk_verso_text_from(src: &Syntax, value: &str, canonical: bool) -> Syntax {
    lit(
        super::doc_syntax::verso_text_kind(),
        ls(&escape_verso_text(value)),
        from_ref(src, canonical),
    )
}

/// `mkVersoRefNameFrom src value canonical`.
pub fn mk_verso_ref_name_from(src: &Syntax, value: &LString, canonical: bool) -> Syntax {
    lit(
        super::doc_syntax::verso_ref_kind(),
        value.clone(),
        from_ref(src, canonical),
    )
}

/// `mkVersoLinkUrlFrom src value canonical`.
pub fn mk_verso_link_url_from(src: &Syntax, value: &LString, canonical: bool) -> Syntax {
    let v = crate::parser::safe::doc_syntax::entries::escape_verso_link_url(value);
    lit(
        super::doc_syntax::verso_link_url_kind(),
        v,
        from_ref(src, canonical),
    )
}

/// `mkVersoImageAltFrom src value canonical`.
pub fn mk_verso_image_alt_from(src: &Syntax, value: &LString, canonical: bool) -> Syntax {
    let v = crate::parser::safe::doc_syntax::entries::escape_verso_image_alt(value);
    lit(
        super::doc_syntax::verso_image_alt_kind(),
        v,
        from_ref(src, canonical),
    )
}

/// `mkVersoLinkRefUrlFrom src value canonical`.
pub fn mk_verso_link_ref_url_from(src: &Syntax, value: &LString, canonical: bool) -> Syntax {
    lit(
        super::doc_syntax::verso_link_ref_url_kind(),
        value.clone(),
        from_ref(src, canonical),
    )
}

/// `codeLinesFrom info value` (private): one code-line literal per line, each keeping its newline.
pub fn code_lines_from(info: &SourceInfo, value: &str) -> Vec<Syntax> {
    let kind = super::doc_syntax::verso_code_line_kind();
    let mut lines = Vec::new();
    let mut line = String::new();
    for c in value.chars() {
        line.push(c);
        if c == '\n' {
            lines.push(lit(kind.clone(), ls(&line), info.clone()));
            line.clear();
        }
    }
    if !line.is_empty() || lines.is_empty() {
        lines.push(lit(kind, ls(&line), info.clone()));
    }
    lines
}

fn code_node(src: &Syntax, value: &str, canonical: bool, kind: Name) -> Syntax {
    let info = from_ref(src, canonical);
    let lines = slean_init::core_data::init::prelude::mk_null_node(LArray::from_vec(
        code_lines_from(&info, value),
    ));
    Syntax::node(info, kind, LArray::from_vec(vec![lines]))
}

/// `mkVersoCodeFrom src value canonical`.
pub fn mk_verso_code_from(src: &Syntax, value: &str, canonical: bool) -> Syntax {
    code_node(src, value, canonical, super::doc_syntax::verso_code_kind())
}

/// `mkVersoCodeBlockFrom src value canonical`.
pub fn mk_verso_code_block_from(src: &Syntax, value: &str, canonical: bool) -> Syntax {
    code_node(
        src,
        value,
        canonical,
        super::doc_syntax::verso_code_block_kind(),
    )
}

/// `mkVersoLinebreakFrom src canonical`.
pub fn mk_verso_linebreak_from(src: &Syntax, canonical: bool) -> Syntax {
    let info = from_ref(src, canonical);
    let nl = Syntax::atom(info.clone(), ls("\n"));
    Syntax::node(
        info,
        pk(&["Inline", "linebreak"]),
        LArray::from_vec(vec![nl]),
    )
}

fn lit(kind: Name, val: LString, info: SourceInfo) -> Syntax {
    slean_init::core_data::init::meta::defs::syntax_mk_lit(kind, val, info)
        .raw()
        .clone()
}

/// Port entries of `Lean.DocString.View`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    fn opt<T: Value>(o: Option<T>) -> lean_types::Option<T> {
        match o {
            Some(v) => lean_types::Option::some(v),
            None => lean_types::Option::none(),
        }
    }

    macro_rules! of_entries {
        ($($(#[$name_lean:meta])* $name:ident => $f:ident : $t:ty;)*) => {
            $( #[doc = concat!("`", stringify!($t), ".of`.")] $(#[$name_lean])* pub fn $name(stx: TSyntax) -> lean_types::Option<$t> { opt(super::$f(stx.raw())) } )*
        };
    }

    of_entries! {
        #[lean_obj::lean_export("Lean.Doc.ArgValView.of")] arg_val_view_of => arg_val_view_of: ArgValView;
        #[lean_obj::lean_export("Lean.Doc.ArgView.of")] arg_view_of => arg_view_of: ArgView;
        #[lean_obj::lean_export("Lean.Doc.LinkTargetView.of")] link_target_view_of => link_target_view_of: LinkTargetView;
        #[lean_obj::lean_export("Lean.Doc.TextView.of")] text_view_of => text_view_of: TextView;
        #[lean_obj::lean_export("Lean.Doc.EmphView.of")] emph_view_of => emph_view_of: EmphView;
        #[lean_obj::lean_export("Lean.Doc.BoldView.of")] bold_view_of => bold_view_of: BoldView;
        #[lean_obj::lean_export("Lean.Doc.CodeView.of")] code_view_of => code_view_of: CodeView;
        #[lean_obj::lean_export("Lean.Doc.MathView.of")] math_view_of => math_view_of: MathView;
        #[lean_obj::lean_export("Lean.Doc.LinkView.of")] link_view_of => link_view_of: LinkView;
        #[lean_obj::lean_export("Lean.Doc.ImageView.of")] image_view_of => image_view_of: ImageView;
        #[lean_obj::lean_export("Lean.Doc.FootnoteView.of")] footnote_view_of => footnote_view_of: FootnoteView;
        #[lean_obj::lean_export("Lean.Doc.LinebreakView.of")] linebreak_view_of => linebreak_view_of: LinebreakView;
        #[lean_obj::lean_export("Lean.Doc.RoleView.of")] role_view_of => role_view_of: RoleView;
        #[lean_obj::lean_export("Lean.Doc.InlineView.of")] inline_view_of => inline_view_of: InlineView;
        #[lean_obj::lean_export("Lean.Doc.UnorderedListItemView.of")] unordered_list_item_view_of => unordered_list_item_view_of: UnorderedListItemView;
        #[lean_obj::lean_export("Lean.Doc.OrderedListItemView.of")] ordered_list_item_view_of => ordered_list_item_view_of: OrderedListItemView;
        #[lean_obj::lean_export("Lean.Doc.DescItemView.of")] desc_item_view_of => desc_item_view_of: DescItemView;
        #[lean_obj::lean_export("Lean.Doc.ParaView.of")] para_view_of => para_view_of: ParaView;
        #[lean_obj::lean_export("Lean.Doc.UnorderedListView.of")] unordered_list_view_of => unordered_list_view_of: UnorderedListView;
        #[lean_obj::lean_export("Lean.Doc.OrderedListView.of")] ordered_list_view_of => ordered_list_view_of: OrderedListView;
        #[lean_obj::lean_export("Lean.Doc.DescListView.of")] desc_list_view_of => desc_list_view_of: DescListView;
        #[lean_obj::lean_export("Lean.Doc.BlockquoteView.of")] blockquote_view_of => blockquote_view_of: BlockquoteView;
        #[lean_obj::lean_export("Lean.Doc.CodeBlockView.of")] code_block_view_of => code_block_view_of: CodeBlockView;
        #[lean_obj::lean_export("Lean.Doc.DirectiveView.of")] directive_view_of => directive_view_of: DirectiveView;
        #[lean_obj::lean_export("Lean.Doc.CommandView.of")] command_view_of => command_view_of: CommandView;
        #[lean_obj::lean_export("Lean.Doc.HeaderView.of")] header_view_of => header_view_of: HeaderView;
        #[lean_obj::lean_export("Lean.Doc.LinkRefView.of")] link_ref_view_of => link_ref_view_of: LinkRefView;
        #[lean_obj::lean_export("Lean.Doc.FootnoteRefView.of")] footnote_ref_view_of => footnote_ref_view_of: FootnoteRefView;
        #[lean_obj::lean_export("Lean.Doc.MetadataView.of")] metadata_view_of => metadata_view_of: MetadataView;
        #[lean_obj::lean_export("Lean.Doc.BlockView.of")] block_view_of => block_view_of: BlockView;
    }

    /// `OrderedListItemView.number`.
    #[lean_obj::lean_export("Lean.Doc.OrderedListItemView.number")]
    pub fn ordered_list_item_view_number(v: OrderedListItemView) -> lean_types::Option<Nat> {
        opt(super::ordered_list_item_number(v.marker().raw()))
    }
    /// `mkVersoTextFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoTextFrom", boxed)]
    pub fn mk_verso_text_from(src: &Syntax, value: &LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_text_from(src, value.as_str(), canonical))
    }
    /// `mkVersoRefNameFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoRefNameFrom", boxed)]
    pub fn mk_verso_ref_name_from(src: &Syntax, value: LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_ref_name_from(src, &value, canonical))
    }
    /// `mkVersoLinkUrlFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoLinkUrlFrom", boxed)]
    pub fn mk_verso_link_url_from(src: &Syntax, value: &LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_link_url_from(src, value, canonical))
    }
    /// `mkVersoImageAltFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoImageAltFrom", boxed)]
    pub fn mk_verso_image_alt_from(src: &Syntax, value: &LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_image_alt_from(src, value, canonical))
    }
    /// `mkVersoLinkRefUrlFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoLinkRefUrlFrom", boxed)]
    pub fn mk_verso_link_ref_url_from(src: &Syntax, value: LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_link_ref_url_from(src, &value, canonical))
    }
    /// `mkVersoCodeFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoCodeFrom", boxed)]
    pub fn mk_verso_code_from(src: &Syntax, value: &LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_code_from(src, value.as_str(), canonical))
    }
    /// `mkVersoCodeBlockFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoCodeBlockFrom", boxed)]
    pub fn mk_verso_code_block_from(src: &Syntax, value: &LString, canonical: bool) -> TSyntax {
        ts(super::mk_verso_code_block_from(
            src,
            value.as_str(),
            canonical,
        ))
    }
    /// `mkVersoLinebreakFrom`.
    #[lean_obj::lean_export("Lean.Doc.mkVersoLinebreakFrom", boxed)]
    pub fn mk_verso_linebreak_from(src: &Syntax, canonical: bool) -> TSyntax {
        ts(super::mk_verso_linebreak_from(src, canonical))
    }
    /// `emptyContentInfo` (private).
    #[lean_obj::lean_export("_private.Lean.DocString.View.0.Lean.Doc.emptyContentInfo", boxed)]
    pub fn empty_content_info(tok: &Syntax) -> SourceInfo {
        super::empty_content_info(tok)
    }
    /// `escapeVersoText` (private).
    #[lean_obj::lean_export("_private.Lean.DocString.View.0.Lean.Doc.escapeVersoText", boxed)]
    pub fn escape_verso_text(value: &LString) -> LString {
        ls(&super::escape_verso_text(value.as_str()))
    }
    /// `codeLinesFrom` (private).
    #[lean_obj::lean_export("_private.Lean.DocString.View.0.Lean.Doc.codeLinesFrom", boxed)]
    pub fn code_lines_from(info: SourceInfo, value: &LString) -> LArray<Syntax> {
        LArray::from_vec(super::code_lines_from(&info, value.as_str()))
    }
}

/// The `Coe` instances of `Lean.DocString.View` (spec 002 FR16): each an `import!` pap of its
/// ported method, the constructor. Added in v4.36 (spec 036 FR4).

pub mod coe_constants {
    use lean_obj::{Obj, Value};
    use lean_types::lean::doc_string::view::*;

    mod paps {
        lean_obj::import! {
            pub pap fn text() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeTextViewInlineView___lam__0" / 1;
            pub pap fn emph() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeEmphViewInlineView___lam__0" / 1;
            pub pap fn bold() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeBoldViewInlineView___lam__0" / 1;
            pub pap fn code() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeCodeViewInlineView___lam__0" / 1;
            pub pap fn math() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeMathViewInlineView___lam__0" / 1;
            pub pap fn link() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeLinkViewInlineView___lam__0" / 1;
            pub pap fn image() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeImageViewInlineView___lam__0" / 1;
            pub pap fn footnote() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeFootnoteViewInlineView___lam__0" / 1;
            pub pap fn linebreak() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeLinebreakViewInlineView___lam__0" / 1;
            pub pap fn role() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeRoleViewInlineView___lam__0" / 1;
            pub pap fn para() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeParaViewBlockView___lam__0" / 1;
            pub pap fn unordered_list() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeUnorderedListViewBlockView___lam__0" / 1;
            pub pap fn ordered_list() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeOrderedListViewBlockView___lam__0" / 1;
            pub pap fn desc_list() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeDescListViewBlockView___lam__0" / 1;
            pub pap fn blockquote() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeBlockquoteViewBlockView___lam__0" / 1;
            pub pap fn code_block() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeCodeBlockViewBlockView___lam__0" / 1;
            pub pap fn directive() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeDirectiveViewBlockView___lam__0" / 1;
            pub pap fn command() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeCommandViewBlockView___lam__0" / 1;
            pub pap fn header() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeHeaderViewBlockView___lam__0" / 1;
            pub pap fn link_ref() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeLinkRefViewBlockView___lam__0" / 1;
            pub pap fn footnote_ref() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeFootnoteRefViewBlockView___lam__0" / 1;
            pub pap fn metadata() -> lean_obj::closure::Closure = "l_Lean_Doc_instCoeMetadataViewBlockView___lam__0" / 1;
        }
    }

    /// `instCoeTextViewInlineView`'s method: `.text`.
    #[lean_obj::lean_export("Lean.Doc.instCoeTextViewInlineView._lam_0")]
    pub fn inst_coe_text_lam_0(v: Obj) -> Obj {
        InlineView::text(TextView::from_obj(v)).into_obj()
    }
    /// `instCoeTextViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeTextViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_text() -> Obj {
        paps::text().into_obj()
    }

    /// `instCoeEmphViewInlineView`'s method: `.emph`.
    #[lean_obj::lean_export("Lean.Doc.instCoeEmphViewInlineView._lam_0")]
    pub fn inst_coe_emph_lam_0(v: Obj) -> Obj {
        InlineView::emph(EmphView::from_obj(v)).into_obj()
    }
    /// `instCoeEmphViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeEmphViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_emph() -> Obj {
        paps::emph().into_obj()
    }

    /// `instCoeBoldViewInlineView`'s method: `.bold`.
    #[lean_obj::lean_export("Lean.Doc.instCoeBoldViewInlineView._lam_0")]
    pub fn inst_coe_bold_lam_0(v: Obj) -> Obj {
        InlineView::bold(BoldView::from_obj(v)).into_obj()
    }
    /// `instCoeBoldViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeBoldViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_bold() -> Obj {
        paps::bold().into_obj()
    }

    /// `instCoeCodeViewInlineView`'s method: `.code`.
    #[lean_obj::lean_export("Lean.Doc.instCoeCodeViewInlineView._lam_0")]
    pub fn inst_coe_code_lam_0(v: Obj) -> Obj {
        InlineView::code(CodeView::from_obj(v)).into_obj()
    }
    /// `instCoeCodeViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeCodeViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_code() -> Obj {
        paps::code().into_obj()
    }

    /// `instCoeMathViewInlineView`'s method: `.math`.
    #[lean_obj::lean_export("Lean.Doc.instCoeMathViewInlineView._lam_0")]
    pub fn inst_coe_math_lam_0(v: Obj) -> Obj {
        InlineView::math(MathView::from_obj(v)).into_obj()
    }
    /// `instCoeMathViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeMathViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_math() -> Obj {
        paps::math().into_obj()
    }

    /// `instCoeLinkViewInlineView`'s method: `.link`.
    #[lean_obj::lean_export("Lean.Doc.instCoeLinkViewInlineView._lam_0")]
    pub fn inst_coe_link_lam_0(v: Obj) -> Obj {
        InlineView::link(LinkView::from_obj(v)).into_obj()
    }
    /// `instCoeLinkViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeLinkViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_link() -> Obj {
        paps::link().into_obj()
    }

    /// `instCoeImageViewInlineView`'s method: `.image`.
    #[lean_obj::lean_export("Lean.Doc.instCoeImageViewInlineView._lam_0")]
    pub fn inst_coe_image_lam_0(v: Obj) -> Obj {
        InlineView::image(ImageView::from_obj(v)).into_obj()
    }
    /// `instCoeImageViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeImageViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_image() -> Obj {
        paps::image().into_obj()
    }

    /// `instCoeFootnoteViewInlineView`'s method: `.footnote`.
    #[lean_obj::lean_export("Lean.Doc.instCoeFootnoteViewInlineView._lam_0")]
    pub fn inst_coe_footnote_lam_0(v: Obj) -> Obj {
        InlineView::footnote(FootnoteView::from_obj(v)).into_obj()
    }
    /// `instCoeFootnoteViewInlineView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeFootnoteViewInlineView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_footnote() -> Obj {
        paps::footnote().into_obj()
    }

    /// `instCoeLinebreakViewInlineView`'s method: `.linebreak`.
    #[lean_obj::lean_export("Lean.Doc.instCoeLinebreakViewInlineView._lam_0")]
    pub fn inst_coe_linebreak_lam_0(v: Obj) -> Obj {
        InlineView::linebreak(LinebreakView::from_obj(v)).into_obj()
    }
    /// `instCoeLinebreakViewInlineView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeLinebreakViewInlineView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_linebreak() -> Obj {
        paps::linebreak().into_obj()
    }

    /// `instCoeRoleViewInlineView`'s method: `.role`.
    #[lean_obj::lean_export("Lean.Doc.instCoeRoleViewInlineView._lam_0")]
    pub fn inst_coe_role_lam_0(v: Obj) -> Obj {
        InlineView::role(RoleView::from_obj(v)).into_obj()
    }
    /// `instCoeRoleViewInlineView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeRoleViewInlineView", module = "Lean.DocString.View")]
    pub fn inst_coe_role() -> Obj {
        paps::role().into_obj()
    }

    /// `instCoeParaViewBlockView`'s method: `.para`.
    #[lean_obj::lean_export("Lean.Doc.instCoeParaViewBlockView._lam_0")]
    pub fn inst_coe_para_lam_0(v: Obj) -> Obj {
        BlockView::para(ParaView::from_obj(v)).into_obj()
    }
    /// `instCoeParaViewBlockView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeParaViewBlockView", module = "Lean.DocString.View")]
    pub fn inst_coe_para() -> Obj {
        paps::para().into_obj()
    }

    /// `instCoeUnorderedListViewBlockView`'s method: `.ul`.
    #[lean_obj::lean_export("Lean.Doc.instCoeUnorderedListViewBlockView._lam_0")]
    pub fn inst_coe_unordered_list_lam_0(v: Obj) -> Obj {
        BlockView::ul(UnorderedListView::from_obj(v)).into_obj()
    }
    /// `instCoeUnorderedListViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeUnorderedListViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_unordered_list() -> Obj {
        paps::unordered_list().into_obj()
    }

    /// `instCoeOrderedListViewBlockView`'s method: `.ol`.
    #[lean_obj::lean_export("Lean.Doc.instCoeOrderedListViewBlockView._lam_0")]
    pub fn inst_coe_ordered_list_lam_0(v: Obj) -> Obj {
        BlockView::ol(OrderedListView::from_obj(v)).into_obj()
    }
    /// `instCoeOrderedListViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeOrderedListViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_ordered_list() -> Obj {
        paps::ordered_list().into_obj()
    }

    /// `instCoeDescListViewBlockView`'s method: `.dl`.
    #[lean_obj::lean_export("Lean.Doc.instCoeDescListViewBlockView._lam_0")]
    pub fn inst_coe_desc_list_lam_0(v: Obj) -> Obj {
        BlockView::dl(DescListView::from_obj(v)).into_obj()
    }
    /// `instCoeDescListViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeDescListViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_desc_list() -> Obj {
        paps::desc_list().into_obj()
    }

    /// `instCoeBlockquoteViewBlockView`'s method: `.blockquote`.
    #[lean_obj::lean_export("Lean.Doc.instCoeBlockquoteViewBlockView._lam_0")]
    pub fn inst_coe_blockquote_lam_0(v: Obj) -> Obj {
        BlockView::blockquote(BlockquoteView::from_obj(v)).into_obj()
    }
    /// `instCoeBlockquoteViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeBlockquoteViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_blockquote() -> Obj {
        paps::blockquote().into_obj()
    }

    /// `instCoeCodeBlockViewBlockView`'s method: `.codeblock`.
    #[lean_obj::lean_export("Lean.Doc.instCoeCodeBlockViewBlockView._lam_0")]
    pub fn inst_coe_code_block_lam_0(v: Obj) -> Obj {
        BlockView::codeblock(CodeBlockView::from_obj(v)).into_obj()
    }
    /// `instCoeCodeBlockViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeCodeBlockViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_code_block() -> Obj {
        paps::code_block().into_obj()
    }

    /// `instCoeDirectiveViewBlockView`'s method: `.directive`.
    #[lean_obj::lean_export("Lean.Doc.instCoeDirectiveViewBlockView._lam_0")]
    pub fn inst_coe_directive_lam_0(v: Obj) -> Obj {
        BlockView::directive(DirectiveView::from_obj(v)).into_obj()
    }
    /// `instCoeDirectiveViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeDirectiveViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_directive() -> Obj {
        paps::directive().into_obj()
    }

    /// `instCoeCommandViewBlockView`'s method: `.command`.
    #[lean_obj::lean_export("Lean.Doc.instCoeCommandViewBlockView._lam_0")]
    pub fn inst_coe_command_lam_0(v: Obj) -> Obj {
        BlockView::command(CommandView::from_obj(v)).into_obj()
    }
    /// `instCoeCommandViewBlockView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeCommandViewBlockView", module = "Lean.DocString.View")]
    pub fn inst_coe_command() -> Obj {
        paps::command().into_obj()
    }

    /// `instCoeHeaderViewBlockView`'s method: `.header`.
    #[lean_obj::lean_export("Lean.Doc.instCoeHeaderViewBlockView._lam_0")]
    pub fn inst_coe_header_lam_0(v: Obj) -> Obj {
        BlockView::header(HeaderView::from_obj(v)).into_obj()
    }
    /// `instCoeHeaderViewBlockView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeHeaderViewBlockView", module = "Lean.DocString.View")]
    pub fn inst_coe_header() -> Obj {
        paps::header().into_obj()
    }

    /// `instCoeLinkRefViewBlockView`'s method: `.link_ref`.
    #[lean_obj::lean_export("Lean.Doc.instCoeLinkRefViewBlockView._lam_0")]
    pub fn inst_coe_link_ref_lam_0(v: Obj) -> Obj {
        BlockView::link_ref(LinkRefView::from_obj(v)).into_obj()
    }
    /// `instCoeLinkRefViewBlockView`.
    #[lean_obj::lean_export("Lean.Doc.instCoeLinkRefViewBlockView", module = "Lean.DocString.View")]
    pub fn inst_coe_link_ref() -> Obj {
        paps::link_ref().into_obj()
    }

    /// `instCoeFootnoteRefViewBlockView`'s method: `.footnote_ref`.
    #[lean_obj::lean_export("Lean.Doc.instCoeFootnoteRefViewBlockView._lam_0")]
    pub fn inst_coe_footnote_ref_lam_0(v: Obj) -> Obj {
        BlockView::footnote_ref(FootnoteRefView::from_obj(v)).into_obj()
    }
    /// `instCoeFootnoteRefViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeFootnoteRefViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_footnote_ref() -> Obj {
        paps::footnote_ref().into_obj()
    }

    /// `instCoeMetadataViewBlockView`'s method: `.metadata`.
    #[lean_obj::lean_export("Lean.Doc.instCoeMetadataViewBlockView._lam_0")]
    pub fn inst_coe_metadata_lam_0(v: Obj) -> Obj {
        BlockView::metadata(MetadataView::from_obj(v)).into_obj()
    }
    /// `instCoeMetadataViewBlockView`.
    #[lean_obj::lean_export(
        "Lean.Doc.instCoeMetadataViewBlockView",
        module = "Lean.DocString.View"
    )]
    pub fn inst_coe_metadata() -> Obj {
        paps::metadata().into_obj()
    }
}

/// The getters of `Lean.DocString.View` (docstring track): each view's syntax, its text through
/// the Syntax getters, and the `view` functions of Verso inlines and blocks.
pub mod getters {
    use super::super::doc_syntax::entries as syn;
    use lean_obj::{LArray, LString, Nat};
    use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi as _};
    use lean_types::lean::doc_string::view::*;

    /// `ArgView.stx`.
    #[lean_obj::lean_export("Lean.Doc.ArgView.stx", boxed)]
    pub fn arg_view_stx(v: &ArgView) -> TSyntax {
        match v.view() {
            ArgViewView::Anon { stx, .. }
            | ArgViewView::Named { stx, .. }
            | ArgViewView::Flag { stx, .. } => stx.clone(),
            ArgViewView::_Phantom(..) => unreachable!(),
        }
    }

    /// `InlineView.stx`.
    #[lean_obj::lean_export("Lean.Doc.InlineView.stx", boxed)]
    pub fn inline_view_stx(v: &InlineView) -> TSyntax {
        match v.view() {
            InlineViewView::Text { view_ } => view_.stx().clone(),
            InlineViewView::Emph { view_ } => view_.stx().clone(),
            InlineViewView::Bold { view_ } => view_.stx().clone(),
            InlineViewView::Code { view_ } => view_.stx().clone(),
            InlineViewView::Math { view_ } => view_.stx().clone(),
            InlineViewView::Link { view_ } => view_.stx().clone(),
            InlineViewView::Image { view_ } => view_.stx().clone(),
            InlineViewView::Footnote { view_ } => view_.stx().clone(),
            InlineViewView::Linebreak { view_ } => view_.stx().clone(),
            InlineViewView::Role { view_ } => view_.stx().clone(),
            InlineViewView::_Phantom(..) => unreachable!(),
        }
    }

    /// `BlockView.stx`.
    #[lean_obj::lean_export("Lean.Doc.BlockView.stx", boxed)]
    pub fn block_view_stx(v: &BlockView) -> TSyntax {
        match v.view() {
            BlockViewView::Para { view_ } => view_.stx().clone(),
            BlockViewView::Ul { view_ } => view_.stx().clone(),
            BlockViewView::Ol { view_ } => view_.stx().clone(),
            BlockViewView::Dl { view_ } => view_.stx().clone(),
            BlockViewView::Blockquote { view_ } => view_.stx().clone(),
            BlockViewView::Codeblock { view_ } => view_.stx().clone(),
            BlockViewView::Directive { view_ } => view_.stx().clone(),
            BlockViewView::Command { view_ } => view_.stx().clone(),
            BlockViewView::Header { view_ } => view_.stx().clone(),
            BlockViewView::LinkRef { view_ } => view_.stx().clone(),
            BlockViewView::FootnoteRef { view_ } => view_.stx().clone(),
            BlockViewView::Metadata { view_ } => view_.stx().clone(),
            BlockViewView::_Phantom(..) => unreachable!(),
        }
    }

    /// `TextView.getVersoText`.
    #[lean_obj::lean_export("Lean.Doc.TextView.getVersoText", boxed)]
    pub fn text_view_get_verso_text(v: &TextView) -> LString {
        syn::get_verso_text(v.content())
    }
    /// `TextView.getVersoTextSource`.
    #[lean_obj::lean_export("Lean.Doc.TextView.getVersoTextSource", boxed)]
    pub fn text_view_get_verso_text_source(v: &TextView) -> LString {
        syn::get_verso_text_source(v.content())
    }
    /// `CodeView.getVersoCode`.
    #[lean_obj::lean_export("Lean.Doc.CodeView.getVersoCode", boxed)]
    pub fn code_view_get_verso_code(v: &CodeView) -> LString {
        syn::get_verso_code(v.content())
    }
    /// `MathView.getVersoCode`.
    #[lean_obj::lean_export("Lean.Doc.MathView.getVersoCode", boxed)]
    pub fn math_view_get_verso_code(v: &MathView) -> LString {
        code_view_get_verso_code(v.code())
    }
    /// `ImageView.getAlt`.
    #[lean_obj::lean_export("Lean.Doc.ImageView.getAlt", boxed)]
    pub fn image_view_get_alt(v: &ImageView) -> LString {
        syn::get_verso_image_alt(v.alt())
    }
    /// `FootnoteView.getName`.
    #[lean_obj::lean_export("Lean.Doc.FootnoteView.getName", boxed)]
    pub fn footnote_view_get_name(v: &FootnoteView) -> LString {
        syn::get_verso_ref_name(v.name())
    }
    /// `CodeBlockView.getVersoCodeBlock`.
    #[lean_obj::lean_export("Lean.Doc.CodeBlockView.getVersoCodeBlock", boxed)]
    pub fn code_block_view_get_verso_code_block(v: &CodeBlockView) -> LString {
        syn::get_verso_code_block(v.content())
    }
    /// `LinkRefView.getName`.
    #[lean_obj::lean_export("Lean.Doc.LinkRefView.getName", boxed)]
    pub fn link_ref_view_get_name(v: &LinkRefView) -> LString {
        syn::get_verso_ref_name(v.name())
    }
    /// `LinkRefView.getUrl`.
    #[lean_obj::lean_export("Lean.Doc.LinkRefView.getUrl", boxed)]
    pub fn link_ref_view_get_url(v: &LinkRefView) -> LString {
        syn::get_verso_link_ref_url(v.url())
    }
    /// `FootnoteRefView.getName`.
    #[lean_obj::lean_export("Lean.Doc.FootnoteRefView.getName", boxed)]
    pub fn footnote_ref_view_get_name(v: &FootnoteRefView) -> LString {
        syn::get_verso_ref_name(v.name())
    }

    /// `MetadataView.fields`: the contents' separated arguments.
    #[lean_obj::lean_export("Lean.Doc.MetadataView.fields", boxed)]
    pub fn metadata_view_fields(v: &MetadataView) -> LArray<TSyntax> {
        let first = slean_init::core_data::init::prelude::syntax_get_arg(
            v.contents().raw(),
            &Nat::small(0),
        );
        let args: Vec<Syntax> =
            slean_init::core_data::init::meta::defs::syntax_get_sep_args(&first)
                .iter()
                .cloned()
                .collect();
        LArray::from_vec(args.into_iter().map(TSyntax::mk).collect())
    }

    /// `VersoInline.view stx`: its view, `default` when it is malformed.
    #[lean_obj::lean_export("Lean.Doc.VersoInline.view")]
    pub fn verso_inline_view(stx: TSyntax) -> InlineView {
        super::inline_view_of(stx.raw()).unwrap_or_else(|| {
            crate::lean_globals::lean::doc_string::view::INST_INHABITED_INLINE_VIEW_DEFAULT
                .get()
                .clone()
        })
    }

    /// `VersoBlock.view stx`: its view, `default` when it is malformed.
    #[lean_obj::lean_export("Lean.Doc.VersoBlock.view")]
    pub fn verso_block_view(stx: TSyntax) -> BlockView {
        super::block_view_of(stx.raw()).unwrap_or_else(|| {
            crate::lean_globals::lean::doc_string::view::INST_INHABITED_BLOCK_VIEW_DEFAULT
                .get()
                .clone()
        })
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.UnorderedListItemView.of._closed_5._boxed_const_1", module = "Lean.DocString.View")] pub c_l_lean_doc_unorderedlistitemview_of_closed_5_boxed_const_1 "Lean.Doc.UnorderedListItemView.of._closed_5._boxed_const_1" = { let x_1 = 43u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.UnorderedListItemView.of._closed_6._boxed_const_1", module = "Lean.DocString.View")] pub c_l_lean_doc_unorderedlistitemview_of_closed_6_boxed_const_1 "Lean.Doc.UnorderedListItemView.of._closed_6._boxed_const_1" = { let x_1 = 45u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Doc.UnorderedListItemView.of._closed_7._boxed_const_1", module = "Lean.DocString.View")] pub c_l_lean_doc_unorderedlistitemview_of_closed_7_boxed_const_1 "Lean.Doc.UnorderedListItemView.of._closed_7._boxed_const_1" = { let x_1 = 42u32; boxed(x_1 as usize) } }
}
