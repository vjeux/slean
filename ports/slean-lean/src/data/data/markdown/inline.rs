//! Lean/Data/Markdown/Inline.lean (Lean v4.37.0, Apache 2.0).
//!
//! The inline elements of a parsed Markdown document (each a part of the source slice `s`), the
//! parts of links, and the reference definitions that reference links resolve to.

use crate::data::data::markdown::lines::{
    lines_extent, lines_singleton, lines_text, pos_at, slice_bytes, span, subslice_bytes,
    subslice_clamped, subslice_copy,
};
use crate::data::data::markdown::text::decode_text;
use crate::data::data::markdown::unicode::case_folding::push_case_folded;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::inline::ExternalRefApi;
use lean_types::lean::data::markdown::inline::InlineApi;
use lean_types::lean::data::markdown::inline::InlineCodeContentApi;
use lean_types::lean::data::markdown::inline::LinkDestinationApi;
use lean_types::lean::data::markdown::inline::LinkLabelApi;
use lean_types::lean::data::markdown::inline::LinkTargetApi;
use lean_types::lean::data::markdown::inline::LinkTitleApi;
use lean_types::lean::data::markdown::inline::MathContentApi;
use lean_types::lean::data::markdown::inline::RefDefApi;
use lean_types::lean::data::markdown::inline::RefTargetApi;
use lean_types::lean::data::markdown::inline::ReferenceLinkFormApi;
use lean_types::lean::data::markdown::inline::{
    Inline, InlineCodeContent, InlineView, LinkDestination, LinkLabel, LinkTarget, LinkTargetView,
    LinkTitle, MathContent, RefDef, RefTarget, RefTargetView, ReferenceLinkForm,
    ReferenceLinkFormView,
};
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::lines::LinesApi;
use lean_types::prelude::*;
use slean_init::core_data::init::data::char::basic::char_is_whitespace;

type LOption<T> = lean_types::Option<T>;

/// The text of the subslice `sl` of `s`.
fn text<'a>(s: &'a Slice, sl: &Subslice) -> &'a str {
    std::str::from_utf8(subslice_bytes(s, sl)).unwrap_or("")
}

/// `default : s.Subslice`: the empty subslice at `s.endPos`.
fn default_subslice(s: &Slice) -> Subslice {
    let end = pos_at(slice_bytes(s).len());
    Subslice::mk(end.clone(), end)
}

/// `t.text`: the title that `t` denotes, its backslash escapes and character references decoded.
#[lean_obj::lean_export("Lean.Markdown.LinkTitle.text", boxed)]
pub fn link_title_text(s: &Slice, t: LinkTitle) -> LString {
    decode_text(lines_text(s, t.content().clone(), &LString::new("\n")))
}

/// `d.text`: the URL that `d` denotes, its backslash escapes and character references decoded.
#[lean_obj::lean_export("Lean.Markdown.LinkDestination.text", boxed)]
pub fn link_destination_text(s: &Slice, d: &LinkDestination) -> LString {
    decode_text(subslice_copy(s, d.url()))
}

/// `t.destination`: the destination of a reference target, decoded for a definition of the
/// document.
#[lean_obj::lean_export("Lean.Markdown.RefTarget.destination", boxed)]
pub fn ref_target_destination(s: &Slice, a: &RefTarget) -> LString {
    match a.view() {
        RefTargetView::InDocument { definition } => {
            link_destination_text(s, definition.destination())
        }
        RefTargetView::External { r#ref } => r#ref.destination().clone(),
    }
}

/// `t.title?`: the title of a reference target, if it has one, decoded for a definition of the
/// document.
#[lean_obj::lean_export("Lean.Markdown.RefTarget.title?", boxed)]
pub fn ref_target_title_q(s: &Slice, a: RefTarget) -> LOption<LString> {
    match a.view() {
        RefTargetView::InDocument { definition } => match definition.title_q().get() {
            Some(t) => LOption::some(link_title_text(s, t.clone())),
            None => LOption::none(),
        },
        RefTargetView::External { r#ref } => r#ref.title_q().clone(),
    }
}

/// `content.text`: LaTeX math as one line, the leading spaces and tabs of the lines after the
/// first removed and each line ending a space unless the line already ends with one.
#[lean_obj::lean_export("Lean.Markdown.MathContent.text")]
pub fn math_content_text(s: Slice, content: MathContent) -> LString {
    let lines = content.lines().to_array().as_slice();
    let mut out = String::from(text(&s, &lines[0]));
    for line in &lines[1..] {
        if !out.ends_with(' ') {
            out.push(' ');
        }
        out.push_str(text(&s, line).trim_start_matches([' ', '\t']));
    }
    LString::new(&out)
}

/// `content.text`: the string inline code denotes (CommonMark §6.1), its lines joined by spaces,
/// with one space removed from each end when it begins and ends with a space and is not all
/// spaces.
#[lean_obj::lean_export("Lean.Markdown.InlineCodeContent.text", boxed)]
pub fn inline_code_content_text(s: &Slice, content: InlineCodeContent) -> LString {
    let joined = lines_text(s, content.lines().clone(), &LString::new(" "));
    let t = joined.as_str();
    if t.starts_with(' ') && t.ends_with(' ') && !t.chars().all(|c| c == ' ') {
        LString::new(&t[1..t.len() - 1])
    } else {
        joined
    }
}

/// `d.extent`: the whole destination, with its angle brackets if it has them.
#[lean_obj::lean_export("Lean.Markdown.LinkDestination.extent", boxed, red_arg(x1))]
pub fn link_destination_extent(s: &Slice, d: LinkDestination) -> Subslice {
    match d.angles_q().get() {
        Some(p) => span(s, p.fst().clone(), p.snd().clone()),
        None => d.url().clone(),
    }
}

/// `t.stop?`: the position after the closing delimiter of a link target, if it has one.
#[lean_obj::lean_export(
    "Lean.Markdown.LinkTarget.stop?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn link_target_stop_q(_s: &Slice, a: &LinkTarget) -> LOption<SlicePos> {
    match a.view() {
        LinkTargetView::Inline { close_paren, .. } => {
            LOption::some(close_paren.end_exclusive().clone())
        }
        LinkTargetView::Reference { form, .. } => match form.view() {
            ReferenceLinkFormView::Full { close_bracket, .. }
            | ReferenceLinkFormView::Collapsed { close_bracket, .. } => {
                LOption::some(close_bracket.end_exclusive().clone())
            }
            ReferenceLinkFormView::Shortcut => LOption::none(),
        },
    }
}

/// `t.destinationSource?`: the destination of an inline target, or of the document's definition
/// a reference resolved to; none for an external definition.
#[lean_obj::lean_export("Lean.Markdown.LinkTarget.destinationSource?", boxed, red_arg(x1))]
pub fn link_target_destination_source_q(_s: &Slice, a: LinkTarget) -> LOption<LinkDestination> {
    match a.view() {
        LinkTargetView::Inline { destination, .. } => LOption::some(destination.clone()),
        LinkTargetView::Reference { ref_target, .. } => match ref_target.view() {
            RefTargetView::InDocument { definition } => {
                LOption::some(definition.destination().clone())
            }
            RefTargetView::External { .. } => LOption::none(),
        },
    }
}

/// `t.titleSource?`: the title of an inline target, or of the document's definition a reference
/// resolved to; none for an external definition.
#[lean_obj::lean_export(
    "Lean.Markdown.LinkTarget.titleSource?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn link_target_title_source_q(_s: &Slice, a: &LinkTarget) -> LOption<LinkTitle> {
    match a.view() {
        LinkTargetView::Inline { title_q, .. } => title_q.clone(),
        LinkTargetView::Reference { ref_target, .. } => match ref_target.view() {
            RefTargetView::InDocument { definition } => definition.title_q().clone(),
            RefTargetView::External { .. } => LOption::none(),
        },
    }
}

/// `t.destination`: the destination of the link or image, decoded.
#[lean_obj::lean_export("Lean.Markdown.LinkTarget.destination", boxed)]
pub fn link_target_destination(s: &Slice, a: &LinkTarget) -> LString {
    match a.view() {
        LinkTargetView::Inline { destination, .. } => link_destination_text(s, destination),
        LinkTargetView::Reference { ref_target, .. } => ref_target_destination(s, ref_target),
    }
}

/// `t.title?`: the title of the link or image, if it has one, decoded.
#[lean_obj::lean_export("Lean.Markdown.LinkTarget.title?", boxed)]
pub fn link_target_title_q(s: &Slice, a: LinkTarget) -> LOption<LString> {
    match a.view() {
        LinkTargetView::Inline { title_q, .. } => match title_q.get() {
            Some(t) => LOption::some(link_title_text(s, t.clone())),
            None => LOption::none(),
        },
        LinkTargetView::Reference { ref_target, .. } => ref_target_title_q(s, ref_target.clone()),
    }
}

/// `i.extent`: the whole inline element, from its first to its last character.
#[lean_obj::lean_export("Lean.Markdown.Inline.extent", boxed, red_arg(x1))]
pub fn inline_extent(s: &Slice, a: Inline) -> Subslice {
    match a.view() {
        InlineView::Text { range } | InlineView::SoftBreak { range } => range.clone(),
        InlineView::Entity { range, .. } => range.clone(),
        InlineView::Code {
            open_ticks,
            close_ticks,
            ..
        } => span(s, open_ticks.clone(), close_ticks.clone()),
        InlineView::Italic {
            open_delim,
            close_delim,
            ..
        }
        | InlineView::Bold {
            open_delim,
            close_delim,
            ..
        } => span(s, open_delim.clone(), close_delim.clone()),
        InlineView::Link {
            open_bracket,
            close_bracket,
            target,
            ..
        } => subslice_clamped(
            s,
            open_bracket.start_inclusive().clone(),
            target_stop(s, target, close_bracket),
        ),
        InlineView::Image {
            bang,
            close_bracket,
            target,
            ..
        } => subslice_clamped(
            s,
            bang.start_inclusive().clone(),
            target_stop(s, target, close_bracket),
        ),
        InlineView::HardBreak { marker, newline } => span(s, marker.clone(), newline.clone()),
        InlineView::Autolink {
            open_angle,
            close_angle,
            ..
        } => span(s, open_angle.clone(), close_angle.clone()),
        InlineView::Math {
            open_dollars,
            close_dollars,
            ..
        } => span(s, open_dollars.clone(), close_dollars.clone()),
        InlineView::Html { lines } => lines_extent(s, lines),
        InlineView::Escape { backslash, char } => span(s, backslash.clone(), char.clone()),
    }
}

/// `target.stop?.getD closeBracket.endExclusive`.
fn target_stop(s: &Slice, target: &LinkTarget, close_bracket: &Subslice) -> SlicePos {
    match link_target_stop_q(s, target).get() {
        Some(p) => p.clone(),
        None => close_bracket.end_exclusive().clone(),
    }
}

/// `Inline.extentOf? inlines`: the subslice from the start of the first element to the end of
/// the last, if there are any.
#[lean_obj::lean_export(
    "Lean.Markdown.Inline.extentOf?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn inline_extent_of_q(s: &Slice, inlines: &LArray<Inline>) -> LOption<Subslice> {
    match inlines.as_slice() {
        [] => LOption::none(),
        [first, ..] => {
            let last = &inlines.as_slice()[inlines.len() - 1];
            LOption::some(span(
                s,
                inline_extent(s, first.clone()),
                inline_extent(s, last.clone()),
            ))
        }
    }
}

/// `Inline.plainText inlines`: the plain text of inline content, as for an image's `alt`
/// attribute: markup dropped, line breaks as newlines, raw HTML deleted.
#[lean_obj::lean_export("Lean.Markdown.Inline.plainText", boxed)]
pub fn inline_plain_text(s: Slice, inlines: &LArray<Inline>) -> LString {
    let mut out = String::new();
    push_plain_text(&s, inlines, &mut out);
    LString::new(&out)
}

/// `Inline.plainText.go i`: the plain text of one inline element.
#[lean_obj::lean_export("_private.Lean.Data.Markdown.Inline.0.Lean.Markdown.Inline.plainText.go")]
pub fn inline_plain_text_go(s: Slice, a: Inline) -> LString {
    let mut out = String::new();
    push_plain(&s, &a, &mut out);
    LString::new(&out)
}

/// `Inline.plainText inlines`, appended to `out`.
fn push_plain_text(s: &Slice, inlines: &LArray<Inline>, out: &mut String) {
    for i in inlines.iter() {
        push_plain(s, i, out);
    }
}

/// `Inline.plainText.go i`, appended to `out`.
fn push_plain(s: &Slice, a: &Inline, out: &mut String) {
    match a.view() {
        InlineView::Text { range } => out.push_str(text(s, range)),
        InlineView::Code { content, .. } => {
            out.push_str(inline_code_content_text(s, content.clone()).as_str())
        }
        InlineView::Math { content, .. } => {
            out.push_str(math_content_text(s.clone(), content.clone()).as_str())
        }
        InlineView::Italic { content, .. } | InlineView::Bold { content, .. } => {
            push_plain_text(s, content, out)
        }
        InlineView::Link { text: cs, .. } => push_plain_text(s, cs, out),
        InlineView::Image { alt, .. } => push_plain_text(s, alt, out),
        InlineView::HardBreak { .. } | InlineView::SoftBreak { .. } => out.push('\n'),
        InlineView::Autolink { url, .. } => out.push_str(text(s, url)),
        InlineView::Html { .. } => {}
        InlineView::Escape { char, .. } => out.push_str(text(s, char)),
        InlineView::Entity { value, .. } => out.push_str(value.as_str()),
    }
}

/// `normalizeLabel` on the texts of a label's lines (CommonMark §6.3): each character case
/// folded, internal whitespace (and each line boundary) collapsed to one space, leading and
/// trailing whitespace removed.
fn normalize_texts<'a>(lines: impl Iterator<Item = &'a str>) -> LinkLabel {
    let mut out = LString::new("");
    let mut saw_ws = false;
    let mut saw_non_ws = false;
    for line in lines {
        for c in line.chars() {
            if char_is_whitespace(c) {
                saw_ws = true;
            } else {
                if saw_non_ws && saw_ws {
                    out = out.push(' ');
                }
                out = push_case_folded(out, c);
                saw_ws = false;
                saw_non_ws = true;
            }
        }
        saw_ws = true;
    }
    LinkLabel::mk(out)
}

/// `normalizeLabel lines`: the normalized link label of a label's source lines (CommonMark §6.3).
#[lean_obj::lean_export("Lean.Markdown.normalizeLabel", boxed)]
pub fn normalize_label(s: &Slice, lines: &Lines) -> LinkLabel {
    normalize_texts(lines.to_array().iter().map(|l| text(s, l)))
}

/// `LinkLabel.ofString label`: the normalized form of a label given as a string.
#[lean_obj::lean_export("Lean.Markdown.LinkLabel.ofString")]
pub fn link_label_of_string(label: LString) -> LinkLabel {
    normalize_texts(std::iter::once(label.as_str()))
}

/// `instInhabitedExtensions.default`: no extension enabled.
#[lean_obj::lean_export(
    "Lean.Markdown.instInhabitedExtensions.default",
    module = "Lean.Data.Markdown.Inline"
)]
pub fn inst_inhabited_extensions_default() -> bool {
    false
}

/// `instInhabitedExtensions`: its default (a one-field class is its field).
#[lean_obj::lean_export(
    "Lean.Markdown.instInhabitedExtensions",
    module = "Lean.Data.Markdown.Inline"
)]
pub fn inst_inhabited_extensions() -> bool {
    inst_inhabited_extensions_default()
}

/// `instInhabitedLinkTitle.default`: the title with the empty subslice at `s.endPos` as its
/// opener, content line and closer.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkTitle.default")]
pub fn inst_inhabited_link_title_default(s: Slice) -> LinkTitle {
    let d = default_subslice(&s);
    LinkTitle::mk(d.clone(), lines_singleton(&s, d.clone()), d)
}

/// `instInhabitedLinkTitle`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkTitle")]
pub fn inst_inhabited_link_title(s: Slice) -> Inhabited<LinkTitle> {
    Inhabited::mk(inst_inhabited_link_title_default(s))
}

/// `instInhabitedLinkDestination.default`: the destination without angle brackets whose URL is
/// the empty subslice at `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkDestination.default", boxed)]
pub fn inst_inhabited_link_destination_default(s: &Slice) -> LinkDestination {
    LinkDestination::mk(LOption::none(), default_subslice(s))
}

/// `instInhabitedLinkDestination`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkDestination", boxed)]
pub fn inst_inhabited_link_destination(s: &Slice) -> Inhabited<LinkDestination> {
    Inhabited::mk(inst_inhabited_link_destination_default(s))
}

/// `instInhabitedRefDef.default`: every part the empty subslice at `s.endPos`, the default
/// destination and no title.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedRefDef.default", boxed)]
pub fn inst_inhabited_ref_def_default(s: &Slice) -> RefDef {
    let d = default_subslice(s);
    RefDef::mk(
        d.clone(),
        lines_singleton(s, d.clone()),
        d.clone(),
        d,
        inst_inhabited_link_destination_default(s),
        LOption::none(),
    )
}

/// `instInhabitedRefDef`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedRefDef", boxed)]
pub fn inst_inhabited_ref_def(s: &Slice) -> Inhabited<RefDef> {
    Inhabited::mk(inst_inhabited_ref_def_default(s))
}

/// `instInhabitedRefTarget.default`: the default definition of the document.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedRefTarget.default", boxed)]
pub fn inst_inhabited_ref_target_default(s: &Slice) -> RefTarget {
    RefTarget::in_document(inst_inhabited_ref_def_default(s))
}

/// `instInhabitedRefTarget`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedRefTarget", boxed)]
pub fn inst_inhabited_ref_target(s: &Slice) -> Inhabited<RefTarget> {
    Inhabited::mk(inst_inhabited_ref_target_default(s))
}

/// `instInhabitedReferenceLinkForm.default`: the full form, both brackets the empty subslice at
/// `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedReferenceLinkForm.default", boxed)]
pub fn inst_inhabited_reference_link_form_default(s: &Slice) -> ReferenceLinkForm {
    let d = default_subslice(s);
    ReferenceLinkForm::full(d.clone(), d)
}

/// `instInhabitedReferenceLinkForm`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedReferenceLinkForm", boxed)]
pub fn inst_inhabited_reference_link_form(s: &Slice) -> Inhabited<ReferenceLinkForm> {
    Inhabited::mk(inst_inhabited_reference_link_form_default(s))
}

/// `instInhabitedLinkTarget.default`: the inline target, both parentheses the empty subslice at
/// `s.endPos`, the default destination and no title.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkTarget.default", boxed)]
pub fn inst_inhabited_link_target_default(s: &Slice) -> LinkTarget {
    let d = default_subslice(s);
    LinkTarget::inline(
        d.clone(),
        inst_inhabited_link_destination_default(s),
        d,
        LOption::none(),
    )
}

/// `instInhabitedLinkTarget`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedLinkTarget", boxed)]
pub fn inst_inhabited_link_target(s: &Slice) -> Inhabited<LinkTarget> {
    Inhabited::mk(inst_inhabited_link_target_default(s))
}

/// `instInhabitedInlineCodeContent.default`: one line, the empty subslice at `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineCodeContent.default", boxed)]
pub fn inst_inhabited_inline_code_content_default(s: &Slice) -> InlineCodeContent {
    InlineCodeContent::mk(lines_singleton(s, default_subslice(s)))
}

/// `instInhabitedInlineCodeContent`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInlineCodeContent", boxed)]
pub fn inst_inhabited_inline_code_content(s: &Slice) -> Inhabited<InlineCodeContent> {
    Inhabited::mk(inst_inhabited_inline_code_content_default(s))
}

/// `instInhabitedMathContent.default`: one line, the empty subslice at `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedMathContent.default", boxed)]
pub fn inst_inhabited_math_content_default(s: &Slice) -> MathContent {
    MathContent::mk(lines_singleton(s, default_subslice(s)))
}

/// `instInhabitedMathContent`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedMathContent", boxed)]
pub fn inst_inhabited_math_content(s: &Slice) -> Inhabited<MathContent> {
    Inhabited::mk(inst_inhabited_math_content_default(s))
}

/// `instInhabitedInline.default`: the text that is the empty subslice at `s.endPos`.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInline.default", boxed)]
pub fn inst_inhabited_inline_default(s: &Slice) -> Inline {
    Inline::text(default_subslice(s))
}

/// `instInhabitedInline`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedInline", boxed)]
pub fn inst_inhabited_inline(s: &Slice) -> Inhabited<Inline> {
    Inhabited::mk(inst_inhabited_inline_default(s))
}

/// The constructor index of an inductive value (`getObjTagNat`): a constructor object's tag, a
/// nullary constructor's boxed index.
fn ctor_idx(x: &lean_obj::Obj) -> Nat {
    Nat::small(
        x.unbox()
            .unwrap_or_else(|| usize::from(x.tag().unwrap_or(0))),
    )
}

/// `Inline.ctorIdx`: the index of the element's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.Inline.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn inline_ctor_idx_impl(_s: &Slice, x: &Inline) -> Nat {
    ctor_idx(x.as_obj())
}

/// `LinkTarget.ctorIdx`: the index of the target's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.LinkTarget.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn link_target_ctor_idx_impl(_s: &Slice, x: &LinkTarget) -> Nat {
    ctor_idx(x.as_obj())
}

/// `RefTarget.ctorIdx`: the index of the target's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.RefTarget.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn ref_target_ctor_idx_impl(_s: &Slice, x: &RefTarget) -> Nat {
    ctor_idx(x.as_obj())
}

/// `ReferenceLinkForm.ctorIdx`: the index of the form's constructor.
#[lean_obj::lean_export(
    "Lean.Markdown.ReferenceLinkForm.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn reference_link_form_ctor_idx_impl(_s: &Slice, x: &ReferenceLinkForm) -> Nat {
    ctor_idx(x.as_obj())
}
