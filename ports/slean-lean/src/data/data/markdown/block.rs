//! Lean/Data/Markdown/Block.lean (Lean v4.37.0, Apache 2.0): columns of indentation, the kinds
//! of lists and fences, verbatim lines and the extent of a block. The types' derived instances and
//! eliminators are lean-types' derives (slean-lean's `derived` line); here are the `Inhabited`
//! defaults that read the slice and the constructor indices (`ctorIdx._impl`).

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::data::string::defs::{Slice, SlicePos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::OfNatApi;
use lean_types::init::prelude::{Inhabited, OfNat};
use lean_types::lean::data::markdown::block::ColumnsApi;
use lean_types::lean::data::markdown::block::RawApi;
use lean_types::lean::data::markdown::block::VerbatimLineApi;
use lean_types::lean::data::markdown::block::{
    Block, BlockView, BulletKind, Columns, FenceChar, ListKind, ListKindView, OrderedDelim, Raw,
    VerbatimLine,
};
use lean_types::lean::data::markdown::inline::LinkTitleApi;
use lean_types::lean::data::markdown::inline::RefDefApi;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, Option as LOption, OptionApi};
use slean_init::core_data::init::data::string::defs::push_n;

use crate::data::data::markdown::{inline, inline_source, lines};

fn nat(n: usize) -> Nat {
    Nat::small(n)
}

/// The constructor index of a value of an inductive type (`getObjTagNat`): a nullary
/// constructor is the scalar of its index, the others an object of that tag.
pub(crate) fn ctor_idx(o: &Obj) -> Nat {
    nat(o
        .unbox()
        .unwrap_or_else(|| usize::from(o.tag().expect("a constructor"))))
}

/// Takes object field `i` out of the constructor `o` (copied first when shared), so that an
/// array it holds is extended in place when nothing else holds it.
pub(crate) fn take_field(o: &mut Obj, i: usize) -> Obj {
    o.make_mut().expect("a constructor").take(i)
}

/// `Columns.instOfNat`: `⟨n⟩`.
#[lean_obj::lean_export("Lean.Markdown.Columns.instOfNat", boxed)]
pub fn columns_inst_of_nat(n: &Nat) -> OfNat<Columns> {
    OfNat::mk(Columns::mk(n.clone()))
}

/// `instDecidableEqColumns a b`: the derived `DecidableEq Columns`, which compiles to a function
/// of its own (`DecidableEq α` is a function type, so the derive, which writes
/// `instDecidableEqColumns.decEq`, writes no instance).
#[lean_obj::lean_export("Lean.Markdown.instDecidableEqColumns", boxed)]
pub fn inst_decidable_eq_columns(a: &Columns, b: &Columns) -> bool {
    a.count() == b.count()
}

/// `Columns.instDecidableLe a b`: `a.count ≤ b.count`.
#[lean_obj::lean_export("Lean.Markdown.Columns.instDecidableLe", boxed)]
pub fn columns_inst_decidable_le(a: &Columns, b: &Columns) -> bool {
    a.count() <= b.count()
}

/// `Columns.instDecidableLt a b`: `a.count < b.count`, compiled as `a.count + 1 ≤ b.count`.
#[lean_obj::lean_export("Lean.Markdown.Columns.instDecidableLt", boxed)]
pub fn columns_inst_decidable_lt(a: &Columns, b: &Columns) -> bool {
    a.count().add(&nat(1)) <= *b.count()
}

/// `Columns.space c`: the columns after a space.
#[lean_obj::lean_export("Lean.Markdown.Columns.space", boxed)]
pub fn columns_space(c: &Columns) -> Columns {
    Columns::mk(c.count().add(&nat(1)))
}

/// `Columns.tabWidth c`: the columns up to the next tab stop, `4 - c % 4`.
#[lean_obj::lean_export("Lean.Markdown.Columns.tabWidth", boxed)]
pub fn columns_tab_width(c: &Columns) -> Columns {
    Columns::mk(nat(4).sub(&c.count().modulo(&nat(4))))
}

/// `Columns.tab c`: the columns after a tab, the next tab stop.
#[lean_obj::lean_export("Lean.Markdown.Columns.tab", boxed)]
pub fn columns_tab(c: &Columns) -> Columns {
    Columns::mk(c.count().add(columns_tab_width(c).count()))
}

/// `FenceChar.ofChar? c`: the fence of `` ` `` or `~`.
#[lean_obj::lean_export("Lean.Markdown.FenceChar.ofChar?", boxed)]
pub fn fence_char_of_char_q(c: char) -> LOption<Boxed<FenceChar>> {
    match c {
        '`' => LOption::some(Boxed::new(FenceChar::Backtick)),
        '~' => LOption::some(Boxed::new(FenceChar::Tilde)),
        _ => LOption::none(),
    }
}

/// `FenceChar.toChar f`: the fence's character.
#[lean_obj::lean_export("Lean.Markdown.FenceChar.toChar", boxed, repr(x0 = u8))]
pub fn fence_char_to_char(f: FenceChar) -> char {
    match f {
        FenceChar::Backtick => '`',
        FenceChar::Tilde => '~',
    }
}

/// `VerbatimLine.text line`: `leadingSpaces` spaces, then the source.
#[lean_obj::lean_export("Lean.Markdown.VerbatimLine.text", boxed)]
pub fn verbatim_line_text(s: &Slice, line: VerbatimLine) -> LString {
    let mut text = String::new();
    push_n(&mut text, ' ', line.leading_spaces());
    text.push_str(lines::subslice_copy(s, line.source()).as_str());
    LString::new(&text)
}

/// `ListKind.sameKind a b`: bullets of the same character, or ordered markers of the same
/// delimiter.
#[lean_obj::lean_export("Lean.Markdown.ListKind.sameKind", boxed)]
pub fn list_kind_same_kind(a: &ListKind, b: &ListKind) -> bool {
    match (a.view(), b.view()) {
        (ListKindView::Bullet { kind: x }, ListKindView::Bullet { kind: y }) => x == y,
        (ListKindView::Ordered { delim: x, .. }, ListKindView::Ordered { delim: y, .. }) => x == y,
        _ => false,
    }
}

/// The subslice from the start of `first` to the end of `last` (`span`).
fn span(s: &Slice, first: &Subslice, last: &Subslice) -> Subslice {
    lines::span(s, first.clone(), last.clone())
}

/// `span? rs`: from the start of the first subslice to the end of the last, `none` for none.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Block.0.Lean.Markdown.span?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn span_q(s: &Slice, rs: &LArray<Subslice>) -> LOption<Subslice> {
    match (rs.as_slice().first(), rs.as_slice().last()) {
        (Some(first), Some(last)) => LOption::some(span(s, first, last)),
        _ => LOption::none(),
    }
}

/// `VerbatimLine.span? lines`: from the start of the first line to the end of the last.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Block.0.Lean.Markdown.VerbatimLine.span?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn verbatim_line_span_q(s: &Slice, lines: &LArray<VerbatimLine>) -> LOption<Subslice> {
    match (lines.as_slice().first(), lines.as_slice().last()) {
        (Some(first), Some(last)) => LOption::some(span(s, first.source(), last.source())),
        _ => LOption::none(),
    }
}

/// `subsliceClamped a b`.
fn clamped(s: &Slice, a: &SlicePos, b: &SlicePos) -> Subslice {
    lines::subslice_clamped(s, a.clone(), b.clone())
}

/// `span? (children.filterMap Block.extent?)`.
fn children_span(s: &Slice, children: &LArray<Block>) -> LOption<Subslice> {
    let extents: Vec<Subslice> = children
        .iter()
        .filter_map(|b| block_extent_q(s, b.clone()).get().cloned())
        .collect();
    span_q(s, &LArray::from_vec(extents))
}

/// `Block.extent? b`: the whole block, from its first delimiter to the end of its last line.
#[lean_obj::lean_export("Lean.Markdown.Block.extent?", boxed)]
pub fn block_extent_q(s: &Slice, b: Block) -> LOption<Subslice> {
    let end = |r: &Subslice| r.end_exclusive().clone();
    match b.view() {
        BlockView::Paragraph { content } => inline::inline_extent_of_q(s, content),
        BlockView::AtxHeading {
            hashes,
            content,
            close_hashes_q,
            ..
        } => {
            let stop = match close_hashes_q.get() {
                Some(c) => Some(end(c)),
                None => inline::inline_extent_of_q(s, content).get().map(end),
            };
            let stop = stop.unwrap_or_else(|| end(hashes));
            LOption::some(clamped(s, hashes.start_inclusive(), &stop))
        }
        BlockView::SetextHeading {
            content, underline, ..
        } => {
            let start = match inline::inline_extent_of_q(s, content).get() {
                Some(r) => r.start_inclusive().clone(),
                None => underline.start_inclusive().clone(),
            };
            LOption::some(clamped(s, &start, underline.end_exclusive()))
        }
        BlockView::FencedCode {
            open_fence,
            close_fence_q,
            lines,
            ..
        } => {
            let stop = match close_fence_q.get() {
                Some(c) => Some(end(c)),
                None => lines.as_slice().last().map(|l| end(l.source())),
            };
            let stop = stop.unwrap_or_else(|| end(open_fence));
            LOption::some(clamped(s, open_fence.start_inclusive(), &stop))
        }
        BlockView::IndentedCode { lines } | BlockView::Html { lines } => {
            verbatim_line_span_q(s, lines)
        }
        BlockView::Blockquote { markers, children } => {
            let (Some(first), Some(last)) = (markers.as_slice().first(), markers.as_slice().last())
            else {
                return LOption::none();
            };
            let stop = match children_span(s, children).get() {
                // `max last.endExclusive r.endExclusive`.
                Some(r)
                    if lines::pos_offset(r.end_exclusive())
                        > lines::pos_offset(last.end_exclusive()) =>
                {
                    end(r)
                }
                _ => end(last),
            };
            LOption::some(clamped(s, first.start_inclusive(), &stop))
        }
        BlockView::List { items, .. } => children_span(s, items),
        BlockView::ListItem { marker, children } => {
            let stop = match children_span(s, children).get() {
                Some(r) => end(r),
                None => end(marker),
            };
            LOption::some(clamped(s, marker.start_inclusive(), &stop))
        }
        BlockView::LinkRefDef { m } => {
            let stop = match m.title_q().get() {
                Some(t) => end(t.closer()),
                None => end(&inline::link_destination_extent(s, m.destination().clone())),
            };
            LOption::some(clamped(s, m.open_bracket().start_inclusive(), &stop))
        }
        BlockView::ThematicBreak { line } => LOption::some(line.clone()),
        BlockView::_Phantom(never, _) => match never {},
    }
}

/// The default subslice of `s`, its end position twice (`String.Slice.Subslice`'s
/// `Inhabited`).
pub(crate) fn default_subslice(s: &Slice) -> Subslice {
    let end = lines::pos_at(lines::slice_bytes(s).len());
    Subslice::mk(end.clone(), end)
}

/// `Block.instInhabitedRaw`'s default: a paragraph of the default line.
#[lean_obj::lean_export("Lean.Markdown.Block.instInhabitedRaw.default", boxed)]
pub fn block_inst_inhabited_raw_default(s: &Slice) -> Raw {
    let lines = lines::lines_singleton(s, default_subslice(s));
    Raw::paragraph(inline_source::inline_source_of_lines(s, lines))
}

/// `Block.instInhabitedRaw`: its default.
#[lean_obj::lean_export("Lean.Markdown.Block.instInhabitedRaw", boxed)]
pub fn block_inst_inhabited_raw(s: &Slice) -> Inhabited<Raw> {
    Inhabited::mk(block_inst_inhabited_raw_default(s))
}

/// `instInhabitedVerbatimLine`'s default: the default subslice, no leading spaces.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedVerbatimLine.default", boxed)]
pub fn inst_inhabited_verbatim_line_default(s: &Slice) -> VerbatimLine {
    VerbatimLine::mk(default_subslice(s), nat(0))
}

/// `instInhabitedVerbatimLine`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedVerbatimLine", boxed)]
pub fn inst_inhabited_verbatim_line(s: &Slice) -> Inhabited<VerbatimLine> {
    Inhabited::mk(inst_inhabited_verbatim_line_default(s))
}

/// `BulletKind.ctorIdx._impl`.
#[lean_obj::lean_export("Lean.Markdown.BulletKind.ctorIdx._impl", boxed, repr(x0 = u8))]
pub fn bullet_kind_ctor_idx_impl(x: BulletKind) -> Nat {
    nat(x as usize)
}

/// `OrderedDelim.ctorIdx._impl`.
#[lean_obj::lean_export("Lean.Markdown.OrderedDelim.ctorIdx._impl", boxed, repr(x0 = u8))]
pub fn ordered_delim_ctor_idx_impl(x: OrderedDelim) -> Nat {
    nat(x as usize)
}

/// `FenceChar.ctorIdx._impl`.
#[lean_obj::lean_export("Lean.Markdown.FenceChar.ctorIdx._impl", boxed, repr(x0 = u8))]
pub fn fence_char_ctor_idx_impl(x: FenceChar) -> Nat {
    nat(x as usize)
}

/// `ListKind.ctorIdx._impl`.
#[lean_obj::lean_export("Lean.Markdown.ListKind.ctorIdx._impl", boxed)]
pub fn list_kind_ctor_idx_impl(x: &ListKind) -> Nat {
    ctor_idx(x.as_obj())
}

/// `Block.ctorIdx._impl`.
#[lean_obj::lean_export(
    "Lean.Markdown.Block.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn block_ctor_idx_impl(_s: &Slice, x: &Block) -> Nat {
    ctor_idx(x.as_obj())
}

/// `Block.Raw.ctorIdx._impl`.
#[lean_obj::lean_export(
    "Lean.Markdown.Block.Raw.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn block_raw_ctor_idx_impl(_s: &Slice, x: &Raw) -> Nat {
    ctor_idx(x.as_obj())
}

/// This module's closed constants (spec 016): each computed once, on first use, and kept
/// persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_nat_add_boxed_0() -> lean_obj::closure::Closure = "l_Nat_add___boxed" / 2;
        pap fn p_l_nat_sub_boxed_0() -> lean_obj::closure::Closure = "l_Nat_sub___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Markdown.Columns.instAdd", module = "Lean.Data.Markdown.Block")] pub c_l_lean_markdown_columns_instadd "Lean.Markdown.Columns.instAdd" = { obj(p_l_nat_add_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Markdown.Columns.instSub", module = "Lean.Data.Markdown.Block")] pub c_l_lean_markdown_columns_instsub "Lean.Markdown.Columns.instSub" = { obj(p_l_nat_sub_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Markdown.Columns.instLE", module = "Lean.Data.Markdown.Block")] pub c_l_lean_markdown_columns_instle "Lean.Markdown.Columns.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Markdown.Columns.instLT", module = "Lean.Data.Markdown.Block")] pub c_l_lean_markdown_columns_instlt "Lean.Markdown.Columns.instLT" = { boxed(0) } }
}
