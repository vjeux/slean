//! Lean/Data/Markdown/Parser/BlockZipper.lean (Lean v4.37.0, Apache 2.0): the in-progress
//! zipper of the block parser. Its spine holds the open containers, deepest last, each with its
//! closed children; an open leaf may sit at the bottom. Lines change it only at its right-hand
//! edge.
//!
//! As in Lean, an array is taken out of its holder before it is extended (`update_*`,
//! `take_field`), so it is extended in place when nothing else holds it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::data::string::defs::Slice;
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::block::RawApi;
use lean_types::lean::data::markdown::block::{Columns, FenceInfo, ListKind, Raw, VerbatimLine};
use lean_types::lean::data::markdown::lines::Lines;
use lean_types::lean::data::markdown::parser::block_zipper::BlockZipperApi;
use lean_types::lean::data::markdown::parser::block_zipper::OpenContainerApi;
use lean_types::lean::data::markdown::parser::block_zipper::OpenLeafApi;
use lean_types::lean::data::markdown::parser::block_zipper::ZipperFrameApi;
use lean_types::lean::data::markdown::parser::block_zipper::{
    BlockZipper, OpenContainer, OpenLeaf, ZipperFrame,
};
use lean_types::lean::data::markdown::parser::children::ChildrenApi;
use lean_types::lean::data::markdown::parser::children::ClosedItemApi;
use lean_types::lean::data::markdown::parser::children::OpenListApi;
use lean_types::lean::data::markdown::parser::children::{Children, ClosedItem, OpenList};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};

use crate::data::data::markdown::block::{ctor_idx, default_subslice, take_field};
use crate::data::data::markdown::parser::children;
use crate::data::data::markdown::{inline_source, lines};

/// `OpenContainer.blockquote`'s constructor index (`listItem` is 1).
const BLOCKQUOTE: u8 = 0;
/// `OpenContainer.listItem`'s constructor index.
const LIST_ITEM: u8 = 1;
/// `OpenLeaf.paragraph`'s constructor index.
const PARAGRAPH: u8 = 0;
/// `OpenLeaf.fencedCode`'s constructor index.
const FENCED_CODE: u8 = 1;
/// `OpenLeaf.indentedCode`'s constructor index (`html` is 3).
const INDENTED_CODE: u8 = 2;
/// `OpenLeaf.html`'s constructor index.
const HTML: u8 = 3;

/// Whether `o` is a value of constructor `tag` (every constructor of `OpenContainer` and
/// `OpenLeaf` has fields, so its values are objects).
fn is(o: &Obj, tag: u8) -> bool {
    o.tag() == Some(tag)
}

/// `BlockZipper.empty`: only the document root open, no children, no open leaf.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.empty", boxed, red_arg(void), red_arg_boxed)]
pub fn block_zipper_empty(s: &Slice) -> BlockZipper {
    BlockZipper::mk(
        children::children_empty(s),
        LArray::new(),
        LOption::none(),
        LOption::none(),
    )
}

/// `BlockZipper.top? z`: the deepest open container.
#[lean_obj::lean_export(
    "Lean.Markdown.BlockZipper.top?",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn block_zipper_top_q(_s: &Slice, z: &BlockZipper) -> LOption<OpenContainer> {
    LOption::from_option(z.spine().as_slice().last().map(|f| f.container().clone()))
}

/// `BlockZipper.leafToBlock leaf`: an open leaf as its closed block (a fenced code block without
/// its closing fence).
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.leafToBlock", boxed)]
pub fn block_zipper_leaf_to_block(s: &Slice, leaf: OpenLeaf) -> Raw {
    let mut o = leaf.into_obj();
    if is(&o, PARAGRAPH) {
        let lines = Lines::from_obj(take_field(&mut o, 0));
        Raw::paragraph(inline_source::inline_source_of_lines(s, lines))
    } else if is(&o, FENCED_CODE) {
        let info = FenceInfo::from_obj(take_field(&mut o, 0));
        let open_fence = Subslice::from_obj(take_field(&mut o, 1));
        let lines = LArray::from_obj(take_field(&mut o, 2));
        Raw::fenced_code(info, open_fence, LOption::none(), lines)
    } else if is(&o, INDENTED_CODE) {
        Raw::indented_code(LArray::from_obj(take_field(&mut o, 0)))
    } else {
        Raw::html(LArray::from_obj(take_field(&mut o, 0)))
    }
}

/// `modifyChildren z f`: `f` applied to the children of the deepest open container, the
/// document's when none is open.
fn modify_children_with(z: BlockZipper, f: impl FnOnce(Children) -> Children) -> BlockZipper {
    if z.spine().is_empty() {
        return z.update_document(f);
    }
    z.update_spine(|mut spine| {
        let mut m = spine.make_mut();
        let i = m.len() - 1;
        let frame = m.take(i);
        m.set(i, frame.update_children(f));
        spine
    })
}

/// `BlockZipper.modifyChildren z f`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.modifyChildren",
    boxed,
    red_arg(x1, x2)
)]
pub fn block_zipper_modify_children(_s: &Slice, z: BlockZipper, f: Closure) -> BlockZipper {
    modify_children_with(z, |c| Children::from_obj(f.apply1(c.into_obj())))
}

/// `modifyGetChildren z f`: `f` applied to the children of the deepest open container (the
/// document's when none is open), and the value it returns.
fn modify_get_children_with<A>(
    z: BlockZipper,
    f: impl FnOnce(Children) -> (Children, A),
) -> (BlockZipper, A) {
    let mut a = None;
    let z = if z.spine().is_empty() {
        z.update_document(|d| {
            let (d, r) = f(d);
            a = Some(r);
            d
        })
    } else {
        z.update_spine(|mut spine| {
            let mut frame = spine.make_mut().pop().expect("a frame").into_obj();
            let container = OpenContainer::from_obj(take_field(&mut frame, 0));
            let (children, r) = f(Children::from_obj(take_field(&mut frame, 1)));
            a = Some(r);
            spine.push(ZipperFrame::mk(container, children))
        })
    };
    (z, a.expect("f ran"))
}

/// `BlockZipper.modifyGetChildren z f`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.modifyGetChildren",
    erased = [1],
    boxed,
    red_arg(x2, x3)
)]
pub fn block_zipper_modify_get_children(
    _s: &Slice,
    z: BlockZipper,
    f: Closure,
) -> Prod<BlockZipper, Obj> {
    let (z, a) = modify_get_children_with(z, |c| {
        let mut r = f.apply1(c.into_obj());
        (
            Children::from_obj(take_field(&mut r, 0)),
            take_field(&mut r, 1),
        )
    });
    Prod::new(z, a)
}

/// `BlockZipper.pushChild z b`: `b` as the last child of the deepest open container.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.pushChild",
    boxed
)]
pub fn block_zipper_push_child(s: &Slice, z: BlockZipper, b: Raw) -> BlockZipper {
    modify_children_with(z, |c| children::children_push(s, c, b))
}

/// The open leaf, taken out of the zipper (`none` left in its place).
fn take_leaf(z: BlockZipper) -> (BlockZipper, Option<OpenLeaf>) {
    if z.open_leaf_q().get().is_none() {
        return (z, None);
    }
    let mut leaf = None;
    let z = z.update_open_leaf_q(|l| {
        leaf = Some(OpenLeaf::from_obj(take_field(&mut l.into_obj(), 0)));
        LOption::none()
    });
    (z, leaf)
}

/// `BlockZipper.closeLeaf z`: the open leaf, if any, closed into the deepest container.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.closeLeaf", boxed)]
pub fn block_zipper_close_leaf(s: &Slice, z: BlockZipper) -> BlockZipper {
    match take_leaf(z) {
        (z, None) => z,
        (z, Some(leaf)) => block_zipper_push_child(s, z, block_zipper_leaf_to_block(s, leaf)),
    }
}

/// `BlockZipper.listLikeFloor z`: one past the deepest blockquote, `0` when there is none.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.listLikeFloor", boxed)]
pub fn block_zipper_list_like_floor(_s: &Slice, z: &BlockZipper) -> Nat {
    let spine = z.spine().as_slice();
    let i = spine
        .iter()
        .rposition(|f| is(f.container().as_obj(), BLOCKQUOTE));
    Nat::small(i.map_or(0, |i| i + 1))
}

/// `BlockZipper.recordBlankLine z`: a blank line in the deepest open container, remembered with
/// the outermost list it could make loose when that container is list-like.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.recordBlankLine", boxed)]
pub fn block_zipper_record_blank_line(s: &Slice, z: BlockZipper) -> BlockZipper {
    let top_is_list_like = match z.spine().as_slice().last() {
        Some(frame) => {
            is(frame.container().as_obj(), LIST_ITEM)
                || frame.children().pending_list_q().get().is_some()
        }
        None => z.document().pending_list_q().get().is_some(),
    };
    let floor = if top_is_list_like {
        LOption::some(block_zipper_list_like_floor(s, &z))
    } else {
        LOption::none()
    };
    z.with_blank_line_floor_q(floor)
}

/// `BlockZipper.recordContentLine z`: a line that continues the open block; no blank line before
/// it makes a list loose.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.recordContentLine", boxed, red_arg(x1))]
pub fn block_zipper_record_content_line(_s: &Slice, z: BlockZipper) -> BlockZipper {
    z.with_blank_line_floor_q(LOption::none())
}

/// `BlockZipper.markLooseAbove z floor`: the list of the deepest open container loose when that
/// container is a list item at spine index `floor` or deeper.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.markLooseAbove",
    boxed,
    red_arg(x1, x2 borrowed),
    red_arg_boxed
)]
pub fn block_zipper_mark_loose_above(_s: &Slice, z: BlockZipper, floor: &Nat) -> BlockZipper {
    let n = z.spine().len();
    if n == 0 || Nat::small(n - 1) < *floor {
        return z;
    }
    z.update_spine(|mut spine| {
        let mut m = spine.make_mut();
        let frame = m.take(n - 1);
        let frame = if is(frame.container().as_obj(), LIST_ITEM) {
            frame.update_container(|c| {
                let mut o = c.into_obj();
                let list = OpenList::from_obj(take_field(&mut o, 0)).with_loose(true);
                o.make_mut().expect("a constructor").set(0, list.into_obj());
                OpenContainer::from_obj(o)
            })
        } else {
            frame
        };
        m.set(n - 1, frame);
        spine
    })
}

/// `BlockZipper.startBlock z`: a block begins in the deepest open container; a blank line since
/// its previous block makes its list loose.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.startBlock",
    boxed,
    red_arg(x1)
)]
pub fn block_zipper_start_block(s: &Slice, z: BlockZipper) -> BlockZipper {
    let Some(floor) = z.blank_line_floor_q().get().cloned() else {
        return z;
    };
    block_zipper_mark_loose_above(s, z, &floor).with_blank_line_floor_q(LOption::none())
}

/// `BlockZipper.closeContainer z`: the deepest container closed: a blockquote becomes the last
/// child of the container around it, a list item joins its list, which becomes that container's
/// pending list.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.closeContainer", boxed)]
pub fn block_zipper_close_container(s: &Slice, z: BlockZipper) -> BlockZipper {
    let z = block_zipper_close_leaf(s, z);
    if z.spine().is_empty() {
        return z;
    }
    let mut frame = None;
    let z = z.update_spine(|mut spine| {
        frame = spine.make_mut().pop();
        spine
    });
    let mut frame = frame.expect("a frame").into_obj();
    let mut container = take_field(&mut frame, 0);
    let kids = Children::from_obj(take_field(&mut frame, 1));
    let mut kids = children::children_flush_lists(s, kids).into_obj();
    let blocks: LArray<Raw> = LArray::from_obj(take_field(&mut kids, 0));
    if is(&container, BLOCKQUOTE) {
        let markers = LArray::from_obj(take_field(&mut container, 0));
        block_zipper_push_child(s, z, Raw::blockquote(markers, blocks))
    } else {
        let list = OpenList::from_obj(take_field(&mut container, 0));
        let marker = Subslice::from_obj(take_field(&mut container, 1));
        let list = list.update_items(|items| items.push(ClosedItem::mk(marker, blocks)));
        modify_children_with(z, |c| children::children_set_pending_list(s, c, list))
    }
}

/// `BlockZipper.openBlockquote z markers`: a blockquote opened as the last child of the deepest
/// open container, the open leaf closed first.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.openBlockquote", boxed)]
pub fn block_zipper_open_blockquote(
    s: &Slice,
    z: BlockZipper,
    markers: LArray<Subslice>,
) -> BlockZipper {
    let z = block_zipper_start_block(s, block_zipper_close_leaf(s, z));
    let frame = ZipperFrame::mk(
        OpenContainer::blockquote(markers),
        children::children_empty(s),
    );
    z.update_spine(|spine| spine.push(frame))
}

/// `BlockZipper.openItem z kind marker contentColumn`: a list item opened as the last child of the
/// deepest open container. It joins the container's pending list when that list is of its kind,
/// else begins a new list; a blank line before it makes the list it joins loose.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.openItem", boxed)]
pub fn block_zipper_open_item(
    s: &Slice,
    z: BlockZipper,
    kind: ListKind,
    marker: Subslice,
    content_column: Columns,
) -> BlockZipper {
    let z = block_zipper_close_leaf(s, z);
    let (z, list) = modify_get_children_with(z, |c| {
        let mut r = children::children_take_pending_list(s, c, &kind).into_obj();
        let c = Children::from_obj(take_field(&mut r, 0));
        (c, LOption::<OpenList>::from_obj(take_field(&mut r, 1)))
    });
    match list.get() {
        Some(list) => {
            let frame = ZipperFrame::mk(
                OpenContainer::list_item(list.clone(), marker, content_column),
                children::children_empty(s),
            );
            block_zipper_start_block(s, z.update_spine(|spine| spine.push(frame)))
        }
        None => {
            let z = block_zipper_start_block(s, z);
            let list = OpenList::mk(kind, false, LArray::new());
            let frame = ZipperFrame::mk(
                OpenContainer::list_item(list, marker, content_column),
                children::children_empty(s),
            );
            z.update_spine(|spine| spine.push(frame))
        }
    }
}

/// `BlockZipper.openLeaf z l`: `l` the open leaf, the one before closed.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.openLeaf", boxed)]
pub fn block_zipper_open_leaf(s: &Slice, z: BlockZipper, l: OpenLeaf) -> BlockZipper {
    block_zipper_start_block(s, block_zipper_close_leaf(s, z)).with_open_leaf_q(LOption::some(l))
}

/// `BlockZipper.addBlock z b`: a finished block (an ATX heading, …) as a child of the deepest
/// open container, the open leaf closed first.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.addBlock", boxed)]
pub fn block_zipper_add_block(s: &Slice, z: BlockZipper, b: Raw) -> BlockZipper {
    let z = block_zipper_start_block(s, block_zipper_close_leaf(s, z));
    block_zipper_push_child(s, z, b)
}

/// `modifyLeaf z f`: the open leaf replaced by `f` of it, taken out of the zipper first.
fn modify_leaf_with(z: BlockZipper, f: impl FnOnce(OpenLeaf) -> OpenLeaf) -> BlockZipper {
    match take_leaf(z) {
        (z, None) => z,
        (z, Some(leaf)) => z.with_open_leaf_q(LOption::some(f(leaf))),
    }
}

/// `BlockZipper.modifyLeaf z f`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Parser.BlockZipper.0.Lean.Markdown.BlockZipper.modifyLeaf",
    boxed,
    red_arg(x1, x2)
)]
pub fn block_zipper_modify_leaf(_s: &Slice, z: BlockZipper, f: Closure) -> BlockZipper {
    modify_leaf_with(z, |l| OpenLeaf::from_obj(f.apply1(l.into_obj())))
}

/// The leaf with its object field `i` replaced by `f` of it when the leaf is of constructor
/// `tag`, else the leaf as it is.
fn extend_leaf(leaf: OpenLeaf, tag: u8, i: usize, f: impl FnOnce(Obj) -> Obj) -> OpenLeaf {
    if !is(leaf.as_obj(), tag) {
        return leaf;
    }
    let mut o = leaf.into_obj();
    let v = f(take_field(&mut o, i));
    o.make_mut().expect("a constructor").set(i, v);
    OpenLeaf::from_obj(o)
}

/// `v.push line` of an array of verbatim lines.
fn push_line(v: Obj, line: VerbatimLine) -> Obj {
    LArray::<VerbatimLine>::from_obj(v).push(line).into_obj()
}

/// `BlockZipper.extendParagraph z line`: `line` appended to the open paragraph, if any.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.extendParagraph", boxed, red_arg(x1, x2))]
pub fn block_zipper_extend_paragraph(s: &Slice, z: BlockZipper, line: Subslice) -> BlockZipper {
    modify_leaf_with(z, |leaf| {
        extend_leaf(leaf, PARAGRAPH, 0, |lines| {
            lines::lines_push(s, Lines::from_obj(lines), line).into_obj()
        })
    })
}

/// `BlockZipper.extendFencedCode z line`: `line` appended to the open fenced code block, if any.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.extendFencedCode", boxed, red_arg(x1, x2))]
pub fn block_zipper_extend_fenced_code(
    _s: &Slice,
    z: BlockZipper,
    line: VerbatimLine,
) -> BlockZipper {
    modify_leaf_with(z, |leaf| {
        extend_leaf(leaf, FENCED_CODE, 2, |lines| push_line(lines, line))
    })
}

/// `BlockZipper.extendHtml z line`: `line` appended to the open HTML block, if any.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.extendHtml", boxed, red_arg(x1, x2))]
pub fn block_zipper_extend_html(_s: &Slice, z: BlockZipper, line: VerbatimLine) -> BlockZipper {
    modify_leaf_with(z, |leaf| {
        extend_leaf(leaf, HTML, 0, |lines| push_line(lines, line))
    })
}

/// `BlockZipper.closeFencedCode z closeFence`: the open fenced code block closed by its fence.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.closeFencedCode", boxed)]
pub fn block_zipper_close_fenced_code(
    s: &Slice,
    z: BlockZipper,
    close_fence: Subslice,
) -> BlockZipper {
    let is_fence = z
        .open_leaf_q()
        .get()
        .is_some_and(|l| is(l.as_obj(), FENCED_CODE));
    if !is_fence {
        return z;
    }
    let (z, leaf) = take_leaf(z);
    let mut o = leaf.expect("an open leaf").into_obj();
    let info = FenceInfo::from_obj(take_field(&mut o, 0));
    let open_fence = Subslice::from_obj(take_field(&mut o, 1));
    let lines = LArray::from_obj(take_field(&mut o, 2));
    let block = Raw::fenced_code(info, open_fence, LOption::some(close_fence), lines);
    block_zipper_push_child(s, z, block)
}

/// `BlockZipper.indentedCodeAddLine z line`: an indented line appended to the open indented
/// code block, after the pending blank lines.
#[lean_obj::lean_export(
    "Lean.Markdown.BlockZipper.indentedCodeAddLine",
    boxed,
    red_arg(x1, x2)
)]
pub fn block_zipper_indented_code_add_line(
    _s: &Slice,
    z: BlockZipper,
    line: VerbatimLine,
) -> BlockZipper {
    modify_leaf_with(z, |leaf| {
        if !is(leaf.as_obj(), INDENTED_CODE) {
            return leaf;
        }
        let mut o = leaf.into_obj();
        let mut lines = LArray::<VerbatimLine>::from_obj(take_field(&mut o, 0));
        let blanks = LArray::<VerbatimLine>::from_obj(take_field(&mut o, 1));
        for b in blanks.iter() {
            lines = lines.push(b.clone());
        }
        OpenLeaf::indented_code(lines.push(line), LArray::new())
    })
}

/// `BlockZipper.indentedCodeAddBlank z line`: a blank line recorded provisionally in the open
/// indented code block.
#[lean_obj::lean_export(
    "Lean.Markdown.BlockZipper.indentedCodeAddBlank",
    boxed,
    red_arg(x1, x2)
)]
pub fn block_zipper_indented_code_add_blank(
    _s: &Slice,
    z: BlockZipper,
    line: VerbatimLine,
) -> BlockZipper {
    modify_leaf_with(z, |leaf| {
        extend_leaf(leaf, INDENTED_CODE, 1, |blanks| push_line(blanks, line))
    })
}

/// `BlockZipper.pushBlockquoteMarker z i m`: `m` appended to the markers of the blockquote frame
/// at spine index `i`; another frame stays as it is.
#[lean_obj::lean_export(
    "Lean.Markdown.BlockZipper.pushBlockquoteMarker",
    boxed,
    red_arg(x1, x2 borrowed, x3),
    red_arg_boxed
)]
pub fn block_zipper_push_blockquote_marker(
    _s: &Slice,
    z: BlockZipper,
    i: &Nat,
    m: Subslice,
) -> BlockZipper {
    let Some(i) = i.to_small().filter(|&i| i < z.spine().len()) else {
        return z;
    };
    z.update_spine(|mut spine| {
        let mut sp = spine.make_mut();
        let frame = sp.take(i);
        let frame = if is(frame.container().as_obj(), BLOCKQUOTE) {
            frame.update_container(|c| {
                let markers = LArray::<Subslice>::from_obj(take_field(&mut c.into_obj(), 0));
                OpenContainer::blockquote(markers.push(m))
            })
        } else {
            frame
        };
        sp.set(i, frame);
        spine
    })
}

/// `BlockZipper.finalize z`: every container closed down to the document root, whose children
/// are returned.
#[lean_obj::lean_export("Lean.Markdown.BlockZipper.finalize", boxed)]
pub fn block_zipper_finalize(s: &Slice, z: BlockZipper) -> LArray<Raw> {
    let mut z = block_zipper_close_leaf(s, z);
    while !z.spine().is_empty() {
        z = block_zipper_close_container(s, z);
    }
    let document = Children::from_obj(take_field(&mut z.into_obj(), 0));
    let mut document = children::children_flush_lists(s, document).into_obj();
    LArray::from_obj(take_field(&mut document, 0))
}

/// `instInhabitedOpenLeaf`'s default: a paragraph of the default line.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedOpenLeaf.default", boxed)]
pub fn inst_inhabited_open_leaf_default(s: &Slice) -> OpenLeaf {
    OpenLeaf::paragraph(lines::lines_singleton(s, default_subslice(s)))
}

/// `instInhabitedOpenLeaf`: its default.
#[lean_obj::lean_export("Lean.Markdown.instInhabitedOpenLeaf", boxed)]
pub fn inst_inhabited_open_leaf(s: &Slice) -> Inhabited<OpenLeaf> {
    Inhabited::mk(inst_inhabited_open_leaf_default(s))
}

/// `OpenContainer.ctorIdx._impl`.
#[lean_obj::lean_export(
    "Lean.Markdown.OpenContainer.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn open_container_ctor_idx_impl(_s: &Slice, x: &OpenContainer) -> Nat {
    ctor_idx(x.as_obj())
}

/// `OpenLeaf.ctorIdx._impl`.
#[lean_obj::lean_export(
    "Lean.Markdown.OpenLeaf.ctorIdx._impl",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn open_leaf_ctor_idx_impl(_s: &Slice, x: &OpenLeaf) -> Nat {
    ctor_idx(x.as_obj())
}
