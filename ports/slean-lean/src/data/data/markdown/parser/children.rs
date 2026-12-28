//! Lean/Data/Markdown/Parser/Children.lean (Lean v4.37.0, Apache 2.0): the closed children of a
//! container while the block structure is parsed. A list whose last item has closed may still
//! receive another item, so it stays apart, as the pending list, until a block follows it.

use lean_obj::LArray;
use lean_types::init::core::EmptyCollection;
use lean_types::init::core::EmptyCollectionApi;
use lean_types::init::data::string::defs::Slice;
use lean_types::init::prelude::Inhabited;
use lean_types::lean::data::markdown::block::RawApi;
use lean_types::lean::data::markdown::block::{ListKind, Raw};
use lean_types::lean::data::markdown::parser::children::ChildrenApi;
use lean_types::lean::data::markdown::parser::children::ClosedItemApi;
use lean_types::lean::data::markdown::parser::children::OpenListApi;
use lean_types::lean::data::markdown::parser::children::{Children, OpenList};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, Prod, ProdApi};

/// `Children.empty`: no children.
#[lean_obj::lean_export("Lean.Markdown.Children.empty", boxed, red_arg(void), red_arg_boxed)]
pub fn children_empty(_s: &Slice) -> Children {
    Children::mk(LArray::new(), LOption::none())
}

/// `Children.instEmptyCollection`: `empty`.
#[lean_obj::lean_export(
    "Lean.Markdown.Children.instEmptyCollection",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn children_inst_empty_collection(s: &Slice) -> EmptyCollection<Children> {
    EmptyCollection::mk(children_empty(s))
}

/// `Children.instInhabited`: `empty`.
#[lean_obj::lean_export(
    "Lean.Markdown.Children.instInhabited",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn children_inst_inhabited(s: &Slice) -> Inhabited<Children> {
    Inhabited::mk(children_empty(s))
}

/// `Children.flushLists c`: the pending list, if there is one, finished as the last block (tight
/// unless loose), its closed items as `listItem` blocks.
#[lean_obj::lean_export("Lean.Markdown.Children.flushLists", boxed)]
pub fn children_flush_lists(_s: &Slice, c: Children) -> Children {
    let Some(list) = c.pending_list_q().get().cloned() else {
        return c;
    };
    let items: Vec<Raw> = list
        .items()
        .iter()
        .map(|item| Raw::list_item(item.marker().clone(), item.children().clone()))
        .collect();
    let block = Raw::list(list.kind().clone(), !list.loose(), LArray::from_vec(items));
    c.update_blocks(|blocks| blocks.push(block))
        .with_pending_list_q(LOption::none())
}

/// `Children.push c b`: `b` after the children so far, the pending list finished first.
#[lean_obj::lean_export("Lean.Markdown.Children.push", boxed)]
pub fn children_push(s: &Slice, c: Children, b: Raw) -> Children {
    children_flush_lists(s, c).update_blocks(|blocks| blocks.push(b))
}

/// `Children.setPendingList c list`: `list` pending, a list that was pending before finished
/// first.
#[lean_obj::lean_export("Lean.Markdown.Children.setPendingList", boxed)]
pub fn children_set_pending_list(s: &Slice, c: Children, list: OpenList) -> Children {
    children_flush_lists(s, c).with_pending_list_q(LOption::some(list))
}

/// `Children.takePendingList c kind`: the pending list, taken out, when it is a list of `kind`.
#[lean_obj::lean_export(
    "Lean.Markdown.Children.takePendingList",
    boxed,
    red_arg(x1, x2 borrowed),
    red_arg_boxed
)]
pub fn children_take_pending_list(
    _s: &Slice,
    c: Children,
    kind: &ListKind,
) -> Prod<Children, LOption<OpenList>> {
    let same = match c.pending_list_q().get() {
        Some(list) => crate::data::data::markdown::block::list_kind_same_kind(list.kind(), kind),
        None => return Prod::new(c, LOption::none()),
    };
    if !same {
        return Prod::new(c, LOption::none());
    }
    let mut list = LOption::none();
    let c = c.update_pending_list_q(|p| {
        list = p;
        LOption::none()
    });
    Prod::new(c, list)
}

/// `Children.isEmpty c`: no blocks and no pending list.
#[lean_obj::lean_export(
    "Lean.Markdown.Children.isEmpty",
    boxed,
    red_arg(x1 borrowed),
    red_arg_boxed
)]
pub fn children_is_empty(_s: &Slice, c: &Children) -> bool {
    c.blocks().is_empty() && c.pending_list_q().get().is_none()
}
