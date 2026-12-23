//! Port of the snapshot queries of Lean v4.34.1's `src/Lean/Server/Requests.lean` (Copyright (c)
//! 2022 Microsoft Corporation, Apache 2.0): queries over a Lean snapshot tree by position —
//! `FileMap`'s range tests (an end of range at the end of the file counts as included),
//! `SnapshotTree.foldSnaps` and the info tree, info and message folds over it, and
//! `RequestM.findCmdParsedSnap`/`findCmdDataAtPos`/`findInfoTreeAtPos`, the command snapshot and
//! info tree of a document at a position.
//!
//! Tasks are `ServerTask`s (a trivial structure over a Lean task): `bindCheap`/`mapCheap` are
//! `Task.bind`/`Task.map` with `sync := true` through lean.h's
//! `lean_task_bind_core`/`lean_task_map_core` at the default priority, `.pure` through
//! `LTask::pure`. The continuations and the folds' callbacks are closures over captured Lean
//! values (`Closure::from_fn_with`, spec 003 FR13), as they run on other threads. Safe code over
//! lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::elab::language::lean::types::inst_to_snapshot_tree_command_elaborating_snapshot_fn;
use lean_obj::closure::Closure;
use lean_obj::{LTask, Nat, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{Info, InfoTree};
use lean_types::lean::language::basic::{SnapshotTask, SnapshotTree};
use lean_types::lean::language::lean::types::{
    CommandParsedSnapshot, HeaderParsedSnapshot, HeaderProcessedSnapshot,
};
use lean_types::lean::message::MessageLog;
use lean_types::lean::server::file_worker::utils::{EditableDocument, EditableDocumentApi};
use lean_types::lean::server::requests::{Control, ControlView};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::utils::DocumentMetaApi;
use lean_types::lean::syntax::Range;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

mod task_imports {
    lean_obj::import! {
        /// `Task.bind x f prio sync` (lean.h's inline `lean_task_bind`: not kept alive).
        pub fn task_bind_core(x: lean_obj::Obj, f: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_bind_core";
        /// `Task.map f t prio sync` (lean.h's inline `lean_task_map`: not kept alive).
        pub fn task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    }
}

/// `t.bind (sync := true) f`.
pub(crate) fn bind_sync(t: Obj, f: Closure) -> Obj {
    task_imports::task_bind_core(t, f.into_obj(), 0, 1, 0)
}

/// `t.map (sync := true) f`.
pub(crate) fn map_sync(t: Obj, f: Closure) -> Obj {
    task_imports::task_map_core(f.into_obj(), t, 0, 1, 0)
}

/// `Task.pure a`.
fn pure(a: Obj) -> Obj {
    LTask::pure(a).into_obj()
}

/// `(a, b)` as a Lean pair.
fn pair(a: Obj, b: Obj) -> Obj {
    Prod::<Obj, Obj>::new(a, b).into_obj()
}

/// `text.source.rawEndPos`.
fn raw_end_pos(text: &FileMap) -> Nat {
    Nat::small(text.source().as_str().len())
}

/// `FileMap.rangeContainsHoverPos text r hoverPos includeStop`: whether `r` contains `hoverPos`,
/// its end included when `r` ends at the end of the file.
#[lean_obj::lean_export("Lean.FileMap.rangeContainsHoverPos", boxed)]
pub fn file_map_range_contains_hover_pos_entry(
    text: &FileMap,
    r: &Range,
    hover_pos: &PosRaw,
    include_stop: bool,
) -> bool {
    crate::env::raw_fields::read_the_file();
    file_map_range_contains_hover_pos(text, r, hover_pos, include_stop)
}
pub fn file_map_range_contains_hover_pos(
    text: &FileMap,
    r: &Range,
    hover_pos: &PosRaw,
    include_stop: bool,
) -> bool {
    let is_range_at_eof = r.stop().byte_idx() == &raw_end_pos(text);
    crate::data::vocab::syntax::range_contains(r, hover_pos, include_stop || is_range_at_eof)
}

/// `FileMap.rangeOverlapsRequestedRange text documentRange requestedRange
/// includeDocumentRangeStop includeRequestedRangeStop`.
#[lean_obj::lean_export("Lean.FileMap.rangeOverlapsRequestedRange", boxed)]
pub fn file_map_range_overlaps_requested_range_entry(
    text: &FileMap,
    document_range: &Range,
    requested_range: &Range,
    include_document_range_stop: bool,
    include_requested_range_stop: bool,
) -> bool {
    crate::env::raw_fields::read_the_file();
    file_map_range_overlaps_requested_range(
        text,
        document_range,
        requested_range,
        include_document_range_stop,
        include_requested_range_stop,
    )
}
pub fn file_map_range_overlaps_requested_range(
    text: &FileMap,
    document_range: &Range,
    requested_range: &Range,
    include_document_range_stop: bool,
    include_requested_range_stop: bool,
) -> bool {
    let is_document_range_at_eof = document_range.stop().byte_idx() == &raw_end_pos(text);
    crate::data::vocab::syntax::range_overlaps(
        document_range,
        requested_range,
        include_document_range_stop || is_document_range_at_eof,
        include_requested_range_stop,
    )
}

/// `FileMap.rangeIncludesRequestedRange text documentRange requestedRange
/// includeDocumentRangeStop includeRequestedRangeStop`.
#[lean_obj::lean_export("Lean.FileMap.rangeIncludesRequestedRange", boxed)]
pub fn file_map_range_includes_requested_range_entry(
    text: &FileMap,
    document_range: &Range,
    requested_range: &Range,
    include_document_range_stop: bool,
    include_requested_range_stop: bool,
) -> bool {
    crate::env::raw_fields::read_the_file();
    file_map_range_includes_requested_range(
        text,
        document_range,
        requested_range,
        include_document_range_stop,
        include_requested_range_stop,
    )
}
pub fn file_map_range_includes_requested_range(
    text: &FileMap,
    document_range: &Range,
    requested_range: &Range,
    include_document_range_stop: bool,
    include_requested_range_stop: bool,
) -> bool {
    let is_document_range_at_eof = document_range.stop().byte_idx() == &raw_end_pos(text);
    crate::data::vocab::syntax::range_includes(
        document_range,
        requested_range,
        include_document_range_stop || is_document_range_at_eof,
        include_requested_range_stop,
    )
}

/// `SnapshotTree.foldSnaps tree init f`: `f` on the tree's snapshot tasks in pre-order, the
/// accumulator threaded through; `f`'s `Control` says whether to stop, and whether to fold a
/// task's children. A task of the final accumulator.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.foldSnaps", erased = [0], red_arg(x1, x2, x3))]
pub fn snapshot_tree_fold_snaps(tree: SnapshotTree, init: Obj, f: Obj) -> ServerTask<Obj> {
    ServerTask::from_obj(fold_snaps(&tree, init, f))
}

/// [`snapshot_tree_fold_snaps`], untyped.
fn fold_snaps(tree: &SnapshotTree, init: Obj, f: Obj) -> Obj {
    let t = traverse_tree(&f, init, tree);
    map_sync(
        t,
        Closure::from_fn_with(Vec::new(), 1, |_, args| {
            Prod::<Obj, Obj>::cast_ref(&args[0]).fst().clone()
        }),
    )
}

/// `foldSnaps.traverseTree acc tree`: the fold over `tree`'s children, a task of the
/// accumulator and whether the fold is done.
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Language.SnapshotTree.foldSnaps.traverseTree", erased = [0], red_arg(x1, x2, x3))]
pub fn snapshot_tree_fold_snaps_traverse_tree(
    f: Obj,
    acc: Obj,
    tree: SnapshotTree,
) -> ServerTask<Prod<Obj, lean_types::Boxed<bool>>> {
    ServerTask::from_obj(traverse_tree(&f, acc, &tree))
}

/// [`snapshot_tree_fold_snaps_traverse_tree`], untyped.
fn traverse_tree(f: &Obj, acc: Obj, tree: &SnapshotTree) -> Obj {
    let children = List::from_vec(tree.children().iter().cloned().collect());
    traverse_children(f, acc, &children)
}

/// `foldSnaps.traverseChildren acc children`.
#[lean_obj::lean_export("_private.Lean.Server.Requests.0.Lean.Language.SnapshotTree.foldSnaps.traverseChildren", erased = [0], red_arg(x1, x2, x3))]
pub fn snapshot_tree_fold_snaps_traverse_children(
    f: Obj,
    acc: Obj,
    children: List<SnapshotTask<SnapshotTree>>,
) -> ServerTask<Prod<Obj, lean_types::Boxed<bool>>> {
    ServerTask::from_obj(traverse_children(&f, acc, &children))
}

/// [`snapshot_tree_fold_snaps_traverse_children`], untyped.
fn traverse_children(f: &Obj, acc: Obj, children: &List<SnapshotTask<SnapshotTree>>) -> Obj {
    match children.view() {
        ListView::Nil => pure(pair(acc, Obj::boxed(0))),
        ListView::Cons { head, tail } => {
            let r = Closure::cast_ref(f).apply2(head.clone().into_obj(), acc);
            let k = Closure::from_fn_with(
                vec![f.clone(), head.clone().into_obj(), tail.clone().into_obj()],
                1,
                |caps, args| {
                    let (f, child, others) = (&caps[0], &caps[1], &caps[2]);
                    let p = Prod::<Obj, Control>::cast_ref(&args[0]);
                    let acc = p.fst().clone();
                    let fold_children = match p.snd().view() {
                        ControlView::Done => return pure(pair(acc, Obj::boxed(1))),
                        ControlView::Proceed { fold_children } => fold_children,
                        ControlView::_Phantom(n, _) => match n {},
                    };
                    let others = List::<SnapshotTask<SnapshotTree>>::cast_ref(others);
                    if !fold_children {
                        return traverse_children(f, acc, others);
                    }
                    let child = SnapshotTask::<SnapshotTree>::cast_ref(child);
                    let subtree_task = bind_sync(
                        child.task().clone().into_obj(),
                        Closure::from_fn_with(vec![f.clone(), acc], 1, |caps, args| {
                            let acc = caps[1].take();
                            traverse_tree(&caps[0], acc, SnapshotTree::cast_ref(&args[0]))
                        }),
                    );
                    bind_sync(
                        subtree_task,
                        Closure::from_fn_with(
                            vec![f.clone(), others.clone().into_obj()],
                            1,
                            |caps, args| {
                                let p = Prod::<Obj, Obj>::cast_ref(&args[0]);
                                let (acc, done) = (p.fst().clone(), p.snd().clone());
                                if done.unbox() == Some(1) {
                                    return pure(pair(acc, done));
                                }
                                traverse_children(&caps[0], acc, List::cast_ref(&caps[1]))
                            },
                        ),
                    )
                },
            );
            bind_sync(r, k)
        }
    }
}

/// `(acc, .proceed foldChildren)`, finished.
fn proceed(acc: Obj, fold_children: bool) -> Obj {
    pure(pair(acc, Control::proceed(fold_children).into_obj()))
}

/// The range of a snapshot task's syntax with its trailing whitespace (canonical syntax only):
/// `Err` with the task's `.proceed` when there is no syntax (`foldChildren := false`) or no
/// range (`foldChildren := true`), else the range.
fn snap_range(snap: &SnapshotTask<SnapshotTree>, no_stx: bool) -> Result<Range, bool> {
    let Some(stx) = snap.stx_q().get() else {
        return Err(no_stx);
    };
    match crate::data::vocab::syntax::get_range_with_trailing_q(stx, true).get() {
        Some(r) => Ok(r.clone()),
        None => Err(true),
    }
}

/// `SnapshotTree.findInfoTreeAtPos text tree hoverPos includeStop`: the info tree of the first
/// snapshot task (in pre-order) whose syntax contains `hoverPos` and that has one, waiting on the
/// tasks on the way; subtrees that do not contain the position are skipped unforced.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.findInfoTreeAtPos", boxed)]
pub fn snapshot_tree_find_info_tree_at_pos_entry(
    text: FileMap,
    tree: SnapshotTree,
    hover_pos: PosRaw,
    include_stop: bool,
) -> ServerTask<LOption<InfoTree>> {
    crate::env::raw_fields::read_the_file();
    snapshot_tree_find_info_tree_at_pos(text, tree, hover_pos, include_stop)
}
pub fn snapshot_tree_find_info_tree_at_pos(
    text: FileMap,
    tree: SnapshotTree,
    hover_pos: PosRaw,
    include_stop: bool,
) -> ServerTask<LOption<InfoTree>> {
    ServerTask::from_obj(find_info_tree_in(&text, &tree, &hover_pos, include_stop))
}

/// [`snapshot_tree_find_info_tree_at_pos`], untyped.
fn find_info_tree_in(
    text: &FileMap,
    tree: &SnapshotTree,
    hover_pos: &PosRaw,
    include_stop: bool,
) -> Obj {
    let f = Closure::from_fn_with(
        vec![
            text.clone().into_obj(),
            hover_pos.clone().into_obj(),
            Obj::boxed(include_stop as usize),
        ],
        2,
        |caps, args| {
            let (text, hover_pos) = (FileMap::cast_ref(&caps[0]), PosRaw::cast_ref(&caps[1]));
            let include_stop = caps[2].unbox() == Some(1);
            let snap = SnapshotTask::<SnapshotTree>::cast_ref(&args[0]);
            let none = || LOption::<Obj>::none().into_obj();
            let range = match snap_range(snap, false) {
                Ok(r) => r,
                Err(fold_children) => return proceed(none(), fold_children),
            };
            if !file_map_range_contains_hover_pos(text, &range, hover_pos, include_stop) {
                return proceed(none(), false);
            }
            map_sync(
                snap.task().clone().into_obj(),
                Closure::from_fn_with(Vec::new(), 1, |_, args| {
                    let tree = SnapshotTree::cast_ref(&args[0]);
                    match tree.element().info_tree_q().get() {
                        None => pair(
                            LOption::<Obj>::none().into_obj(),
                            Control::proceed(true).into_obj(),
                        ),
                        // spec 017 FR48: a body served from the proof-term cache, elaborated for
                        // the request.
                        Some(t) => pair(
                            LOption::some(crate::elab::proof_cache::force_deferred(t)).into_obj(),
                            Control::done().into_obj(),
                        ),
                    }
                }),
            )
        },
    );
    fold_snaps(tree, LOption::<Obj>::none().into_obj(), f.into_obj())
}

/// `SnapshotTree.foldInfosInRange tree requestedRange init f`: `f` folded over the infos with a
/// range overlapping `requestedRange` in the info trees of the snapshot tasks whose syntax
/// overlaps it.
#[lean_obj::lean_export("Lean.Language.SnapshotTree.foldInfosInRange", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn snapshot_tree_fold_infos_in_range(
    tree: SnapshotTree,
    requested_range: Range,
    init: Obj,
    f: Obj,
) -> ServerTask<Obj> {
    let tree = &tree;
    let g = Closure::from_fn_with(
        vec![requested_range.clone().into_obj(), f],
        2,
        |caps, mut args| {
            let acc = args[1].take();
            let (requested_range, f) = (Range::cast_ref(&caps[0]), &caps[1]);
            let snap = SnapshotTask::<SnapshotTree>::cast_ref(&args[0]);
            let range = match snap_range(snap, false) {
                Ok(r) => r,
                Err(fold_children) => return proceed(acc, fold_children),
            };
            if !crate::data::vocab::syntax::range_overlaps(&range, requested_range, true, true) {
                return proceed(acc, false);
            }
            map_sync(
                snap.task().clone().into_obj(),
                Closure::from_fn_with(vec![caps[0].clone(), f.clone(), acc], 1, |caps, args| {
                    let tree = SnapshotTree::cast_ref(&args[0]);
                    let acc = caps[2].take();
                    let Some(info_tree) = tree.element().info_tree_q().get() else {
                        return pair(acc, Control::proceed(true).into_obj());
                    };
                    let step = Closure::from_fn_with(
                        vec![caps[0].take(), caps[1].take()],
                        3,
                        |caps, mut args| {
                            let acc = args[2].take();
                            let requested_range = Range::cast_ref(&caps[0]);
                            let i = Info::cast_ref(&args[1]);
                            let Some(r) = crate::elab::info_tree::util::range_q(i).get().cloned()
                            else {
                                return acc;
                            };
                            if !crate::data::vocab::syntax::range_overlaps(
                                &r,
                                requested_range,
                                true,
                                true,
                            ) {
                                return acc;
                            }
                            Closure::from_obj(caps[1].take()).into_apply3(
                                args[0].take(),
                                args[1].clone(),
                                acc,
                            )
                        },
                    );
                    let acc = crate::elab::info_tree::util::fold_info(
                        step.into_obj(),
                        acc,
                        info_tree.clone(),
                    );
                    pair(acc, Control::proceed(true).into_obj())
                }),
            )
        },
    );
    ServerTask::from_obj(fold_snaps(tree, init, g.into_obj()))
}

/// `SnapshotTree.collectMessagesInRange tree requestedRange`: the messages of the snapshot
/// tasks whose syntax overlaps `requestedRange` (and of those without syntax or range).
#[lean_obj::lean_export("Lean.Language.SnapshotTree.collectMessagesInRange")]
pub fn snapshot_tree_collect_messages_in_range(
    tree: SnapshotTree,
    requested_range: Range,
) -> ServerTask<MessageLog> {
    let tree = &tree;
    let f = Closure::from_fn_with(
        vec![requested_range.clone().into_obj()],
        2,
        |caps, mut args| {
            let log = args[1].take();
            let requested_range = Range::cast_ref(&caps[0]);
            let snap = SnapshotTask::<SnapshotTree>::cast_ref(&args[0]);
            let range = match snap_range(snap, true) {
                Ok(r) => r,
                Err(fold_children) => return proceed(log, fold_children),
            };
            if !crate::data::vocab::syntax::range_overlaps(&range, requested_range, true, true) {
                return proceed(log, false);
            }
            map_sync(
                snap.task().clone().into_obj(),
                Closure::from_fn_with(vec![log], 1, |caps, args| {
                    let tree = SnapshotTree::cast_ref(&args[0]);
                    let log = crate::data::vocab::message::message_log_append(
                        MessageLog::cast_ref(&caps[0]).clone(),
                        tree.element().diagnostics().msg_log().clone(),
                    );
                    pair(log.into_obj(), Control::proceed(true).into_obj())
                }),
            )
        },
    );
    let empty = crate::lean_globals::lean::message::EMPTY
        .get()
        .clone()
        .into_obj();
    ServerTask::from_obj(fold_snaps(tree, empty, f.into_obj()))
}

/// The document's text, `doc.meta.text`.
fn doc_text(doc: &EditableDocument) -> FileMap {
    doc.to_editable_document_core().meta().text().clone()
}

/// `findCmdParsedSnap.containsHoverPos cmdParsed` (over `doc.meta.text`).
#[lean_obj::lean_export(
    "_private.Lean.Server.Requests.0.Lean.Server.RequestM.findCmdParsedSnap.containsHoverPos",
    boxed
)]
pub fn find_cmd_parsed_snap_contains_hover_pos_export(
    doc: &EditableDocument,
    hover_pos: &PosRaw,
    cmd_parsed: &CommandParsedSnapshot,
) -> bool {
    find_cmd_parsed_snap_contains_hover_pos(&doc_text(doc), hover_pos, cmd_parsed)
}

/// [`find_cmd_parsed_snap_contains_hover_pos_export`] over the document's text.
fn find_cmd_parsed_snap_contains_hover_pos(
    text: &FileMap,
    hover_pos: &PosRaw,
    cmd_parsed: &CommandParsedSnapshot,
) -> bool {
    match crate::data::vocab::syntax::get_range_with_trailing_q(cmd_parsed.stx(), true).get() {
        Some(range) => file_map_range_contains_hover_pos(text, range, hover_pos, false),
        None => false,
    }
}

/// `findCmdParsedSnap.isAfterHoverPos cmdParsed`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Requests.0.Lean.Server.RequestM.findCmdParsedSnap.isAfterHoverPos",
    boxed
)]
pub fn find_cmd_parsed_snap_is_after_hover_pos(
    hover_pos: &PosRaw,
    cmd_parsed: &CommandParsedSnapshot,
) -> bool {
    match slean_init::core_data::init::prelude::syntax_get_pos_q(cmd_parsed.stx(), true).get() {
        Some(start_pos) => hover_pos.byte_idx() < start_pos.byte_idx(),
        None => false,
    }
}

/// `findCmdParsedSnap.go cmdParsed`: this command's snapshot when it contains the position,
/// nothing once past it, else the next command's (waiting on its task).
#[lean_obj::lean_export(
    "_private.Lean.Server.Requests.0.Lean.Server.RequestM.findCmdParsedSnap.go"
)]
pub fn find_cmd_parsed_snap_go(
    doc: EditableDocument,
    hover_pos: PosRaw,
    cmd_parsed: CommandParsedSnapshot,
) -> ServerTask<LOption<CommandParsedSnapshot>> {
    ServerTask::from_obj(go(&doc_text(&doc), &hover_pos, &cmd_parsed))
}

/// [`find_cmd_parsed_snap_go`], untyped.
fn go(text: &FileMap, hover_pos: &PosRaw, cmd_parsed: &CommandParsedSnapshot) -> Obj {
    if find_cmd_parsed_snap_contains_hover_pos(text, hover_pos, cmd_parsed) {
        return pure(LOption::some(cmd_parsed.clone()).into_obj());
    }
    if find_cmd_parsed_snap_is_after_hover_pos(hover_pos, cmd_parsed) {
        return pure(LOption::<Obj>::none().into_obj());
    }
    match cmd_parsed.next_cmd_snap_q().get() {
        Some(next) => bind_sync(next.task().clone().into_obj(), go_closure(text, hover_pos)),
        None => pure(LOption::<Obj>::none().into_obj()),
    }
}

/// `go` as a continuation, over `text` and `hoverPos`.
fn go_closure(text: &FileMap, hover_pos: &PosRaw) -> Closure {
    Closure::from_fn_with(
        vec![text.clone().into_obj(), hover_pos.clone().into_obj()],
        1,
        |caps, args| {
            go(
                FileMap::cast_ref(&caps[0]),
                PosRaw::cast_ref(&caps[1]),
                CommandParsedSnapshot::cast_ref(&args[0]),
            )
        },
    )
}

/// `RequestM.findCmdParsedSnap doc hoverPos`: the first command snapshot containing `hoverPos`,
/// asynchronously.
#[lean_obj::lean_export("Lean.Server.RequestM.findCmdParsedSnap")]
pub fn find_cmd_parsed_snap(
    doc: EditableDocument,
    hover_pos: PosRaw,
) -> ServerTask<LOption<CommandParsedSnapshot>> {
    let core = doc.to_editable_document_core();
    ServerTask::from_obj(cmd_parsed_snap(
        core.init_snap(),
        core.meta().text(),
        &hover_pos,
    ))
}

/// [`find_cmd_parsed_snap`] over a document's header snapshot and text, as a task.
pub fn find_cmd_parsed_snap_task(
    init_snap: HeaderParsedSnapshot,
    text: FileMap,
    hover_pos: PosRaw,
) -> lean_types::Task<LOption<CommandParsedSnapshot>> {
    lean_types::Task::from_obj(cmd_parsed_snap(&init_snap, &text, &hover_pos))
}

/// [`find_cmd_parsed_snap`], untyped.
fn cmd_parsed_snap(init_snap: &HeaderParsedSnapshot, text: &FileMap, hover_pos: &PosRaw) -> Obj {
    let Some(header_parsed) = init_snap.result_q().get() else {
        return pure(LOption::<Obj>::none().into_obj());
    };
    bind_sync(
        header_parsed.processed_snap().task().clone().into_obj(),
        Closure::from_fn_with(
            vec![text.clone().into_obj(), hover_pos.clone().into_obj()],
            1,
            |caps, args| {
                let header_processed = HeaderProcessedSnapshot::cast_ref(&args[0]);
                let Some(header_success) = header_processed.result_q().get() else {
                    return pure(LOption::<Obj>::none().into_obj());
                };
                bind_sync(
                    header_success.first_cmd_snap().task().clone().into_obj(),
                    go_closure(FileMap::cast_ref(&caps[0]), PosRaw::cast_ref(&caps[1])),
                )
            },
        ),
    )
}

/// `RequestM.findCmdDataAtPos doc hoverPos includeStop`: the syntax and info tree of the first
/// command snapshot task containing `hoverPos` (the info tree possibly of a nested snapshot,
/// else the command's own), asynchronously.
#[lean_obj::lean_export("Lean.Server.RequestM.findCmdDataAtPos", boxed)]
pub fn find_cmd_data_at_pos(
    doc: EditableDocument,
    hover_pos: PosRaw,
    include_stop: bool,
) -> ServerTask<LOption<Prod<Syntax, InfoTree>>> {
    let core = doc.to_editable_document_core();
    ServerTask::from_obj(cmd_data_at_pos(
        core.init_snap(),
        core.meta().text(),
        &hover_pos,
        include_stop,
    ))
}

/// [`find_cmd_data_at_pos`] over a document's header snapshot and text, as a task.
pub fn find_cmd_data_at_pos_task(
    init_snap: HeaderParsedSnapshot,
    text: FileMap,
    hover_pos: PosRaw,
    include_stop: bool,
) -> lean_types::Task<LOption<Prod<Syntax, InfoTree>>> {
    lean_types::Task::from_obj(cmd_data_at_pos(&init_snap, &text, &hover_pos, include_stop))
}

/// [`find_cmd_data_at_pos`], untyped.
fn cmd_data_at_pos(
    init_snap: &HeaderParsedSnapshot,
    text: &FileMap,
    hover_pos: &PosRaw,
    include_stop: bool,
) -> Obj {
    bind_sync(
        cmd_parsed_snap(init_snap, text, hover_pos),
        Closure::from_fn_with(
            vec![
                text.clone().into_obj(),
                hover_pos.clone().into_obj(),
                Obj::boxed(include_stop as usize),
            ],
            1,
            |caps, args| {
                let Some(cmd_parsed) = LOption::<CommandParsedSnapshot>::cast_ref(&args[0])
                    .get()
                    .cloned()
                else {
                    return pure(LOption::<Obj>::none().into_obj());
                };
                let (text, hover_pos) = (FileMap::cast_ref(&caps[0]), PosRaw::cast_ref(&caps[1]));
                // `toSnapshotTree cmdParsed.elabSnap`
                let tree =
                    SnapshotTree::from_obj(inst_to_snapshot_tree_command_elaborating_snapshot_fn(
                        crate::elab::language::basic::inst_to_snapshot_tree_dynamic_snapshot(),
                        crate::elab::language::lean::types::inst_to_snapshot_tree_command_result_snapshot(
                        ),
                        crate::elab::language::basic::inst_to_snapshot_tree_snapshot_leaf(),
                        crate::elab::language::basic::inst_to_snapshot_tree_snapshot_tree(),
                        cmd_parsed.elab_snap().clone().into_obj(),
                        crate::elab::language::basic::default_transform().as_obj(),
                    ));
                let found = find_info_tree_in(text, &tree, hover_pos, caps[2].unbox() == Some(1));
                bind_sync(
                    found,
                    Closure::from_fn_with(vec![cmd_parsed.into_obj()], 1, |caps, args| {
                        let cmd_parsed = CommandParsedSnapshot::cast_ref(&caps[0]);
                        if let Some(info_tree) = LOption::<InfoTree>::cast_ref(&args[0]).get() {
                            return pure(
                                LOption::some(Prod::<Syntax, InfoTree>::new(
                                    cmd_parsed.stx().clone(),
                                    info_tree.clone(),
                                ))
                                .into_obj(),
                            );
                        }
                        map_sync(
                            cmd_parsed
                                .elab_snap()
                                .info_tree_snap()
                                .task()
                                .clone()
                                .into_obj(),
                            Closure::from_fn_with(vec![caps[0].clone()], 1, |caps, args| {
                                let cmd_parsed = CommandParsedSnapshot::cast_ref(&caps[0]);
                                let s = lean_types::lean::language::basic::SnapshotLeaf::cast_ref(
                                    &args[0],
                                );
                                find_cmd_data_at_pos_info_tree(cmd_parsed, s)
                            }),
                        )
                    }),
                )
            },
        ),
    )
}

/// `assert! s.infoTree?.isSome; some (cmdParsed.stx, s.infoTree?.get!)`: on a failed assertion,
/// Lean's panic and the default (`none`).
fn find_cmd_data_at_pos_info_tree(
    cmd_parsed: &CommandParsedSnapshot,
    s: &lean_types::lean::language::basic::SnapshotLeaf,
) -> Obj {
    match s.to_snapshot().info_tree_q().get() {
        Some(t) => LOption::some(Prod::<Syntax, InfoTree>::new(
            cmd_parsed.stx().clone(),
            crate::elab::proof_cache::force_deferred(t),
        ))
        .into_obj(),
        None => slean_init::system::init::util::panic_with_pos_with_decl(
            &lean_types::init::prelude::Inhabited::mk(LOption::<Obj>::none().into_obj()),
            &lean_obj::LString::new("Lean.Server.Requests"),
            &lean_obj::LString::new("Lean.Server.RequestM.findCmdDataAtPos"),
            Nat::small(420),
            Nat::small(8),
            &lean_obj::LString::new("assertion violation: s.infoTree?.isSome\n        "),
        )
        .into_obj(),
    }
}

/// `RequestM.findInfoTreeAtPos doc hoverPos includeStop`: the info tree of
/// [`find_cmd_data_at_pos`], asynchronously.
#[lean_obj::lean_export("Lean.Server.RequestM.findInfoTreeAtPos", boxed)]
pub fn find_info_tree_at_pos(
    doc: EditableDocument,
    hover_pos: PosRaw,
    include_stop: bool,
) -> ServerTask<LOption<InfoTree>> {
    let core = doc.to_editable_document_core();
    ServerTask::from_obj(
        find_info_tree_at_pos_task(
            core.init_snap().clone(),
            core.meta().text().clone(),
            hover_pos,
            include_stop,
        )
        .into_obj(),
    )
}

/// [`find_info_tree_at_pos`] over a document's header snapshot and text, as a task.
pub fn find_info_tree_at_pos_task(
    init_snap: HeaderParsedSnapshot,
    text: FileMap,
    hover_pos: PosRaw,
    include_stop: bool,
) -> lean_types::Task<LOption<InfoTree>> {
    lean_types::Task::from_obj(map_sync(
        cmd_data_at_pos(&init_snap, &text, &hover_pos, include_stop),
        Closure::from_fn_with(Vec::new(), 1, |_, args| {
            match LOption::<Prod<Syntax, InfoTree>>::cast_ref(&args[0]).get() {
                Some(p) => LOption::some(p.snd().clone()).into_obj(),
                None => LOption::<Obj>::none().into_obj(),
            }
        }),
    ))
}
