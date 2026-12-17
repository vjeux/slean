//! Port of Lean v4.36.0's `src/Lean/Language/Lean/Types.lean` (Copyright (c) 2023 Lean FRO,
//! Apache 2.0): the Lean language processor's snapshot types as snapshot trees (their
//! `ToSnapshotTree` instances), `pushOpt` and `HeaderParsedSnapshot.processedResult`.
//!
//! The structures are lean-types' views. Each instance's `toSnapshotTreeM` (a `ReaderM` over the
//! `SnapshotTreeTransform`) is its compiled `_lam_0`'s (or `go`'s) Rust port; the instances are
//! the closures compiled Lean builds, from `import!` paps of those exported functions, with the
//! instances of the fields' types as the fixed arguments. Safe code over lean-types handles; its
//! C entries are generated (by its `#[lean_export]` attributes).

use crate::elab::language::basic::{
    finished, inst_to_snapshot_tree_dynamic_snapshot, inst_to_snapshot_tree_snapshot_leaf,
    inst_to_snapshot_tree_snapshot_tree, snapshot_task_map, snapshot_transform, transform_with,
};
use lean_obj::{LArray, Obj, Value};
use lean_types::Option as LOption;
use lean_types::lean::language::basic::{SnapshotTask, SnapshotTree, SnapshotTreeTransform};
use lean_types::lean::language::lean::types::{
    CommandElaboratingSnapshot, CommandParsedSnapshot, CommandResultSnapshot, HeaderParsedSnapshot,
    HeaderProcessedSnapshot, HeaderProcessedState,
};
use lean_types::prelude::*;

/// `pushOpt a? as`: `a?`'s value pushed onto `as` when there is one.
#[lean_obj::lean_export("Lean.Language.Lean.pushOpt", erased = [0], red_arg(x1, x2))]
pub fn push_opt(a_q: LOption<Obj>, as_: LArray<Obj>) -> LArray<Obj> {
    match a_q.get() {
        Some(a) => as_.push(a.clone()),
        None => as_,
    }
}

/// A typed snapshot task seen as `SnapshotTask Obj` (the type argument is erased).
fn erased<T: Value>(t: &SnapshotTask<T>) -> SnapshotTask<Obj> {
    SnapshotTask::from_obj(t.clone().into_obj())
}

/// `t.transformWith f` under `trans`, as a `SnapshotTask SnapshotTree`.
fn transform_task<T: Value>(
    t: &SnapshotTask<T>,
    f: &Obj,
    trans: &SnapshotTreeTransform,
) -> SnapshotTask<SnapshotTree> {
    SnapshotTask::from_obj(transform_with(erased(t), f.clone(), trans))
}

/// `⟨← Snapshot.transform s.toSnapshot, children⟩`.
fn node(
    s: &lean_types::lean::language::basic::Snapshot,
    children: Vec<SnapshotTask<SnapshotTree>>,
    trans: &SnapshotTreeTransform,
) -> Obj {
    let element = Value::from_obj(snapshot_transform(s.clone(), trans));
    SnapshotTree::mk(element, LArray::from_vec(children)).into_obj()
}

/// `instToSnapshotTreeCommandResultSnapshot`'s `toSnapshotTreeM` (its `_lam_0`): the snapshot
/// transformed, without children.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeCommandResultSnapshot._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_command_result_snapshot_fn(s: Obj, trans: &Obj) -> Obj {
    let s = CommandResultSnapshot::from_obj(s);
    node(
        s.to_snapshot(),
        Vec::new(),
        SnapshotTreeTransform::cast_ref(trans),
    )
}

/// `instToSnapshotTreeCommandElaboratingSnapshot`'s `toSnapshotTreeM` (its `_lam_0`), over the
/// instances of `DynamicSnapshot`, `CommandResultSnapshot`, `SnapshotLeaf` and `SnapshotTree`:
/// the snapshot with its elaboration, result, info tree and report tasks as children.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeCommandElaboratingSnapshot._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_command_elaborating_snapshot_fn(
    f_elab: Obj,
    f_result: Obj,
    f_info_tree: Obj,
    f_report: Obj,
    s: Obj,
    trans: &Obj,
) -> Obj {
    let s = CommandElaboratingSnapshot::from_obj(s);
    let trans = SnapshotTreeTransform::cast_ref(trans);
    let children = vec![
        transform_task(s.elab_snap(), &f_elab, trans),
        transform_task(s.result_snap(), &f_result, trans),
        transform_task(s.info_tree_snap(), &f_info_tree, trans),
        transform_task(s.report_snap(), &f_report, trans),
    ];
    node(s.to_snapshot(), children, trans)
}

/// `instToSnapshotTreeCommandParsedSnapshot.go s`: the snapshot with its elaboration snapshot
/// (finished, tagged with the command's syntax) and, when there is one, the next command's task,
/// through `go` again.
#[lean_obj::lean_export("Lean.Language.Lean.instToSnapshotTreeCommandParsedSnapshot.go", boxed)]
pub fn inst_to_snapshot_tree_command_parsed_snapshot_go(
    s: CommandParsedSnapshot,
    trans: &SnapshotTreeTransform,
) -> Obj {
    let elab = inst_to_snapshot_tree_command_elaborating_snapshot_fn(
        inst_to_snapshot_tree_dynamic_snapshot(),
        inst_to_snapshot_tree_command_result_snapshot(),
        inst_to_snapshot_tree_snapshot_leaf(),
        inst_to_snapshot_tree_snapshot_tree(),
        s.elab_snap().clone().into_obj(),
        trans.as_obj(),
    );
    let mut children = vec![SnapshotTask::from_obj(
        finished(LOption::some(s.stx().clone()), elab).into_obj(),
    )];
    // `pushOpt (← s.nextCmdSnap?.mapM (·.transformWith go))`
    if let Some(next) = s.next_cmd_snap_q().get() {
        let go = paps::command_parsed_go().into_obj();
        children.push(transform_task(next, &go, trans));
    }
    node(s.to_snapshot(), children, trans)
}

/// `instToSnapshotTreeHeaderProcessedSnapshot`'s `toSnapshotTreeM` (its `_lam_0`), over the
/// instances of `SnapshotLeaf` and `CommandParsedSnapshot`: the snapshot with its metadata
/// snapshot and, after a successful import, the first command's task.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeHeaderProcessedSnapshot._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_header_processed_snapshot_fn(
    f_meta: Obj,
    f_first_cmd: Obj,
    s: Obj,
    trans: &Obj,
) -> Obj {
    let s = HeaderProcessedSnapshot::from_obj(s);
    let trans = SnapshotTreeTransform::cast_ref(trans);
    let mut children = vec![transform_task(s.meta_snap(), &f_meta, trans)];
    if let Some(r) = s.result_q().get() {
        children.push(transform_task(r.first_cmd_snap(), &f_first_cmd, trans));
    }
    node(s.to_snapshot(), children, trans)
}

/// `instToSnapshotTreeHeaderParsedSnapshot`'s `toSnapshotTreeM` (its `_lam_0`), over the
/// instances of `SnapshotLeaf` and `HeaderProcessedSnapshot`: the snapshot with its metadata
/// snapshot and, after a successful parse, the header processing task.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeHeaderParsedSnapshot._lam_0",
    boxed
)]
pub fn inst_to_snapshot_tree_header_parsed_snapshot_fn(
    f_meta: Obj,
    f_processed: Obj,
    s: Obj,
    trans: &Obj,
) -> Obj {
    let s = HeaderParsedSnapshot::from_obj(s);
    let trans = SnapshotTreeTransform::cast_ref(trans);
    let mut children = vec![transform_task(s.meta_snap(), &f_meta, trans)];
    if let Some(r) = s.result_q().get() {
        children.push(transform_task(r.processed_snap(), &f_processed, trans));
    }
    node(s.to_snapshot(), children, trans)
}

/// `HeaderParsedSnapshot.processedResult`'s `(·.result?)` (its `_lam_0`).
#[lean_obj::lean_export(
    "Lean.Language.Lean.HeaderParsedSnapshot.processedResult._lam_0",
    boxed
)]
pub fn header_parsed_snapshot_processed_result_lam_0(s: &Obj) -> Obj {
    HeaderProcessedSnapshot::cast_ref(s)
        .result_q()
        .clone()
        .into_obj()
}

/// `HeaderParsedSnapshot.processedResult snap`: the final header state, if the header parsed,
/// as a task (`(.finished none none)` otherwise).
#[lean_obj::lean_export("Lean.Language.Lean.HeaderParsedSnapshot.processedResult")]
pub fn header_parsed_snapshot_processed_result(
    snap: HeaderParsedSnapshot,
) -> SnapshotTask<LOption<HeaderProcessedState>> {
    let t = match snap.result_q().get() {
        Some(r) => {
            let t = erased(r.processed_snap());
            let (stx, range) = (t.stx_q().clone(), t.reporting_range().clone());
            snapshot_task_map(
                t,
                paps::processed_result_lam_0().into_obj(),
                stx,
                range,
                true,
            )
        }
        None => finished(LOption::none(), LOption::<Obj>::none().into_obj()),
    };
    SnapshotTask::from_obj(t.into_obj())
}

mod paps {
    lean_obj::import! {
        pub pap fn command_result() -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instToSnapshotTreeCommandResultSnapshot___lam__0___boxed" / 2;
        pub pap fn command_elaborating(f_elab: lean_obj::Obj, f_result: lean_obj::Obj, f_info_tree: lean_obj::Obj, f_report: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instToSnapshotTreeCommandElaboratingSnapshot___lam__0___boxed" / 6;
        pub pap fn command_parsed_go() -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instToSnapshotTreeCommandParsedSnapshot_go___boxed" / 2;
        pub pap fn header_processed(f_meta: lean_obj::Obj, f_first_cmd: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instToSnapshotTreeHeaderProcessedSnapshot___lam__0___boxed" / 4;
        pub pap fn header_parsed(f_meta: lean_obj::Obj, f_processed: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Language_Lean_instToSnapshotTreeHeaderParsedSnapshot___lam__0___boxed" / 4;
        pub pap fn processed_result_lam_0() -> lean_obj::closure::Closure = "l_Lean_Language_Lean_HeaderParsedSnapshot_processedResult___lam__0___boxed" / 1;
    }
}

/// `instToSnapshotTreeCommandResultSnapshot`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeCommandResultSnapshot",
    module = "Lean.Language.Lean.Types"
)]
pub fn inst_to_snapshot_tree_command_result_snapshot() -> Obj {
    paps::command_result().into_obj()
}

/// `instToSnapshotTreeCommandElaboratingSnapshot`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeCommandElaboratingSnapshot",
    module = "Lean.Language.Lean.Types"
)]
pub fn inst_to_snapshot_tree_command_elaborating_snapshot() -> Obj {
    paps::command_elaborating(
        inst_to_snapshot_tree_dynamic_snapshot(),
        inst_to_snapshot_tree_command_result_snapshot(),
        inst_to_snapshot_tree_snapshot_leaf(),
        inst_to_snapshot_tree_snapshot_tree(),
    )
    .into_obj()
}

/// `instToSnapshotTreeCommandParsedSnapshot`: `go`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeCommandParsedSnapshot",
    module = "Lean.Language.Lean.Types"
)]
pub fn inst_to_snapshot_tree_command_parsed_snapshot() -> Obj {
    paps::command_parsed_go().into_obj()
}

/// `instToSnapshotTreeHeaderProcessedSnapshot`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeHeaderProcessedSnapshot",
    module = "Lean.Language.Lean.Types"
)]
pub fn inst_to_snapshot_tree_header_processed_snapshot() -> Obj {
    paps::header_processed(
        inst_to_snapshot_tree_snapshot_leaf(),
        inst_to_snapshot_tree_command_parsed_snapshot(),
    )
    .into_obj()
}

/// `instToSnapshotTreeHeaderParsedSnapshot`.
#[lean_obj::lean_export(
    "Lean.Language.Lean.instToSnapshotTreeHeaderParsedSnapshot",
    module = "Lean.Language.Lean.Types"
)]
pub fn inst_to_snapshot_tree_header_parsed_snapshot() -> Obj {
    paps::header_parsed(
        inst_to_snapshot_tree_snapshot_leaf(),
        inst_to_snapshot_tree_header_processed_snapshot(),
    )
    .into_obj()
}
