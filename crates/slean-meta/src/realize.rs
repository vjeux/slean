//! Port of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation, Apache 2.0)
//! on SAFETY.md's safe API: the realization helpers. `setAllDiagRanges` moves a realization's
//! diagnostics to the caller's range, recursively through the snapshot tree's tasks.

#![forbid(unsafe_code)]

use lean_calls::lean as lc;
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::lean::data::position::Position;
use lean_types::lean::language::basic::{
    Diagnostics, DiagnosticsApi as _, Snapshot, SnapshotApi as _, SnapshotTask,
    SnapshotTaskApi as _, SnapshotTree, SnapshotTreeApi as _,
};
use lean_types::lean::message::{BaseMessageApi as _, MessageLogApi as _};
use slean_core::rt::views::*;

type Message = lean_types::lean::message::BaseMessage<lean_types::lean::message::MessageData>;

/// The private declaration name `_private.Lean.Meta.Basic.0.Lean.Meta.setAllDiagRanges`
/// (`Snapshot.desc`'s default there, `decl_name%.toString`).
fn set_all_diag_ranges_decl_name() -> lean_types::init::prelude::Name {
    let n = Name::str(Name::anonymous(), lean_obj::LString::new("_private"));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Meta"));
    let n = Name::str(n, lean_obj::LString::new("Basic"));
    let n = Name::num(n, Nat::small(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    let n = Name::str(n, lean_obj::LString::new("Meta"));
    Name::str(n, lean_obj::LString::new("setAllDiagRanges"))
}

/// `setAllDiagRanges snap pos endPos` (private): every unreported message of the node moved to
/// `pos`–`endPos` in fresh diagnostics (`Diagnostics.ofMessageLog`, a new interactive slot); the
/// node's other fields take `Snapshot`'s defaults; each child loses its syntax and maps its task
/// through this function (`BaseIO.mapTask`, default priority, not sync).
pub fn set_all_diag_ranges(
    snap: &SnapshotTree,
    pos: &Position,
    end_pos: &Position,
) -> SnapshotTree {
    let msg_log = snap.element().diagnostics().msg_log().clone();
    let set_range = Closure::from_fn_with(
        vec![pos.clone().into_obj(), end_pos.clone().into_obj()],
        1,
        |caps, args| {
            let pos = Position::cast_ref(&caps[0]).clone();
            let end_pos = Position::cast_ref(&caps[1]).clone();
            let diag = Message::from_obj(args.into_iter().next().expect("one argument"));
            diag.with_pos(pos)
                .with_end_pos(lean_types::Option::some(end_pos))
                .into_obj()
        },
    );
    let unreported = lc::data::persistent_array::map::<Message, Message>(
        set_range.into_obj(),
        msg_log.unreported().clone(),
    );
    let msg_log = msg_log.with_unreported(unreported);
    // `Diagnostics.ofMessageLog msgLog`: `{ msgLog, interactiveDiagsRef? := some (← IO.mkRef none) }`.
    let slot: lean_types::init::system::st::Ref<Obj, lean_types::Option<Obj>> =
        lean_calls::init::system::st::prim_mk_ref(lean_types::Option::none());
    let diagnostics = Diagnostics::mk(msg_log, lean_types::Option::some(slot.into_obj()));
    let element = Snapshot::mk(
        lean_calls::init::data::to_string::name::to_string(set_all_diag_ranges_decl_name(), true),
        diagnostics,
        lean_types::Option::none(),
        {
            use lean_containers::PersistentArrayExt as _;
            use lean_types::lean::util::trace::TraceStateApi as _;
            lean_types::lean::util::trace::TraceState::mk(
                0,
                lean_types::lean::data::persistent_array::PersistentArray::empty(),
            )
        },
        false,
    );
    let children = snap
        .children()
        .iter()
        .map(|task: &SnapshotTask<SnapshotTree>| {
            let f = Closure::from_fn_with(
                vec![pos.clone().into_obj(), end_pos.clone().into_obj()],
                2,
                |caps, args| {
                    let pos = Position::cast_ref(&caps[0]);
                    let end_pos = Position::cast_ref(&caps[1]);
                    let child = SnapshotTree::cast_ref(&args[0]);
                    set_all_diag_ranges(child, pos, end_pos).into_obj()
                },
            );
            let t: lean_types::Task<SnapshotTree> = lean_calls::init::system::io::base_io_map_task(
                f.into_obj(),
                task.task().clone(),
                Nat::small(0),
                false,
            );
            task.clone()
                .with_stx_q(lean_types::Option::none())
                .with_task(t)
        })
        .collect();
    SnapshotTree::mk(element, children)
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `setAllDiagRanges snap pos endPos` (private).
    pub fn set_all_diag_ranges(
        snap: SnapshotTree,
        pos: Position,
        end_pos: Position,
    ) -> SnapshotTree {
        super::set_all_diag_ranges(&snap, &pos, &end_pos)
    }
}
