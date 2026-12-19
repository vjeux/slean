//! Port of `Lean.Server.FileWorker.Utils` (`src/Lean/Server/FileWorker/Utils.lean`): editable
//! documents with their per-version diagnostics, the legacy command snapshot list and RPC
//! sessions, and `RpcSession.keepAliveTimeMs` (built here, spec 002 FR16).
//!
//! `Std.Mutex.atomically` at `BaseIO` is [`atomically`]: lock, run with the state reference,
//! unlock.

use crate::server::server::async_list::of_list;
use crate::server::server::rpc::basic as rpc_basic;
use crate::server::server::server_task::{bind_cheap, map_cheap};
use crate::server::server::utils::mk_publish_diagnostics_notification;
use crate::server::support;
use crate::server::widget::interactive_diagnostic::interactive_diagnostic_to_diagnostic;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::lsp::basic::VersionedTextDocumentIdentifier;
use lean_types::lean::data::lsp::diagnostics::DiagnosticWith;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::language::lean::types::{CommandParsedSnapshot, HeaderParsedSnapshot};
use lean_types::lean::server::async_list::{AsyncList, AsyncListApi};
use lean_types::lean::server::file_worker::utils::{
    DiagnosticsState, EditableDocument, EditableDocumentCore, RpcSession,
};
use lean_types::lean::server::rpc::basic::{RpcObjectStore, RpcWireFormat};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::lean::widget::interactive_diagnostic::MsgEmbed;
use lean_types::lean::widget::tagged_text::TaggedText;
use lean_types::lean_std::sync::mutex::Mutex;
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption, Prod};
use slean_rt::containers::persistent_array::PersistentArrayExt;

type InteractiveDiagnostic = DiagnosticWith<TaggedText<MsgEmbed>>;
type Cmds = AsyncList<IoError, Snapshot>;

/// `mutex.atomically k` at `BaseIO`: `k` with the mutex's state reference, the mutex held.
pub(crate) fn atomically<T: Value, R>(mutex: &Mutex<T>, k: impl FnOnce(&LeanRef<T>) -> R) -> R {
    let _ = lean_types::externs::lean_std::sync::mutex::lock(mutex.mutex());
    let r = LeanRef::<T>::new(mutex.r#ref().clone()).expect("a mutex's state is an IO.Ref");
    let out = k(&r);
    let _ = lean_types::externs::lean_std::sync::mutex::unlock(mutex.mutex());
    out
}

fn as_task<T: Value>(t: &lean_types::Task<T>) -> ServerTask<Obj> {
    ServerTask::from_obj(t.clone().into_obj())
}

fn ok_list(l: Cmds) -> Obj {
    Except::<IoError, Cmds>::ok(l).into_obj()
}

/// `Lean.Server.FileWorker.mkCmdSnaps initSnap`: the old list of snapshots, from the header's on,
/// each command's when its elaboration finishes.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.Utils.0.Lean.Server.FileWorker.mkCmdSnaps"
)]
pub fn mk_cmd_snaps(init_snap: HeaderParsedSnapshot) -> Cmds {
    let Some(header_parsed) = init_snap.result_q().get().cloned() else {
        return Cmds::nil();
    };
    let stx = Shared::new(init_snap.stx().clone());
    let mp_state = Shared::new(header_parsed.parser_state().clone());
    let k = crate::server::support::closure_fn(1, move |a| {
        let header_processed =
            lean_types::lean::language::lean::types::HeaderProcessedSnapshot::from_obj(
                support::arg1(a),
            );
        let Some(header_success) = header_processed.result_q().get() else {
            return crate::server::server::server_task::pure(ok_list(Cmds::nil())).into_obj();
        };
        let snap = Snapshot::mk(
            stx.get().clone(),
            mp_state.get().clone(),
            header_success.cmd_state().clone(),
        );
        let go = crate::server::support::closure_fn(1, |a| {
            mk_cmd_snaps_go(CommandParsedSnapshot::from_obj(support::arg1(a))).into_obj()
        });
        let rest = Cmds::delayed(ServerTask::from_obj(
            bind_cheap(
                as_task(header_success.first_cmd_snap().task()),
                go.into_obj(),
            )
            .into_obj(),
        ));
        crate::server::server::server_task::pure(ok_list(Cmds::cons(snap, rest))).into_obj()
    });
    let t = bind_cheap(as_task(header_parsed.processed_snap().task()), k.into_obj());
    Cmds::delayed(ServerTask::from_obj(t.into_obj()))
}

/// `Lean.Server.FileWorker.mkCmdSnaps.go cmdParsed`: the command's snapshot once its result is
/// there, then the next command's.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.Utils.0.Lean.Server.FileWorker.mkCmdSnaps.go"
)]
pub fn mk_cmd_snaps_go(cmd_parsed: CommandParsedSnapshot) -> ServerTask<Obj> {
    let cmd = Shared::new(cmd_parsed.clone());
    let k = crate::server::support::closure_fn(1, move |a| {
        let result = lean_types::lean::language::lean::types::CommandResultSnapshot::from_obj(
            support::arg1(a),
        );
        let cmd_parsed = cmd.get();
        let snap = Snapshot::mk(
            cmd_parsed.stx().clone(),
            cmd_parsed.parser_state().clone(),
            result.cmd_state().clone(),
        );
        let rest = match cmd_parsed.next_cmd_snap_q().get() {
            Some(next) => {
                let go = crate::server::support::closure_fn(1, |a| {
                    mk_cmd_snaps_go(CommandParsedSnapshot::from_obj(support::arg1(a))).into_obj()
                });
                Cmds::delayed(ServerTask::from_obj(
                    bind_cheap(as_task(next.task()), go.into_obj()).into_obj(),
                ))
            }
            None => Cmds::nil(),
        };
        ok_list(Cmds::cons(snap, rest))
    });
    map_cheap(
        k.into_obj(),
        as_task(cmd_parsed.elab_snap().result_snap().task()),
    )
}

/// `EditableDocumentCore.cmdSnaps`'s default value: `mkCmdSnaps initSnap`.
#[lean_obj::lean_export("Lean.Server.FileWorker.EditableDocumentCore._private_1")]
pub fn editable_document_core_private_1(init_snap: HeaderParsedSnapshot) -> Cmds {
    mk_cmd_snaps(init_snap)
}

/// `Lean.Server.FileWorker.EditableDocumentCore.appendDiagnostics doc diags` (BaseIO).
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.EditableDocumentCore.appendDiagnostics",
    world,
    boxed
)]
pub fn editable_document_core_append_diagnostics(
    doc: EditableDocumentCore,
    diags: LArray<InteractiveDiagnostic>,
) {
    atomically(doc.diagnostics_mutex(), |r| {
        r.modify(|ds| {
            let acc = diags
                .iter()
                .fold(ds.diags().clone(), |acc, d| acc.push(d.clone()));
            ds.with_diags(acc)
        })
    })
}

fn strip(d: &InteractiveDiagnostic) -> LString {
    crate::server::widget::tagged_text::strip_tags(TaggedText::from_obj(
        d.message().clone().into_obj(),
    ))
}

/// `Lean.Server.FileWorker.EditableDocumentCore.appendStickyDiagnostic doc diagnostic` (BaseIO):
/// replaces a sticky diagnostic with the same text, and makes the next publish non-incremental.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.EditableDocumentCore.appendStickyDiagnostic",
    world,
    boxed
)]
pub fn editable_document_core_append_sticky_diagnostic(
    doc: EditableDocumentCore,
    diagnostic: InteractiveDiagnostic,
) {
    atomically(doc.diagnostics_mutex(), |r| {
        let ds = r.get();
        let sticky =
            LeanRef::<PersistentArray<InteractiveDiagnostic>>::new(ds.sticky_diags_ref().clone())
                .expect("an IO.Ref");
        let text = strip(&diagnostic);
        sticky.modify(|sticky_diags| {
            // `stickyDiags.filter (·.message.stripTags != diagnostic.message.stripTags)`.
            let kept = sticky_diags.foldl(
                lean_obj::retype::<_, PersistentArray<InteractiveDiagnostic>>(
                    crate::data::data::persistent_array::empty(),
                ),
                |acc, d| {
                    if strip(d).as_str() != text.as_str() {
                        acc.push(d.clone())
                    } else {
                        acc
                    }
                },
            );
            kept.push(diagnostic.clone())
        });
        r.set(ds.with_is_incremental(false));
    })
}

/// `t₁ ++ t₂` of persistent arrays (`PersistentArray.append`).
fn pa_append<T: Value>(t1: PersistentArray<T>, t2: &PersistentArray<T>) -> PersistentArray<T> {
    if PersistentArrayExt::size(&t1) == 0 {
        t2.clone()
    } else {
        t2.foldl(t1, |t, a| t.push(a.clone()))
    }
}

/// `Lean.Server.FileWorker.EditableDocumentCore.collectCurrentDiagnostics doc` (BaseIO): sticky
/// then per-version diagnostics.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.EditableDocumentCore.collectCurrentDiagnostics",
    world,
    boxed
)]
pub fn editable_document_core_collect_current_diagnostics(
    doc: EditableDocumentCore,
) -> PersistentArray<InteractiveDiagnostic> {
    atomically(doc.diagnostics_mutex(), |r| {
        let ds = r.get();
        let sticky =
            LeanRef::<PersistentArray<InteractiveDiagnostic>>::new(ds.sticky_diags_ref().clone())
                .expect("an IO.Ref")
                .get();
        pa_append(sticky, ds.diags())
    })
}

/// `Lean.Server.FileWorker.EditableDocumentCore.update doc newMeta newInitSnap` (BaseIO): a new
/// version sharing the sticky diagnostics.
#[lean_obj::lean_export("Lean.Server.FileWorker.EditableDocumentCore.update", world, boxed)]
pub fn editable_document_core_update(
    doc: EditableDocumentCore,
    new_meta: DocumentMeta,
    new_init_snap: HeaderParsedSnapshot,
) -> EditableDocumentCore {
    let sticky_ref = atomically(doc.diagnostics_mutex(), |r| {
        r.get().sticky_diags_ref().clone()
    });
    let ds = DiagnosticsState::mk(
        sticky_ref,
        ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        false,
        Nat::small(0),
    );
    let mutex = ::lean_obj::retype(slean_init::system::lean_std::sync::mutex::mutex_new(
        ::lean_obj::retype(ds),
    ));
    let cmd_snaps = mk_cmd_snaps(new_init_snap.clone());
    EditableDocumentCore::mk(new_meta, new_init_snap, cmd_snaps, mutex)
}

/// `Lean.Server.FileWorker.EditableDocumentCore.publishDiagnostics doc incrementalDiagnosticSupport
/// writeDiagnostics` (BaseIO): the diagnostics not yet published (or all of them) written as a
/// `textDocument/publishDiagnostics` notification, state update and write under the mutex.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.EditableDocumentCore.publishDiagnostics",
    world,
    boxed
)]
pub fn editable_document_core_publish_diagnostics(
    doc: EditableDocumentCore,
    incremental_diagnostic_support: bool,
    write_diagnostics: Obj,
) {
    atomically(doc.diagnostics_mutex(), |r| {
        let ds = r.get();
        let use_incremental = incremental_diagnostic_support && ds.is_incremental();
        let sticky =
            LeanRef::<PersistentArray<InteractiveDiagnostic>>::new(ds.sticky_diags_ref().clone())
                .expect("an IO.Ref")
                .get();
        let diags = ds.diags().clone();
        let published = ds.published_diags_amount().clone();
        let size = PersistentArrayExt::size(&diags);
        r.set(
            ds.with_published_diags_amount(Nat::small(size))
                .with_is_incremental(true),
        );
        let (to_send, is_incremental) = if use_incremental {
            let start = published.to_u64().map_or(usize::MAX, |n| n as usize);
            let (_, out) = diags.foldl((0usize, Vec::new()), |(i, mut acc), d| {
                if i >= start {
                    acc.push(interactive_diagnostic_to_diagnostic(d.clone()));
                }
                (i + 1, acc)
            });
            (out, true)
        } else {
            let out = sticky.foldl(Vec::new(), |mut acc, d| {
                acc.push(interactive_diagnostic_to_diagnostic(d.clone()));
                acc
            });
            let out = diags.foldl(out, |mut acc, d| {
                acc.push(interactive_diagnostic_to_diagnostic(d.clone()));
                acc
            });
            (out, false)
        };
        let is_incremental_q = if incremental_diagnostic_support {
            LOption::some(Boxed::new(is_incremental))
        } else {
            LOption::none()
        };
        let n = mk_publish_diagnostics_notification(
            doc.meta().clone(),
            LArray::from_vec(to_send),
            is_incremental_q,
        );
        let _ = support::run_base_io(&write_diagnostics, vec![n.into_obj()]);
    })
}

/// `Lean.Server.FileWorker.EditableDocument.versionedIdentifier ed`.
#[lean_obj::lean_export("Lean.Server.FileWorker.EditableDocument.versionedIdentifier")]
pub fn editable_document_versioned_identifier(
    ed: EditableDocument,
) -> VersionedTextDocumentIdentifier {
    let m = ed.to_editable_document_core().meta();
    VersionedTextDocumentIdentifier::mk(m.uri().clone(), LOption::some(m.version().clone()))
}

/// `Lean.Server.FileWorker.RpcSession.keepAliveTimeMs`.
const KEEP_ALIVE_TIME_MS: usize = 30000;

/// `Lean.Server.FileWorker.RpcSession.new wireFormat` (IO): a random session id and an empty
/// session expiring after `keepAliveTimeMs`.
#[lean_obj::lean_export("Lean.Server.FileWorker.RpcSession.new", io, boxed, repr(x0 = u8))]
pub fn rpc_session_new(
    wire_format: RpcWireFormat,
) -> Result<Prod<Boxed<u64>, RpcSession>, IoError> {
    // A random id, so that ids do not repeat across re-initializations and worker restarts.
    let bytes = lean_types::externs::init::system::io::get_random_bytes(8)?;
    let new_id =
        slean_init::core_data::init::data::byte_array::extra::byte_array_to_uint64_le_bang(&bytes);
    let objects = RpcObjectStore::mk(
        lean_obj::retype(crate::data::data::persistent_hash_map::empty(
            lean_obj::retype_ref(&rpc_ref_beq()),
            lean_obj::retype_ref(&rpc_ref_hash()),
        )),
        lean_obj::retype(crate::data::data::persistent_hash_map::empty(
            lean_obj::retype_ref(&usize_beq()),
            lean_obj::retype_ref(&usize_hash()),
        )),
        0,
        wire_format,
    );
    let expire =
        lean_types::externs::init::system::io::mono_ms_now().add(&Nat::small(KEEP_ALIVE_TIME_MS));
    Ok(Prod::new(
        Boxed::new(new_id),
        RpcSession::mk(objects, expire),
    ))
}

fn rpc_ref_beq() -> lean_types::init::prelude::BEq<Boxed<usize>> {
    crate::lean_globals::lean::server::rpc::basic::INST_B_EQ_RPC_REF
        .get()
        .clone()
}

fn rpc_ref_hash() -> lean_types::init::prelude::Hashable<Boxed<usize>> {
    crate::lean_globals::lean::server::rpc::basic::INST_HASHABLE_RPC_REF
        .get()
        .clone()
}

fn usize_beq() -> lean_types::init::prelude::BEq<Boxed<usize>> {
    rpc_basic::usize_instances().0
}

fn usize_hash() -> lean_types::init::prelude::Hashable<Boxed<usize>> {
    rpc_basic::usize_instances().1
}

/// `Lean.Server.FileWorker.RpcSession.keptAlive monoMsNow s`.
#[lean_obj::lean_export("Lean.Server.FileWorker.RpcSession.keptAlive", boxed)]
pub fn rpc_session_kept_alive(mono_ms_now: &Nat, s: RpcSession) -> RpcSession {
    s.with_expire_time(mono_ms_now.add(&Nat::small(KEEP_ALIVE_TIME_MS)))
}

/// `Lean.Server.FileWorker.RpcSession.hasExpired s` (IO).
#[lean_obj::lean_export("Lean.Server.FileWorker.RpcSession.hasExpired", io, boxed)]
pub fn rpc_session_has_expired(s: &RpcSession) -> Result<bool, IoError> {
    Ok(*s.expire_time() <= lean_types::externs::init::system::io::mono_ms_now())
}

#[allow(dead_code)]
fn _unused(_: List<Obj>) -> Cmds {
    Cmds::from_obj(of_list(List::nil()).into_obj())
}

/// `Lean.Server.FileWorker.RpcSession.keepAliveTimeMs`: 30 s.
#[lean_obj::lean_export(
    "Lean.Server.FileWorker.RpcSession.keepAliveTimeMs",
    module = "Lean.Server.FileWorker.Utils"
)]
pub fn rpc_session_keep_alive_time_ms() -> Nat {
    Nat::small(30000)
}

/// An empty `RpcObjectStore` (`{}`), for decoders that never read their store.
pub(crate) fn empty_rpc_object_store() -> RpcObjectStore {
    RpcObjectStore::mk(
        lean_obj::retype(crate::data::data::persistent_hash_map::empty(
            lean_obj::retype_ref(&rpc_ref_beq()),
            lean_obj::retype_ref(&rpc_ref_hash()),
        )),
        lean_obj::retype(crate::data::data::persistent_hash_map::empty(
            lean_obj::retype_ref(&usize_beq()),
            lean_obj::retype_ref(&usize_hash()),
        )),
        0,
        RpcWireFormat::from_repr(0),
    )
}
