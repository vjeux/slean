//! Port of `Lean.Server.Snapshots` (`src/Lean/Server/Snapshots.lean`): the world after the header
//! and each command, and running elaboration monads on it.

use lean_obj::monad::LeanRef;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{PosRaw, Syntax};
use lean_types::lean::elab::command::{Context as CommandContext, State as CommandState};
use lean_types::lean::elab::info_tree::types::InfoTree;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageLog;
use lean_types::lean::server::snapshots::Snapshot;
use lean_types::lean::server::utils::DocumentMeta;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::persistent_array::PersistentArrayExt;

/// `Lean.Server.Snapshots.Snapshot.endPos s`: `s.mpState.pos`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.endPos", boxed)]
pub fn snapshot_end_pos(s: &Snapshot) -> PosRaw {
    s.mp_state().pos().clone()
}

/// `Lean.Server.Snapshots.Snapshot.env s`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.env", boxed)]
pub fn snapshot_env(s: &Snapshot) -> LeanEnvironment {
    s.cmd_state().env().clone()
}

/// `Lean.Server.Snapshots.Snapshot.msgLog s`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.msgLog", boxed)]
pub fn snapshot_msg_log(s: &Snapshot) -> MessageLog {
    s.cmd_state().messages().clone()
}

/// `Lean.Server.Snapshots.Snapshot.infoTree s`: the command's one info tree, its lazy parts
/// substituted, and the bodies served from the proof-term cache elaborated again for their info
/// trees (spec 017 FR48), so that a request inside one sees what the uncached body gives.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.infoTree")]
pub fn snapshot_info_tree(s: Snapshot) -> InfoTree {
    crate::elab::proof_cache::force_deferred(&snapshot_info_tree_raw(s))
}

/// [`snapshot_info_tree`] with the bodies served from the proof-term cache left as served (their
/// info trees elaborated again only if a request already needed them): what the requests that
/// cover a whole file (semantic tokens, inlay hints) read, so that opening a file elaborates no
/// body the cache served.
pub fn snapshot_info_tree_unforced(s: Snapshot) -> InfoTree {
    crate::elab::proof_cache::forced_so_far(&snapshot_info_tree_raw(s))
}

/// The command's one info tree, its lazy parts substituted.
fn snapshot_info_tree_raw(s: Snapshot) -> InfoTree {
    let st = crate::elab::info_tree::basic::info_state_substitute_lazy(
        s.cmd_state().info_state().clone(),
    );
    let info_state = st.get().clone();
    let trees = info_state.trees();
    if PersistentArrayExt::size(trees) != 1 {
        // `assert! infoState.trees.size == 1`.
        let msg = slean_init::system::init::util::mk_panic_message_with_decl(
            &LString::new("Lean.Server.Snapshots"),
            &LString::new("Lean.Server.Snapshots.Snapshot.infoTree"),
            Nat::small(48),
            Nat::small(2),
            &LString::new("assertion violation: infoState.trees.size == 1\n  "),
        );
        return lean_types::externs::init::prelude::panic_core::<InfoTree>(
            &lean_types::init::prelude::Inhabited::from_obj(
                crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE_DEFAULT
                    .get()
                    .clone()
                    .into_obj(),
            ),
            msg,
        );
    }
    match trees.get(0) {
        Some(t) => t.clone(),
        None => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Init.GetElem"),
                &LString::new("getElem!"),
                Nat::small(0),
                Nat::small(0),
                &LString::new("index out of bounds"),
            );
            lean_types::externs::init::prelude::panic_core::<InfoTree>(
                &lean_types::init::prelude::Inhabited::from_obj(
                    crate::lean_globals::lean::elab::info_tree::types::INST_INHABITED_INFO_TREE_DEFAULT
                        .get()
                        .clone()
                        .into_obj(),
                ),
                msg,
            )
        }
    }
}

/// `Lean.Server.Snapshots.Snapshot.isAtEnd s`: `Parser.isTerminalCommand s.stx`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.isAtEnd", boxed)]
pub fn snapshot_is_at_end(s: Snapshot) -> bool {
    crate::parser::safe::entries2::is_terminal_command(s.stx().clone())
}

/// `Lean.Server.Snapshots.Snapshot.runCommandElabM snap doc c` (EIO Exception): `c` with the
/// snapshot's command state and a context at its position.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.runCommandElabM", erased = [0], io, boxed, red_arg(x1, x2 borrowed, x3, void), red_arg_boxed)]
pub fn snapshot_run_command_elab_m(
    snap: Snapshot,
    doc: &DocumentMeta,
    c: Obj,
) -> Result<Obj, Exception> {
    let cmd_pos =
        match slean_init::core_data::init::prelude::syntax_get_pos_q(snap.stx(), false).get() {
            Some(p) => p.clone(),
            None => PosRaw::mk(Nat::small(0)),
        };
    // `firstFrontendMacroScope` is `reservedMacroScope + 1 = 1`.
    // v4.37 adds `checkDeprecated := .all`, the field's default.
    let ctx = CommandContext::mk(
        doc.uri().clone(),
        doc.text().clone(),
        Nat::small(0),
        cmd_pos,
        List::nil(),
        LOption::none(),
        Nat::small(1),
        Syntax::missing(),
        LOption::none(),
        LOption::none(),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
    );
    // `c.run ctx |>.run' snap.cmdState`.
    let st = LeanRef::<CommandState>::alloc(snap.cmd_state().clone());
    crate::server::support::run_io(&c, vec![ctx.into_obj(), st.as_obj().clone()])
        .map_err(Exception::from_obj)
}

/// `Lean.Server.Snapshots.Snapshot.runCoreM snap doc c` (EIO Exception):
/// `snap.runCommandElabM doc (Command.liftCoreM c)`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.runCoreM", erased = [0], io, boxed, red_arg(x1, x2 borrowed, x3, void), red_arg_boxed)]
pub fn snapshot_run_core_m(snap: Snapshot, doc: &DocumentMeta, c: Obj) -> Result<Obj, Exception> {
    let c = lean_obj::Shared::new(c);
    let lifted = crate::server::support::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _| crate::elab::command::lift_core_m(m, c.get().clone()).map_err(Value::into_obj),
    );
    snapshot_run_command_elab_m(snap, doc, lifted.into_obj())
}

/// `Lean.Server.Snapshots.Snapshot.runTermElabM snap doc c` (EIO Exception):
/// `snap.runCommandElabM doc (Command.liftTermElabM c)`.
#[lean_obj::lean_export("Lean.Server.Snapshots.Snapshot.runTermElabM", erased = [0], io, boxed, red_arg(x1, x2 borrowed, x3, void), red_arg_boxed)]
pub fn snapshot_run_term_elab_m(
    snap: Snapshot,
    doc: &DocumentMeta,
    c: Obj,
) -> Result<Obj, Exception> {
    let c = lean_obj::Shared::new(c);
    let lifted = crate::server::support::closure_monadic_fn::<lean_types::monad::CommandFamily>(
        0,
        move |m, _| {
            crate::elab::command::lift_term_elab_m(m, c.get().clone()).map_err(Value::into_obj)
        },
    );
    snapshot_run_command_elab_m(snap, doc, lifted.into_obj())
}
