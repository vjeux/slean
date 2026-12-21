//! Port of `Lean.Server.Test.Cancel` (`src/Lean/Server/Test/Cancel.lean`): the test helpers'
//! references and promises, and its tactic and command elaborators.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Obj, Value};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::init::system::promise::Promise;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};
use slean_rt::containers::hash_map::raw as hm;
use slean_rt::containers::key::KeyOps;

/// `ST.Ref.modifyGet r f`: `f` runs on the value taken out of the reference.
fn modify_get<T: Value, R>(r: &LeanRef<T>, f: impl FnOnce(T) -> (R, T)) -> R {
    let mut out = None;
    r.modify(|old| {
        let (res, new) = f(old);
        out = Some(res);
        new
    });
    out.expect("modify runs its function")
}

fn lean_ref<T: Value>(obj: &Obj) -> LeanRef<T> {
    LeanRef::new(obj.clone()).expect("an IO.Ref")
}

/// `BEq String` and `Hashable String` (`String.hash`) for the label maps.
struct StrKeyOps;

impl KeyOps for StrKeyOps {
    fn hash(&self, k: &Obj) -> u64 {
        let inst = slean_init::lean_globals::init::prelude::INST_HASHABLE_STRING
            .get()
            .clone()
            .into_obj();
        let r = Closure::from_obj(inst).apply1(k.clone());
        Boxed::<u64>::cast_ref(&r).get()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str()
    }
}

/// `getUnblockedCancelTk`: the shared token `unblock` sets, created on first use.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.getUnblockedCancelTk",
    world,
    boxed
)]
pub fn get_unblocked_cancel_tk() -> CancelToken {
    let fresh = slean_init::system::init::system::cancel_token::new();
    let r: LeanRef<LOption<CancelToken>> =
        lean_ref(crate::lean_globals::lean::server::test::cancel::UNBLOCKED_CANCEL_TK_REF.get());
    modify_get(&r, |old| match old.get() {
        Some(t) => (t.clone(), old.clone()),
        None => (fresh.clone(), LOption::some(fresh.clone())),
    })
}

/// `mkTestTask label`: a fresh promise registered under `label`, or `none` when one is.
#[lean_obj::lean_export("Lean.Server.Test.Cancel.mkTestTask", world, boxed)]
pub fn mk_test_task(label: LString) -> LOption<Promise<Obj>> {
    let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
    let r: LeanRef<Obj> =
        lean_ref(crate::lean_globals::lean::server::test::cancel::TEST_TASKS_REF.get());
    modify_get(&r, |m| {
        if hm::find_entry(&StrKeyOps, &m, &label.clone().into_obj()).is_some() {
            (LOption::none(), m)
        } else {
            let t = lean_types::externs::init::system::promise::result_q(&prom);
            let m = hm::insert(&StrKeyOps, m, label.clone().into_obj(), t.into_obj(), true);
            (LOption::some(prom.clone()), m)
        }
    })
}

/// `getSyncPromise label`: the promise registered under `label`, registering a fresh one.
#[lean_obj::lean_export("Lean.Server.Test.Cancel.getSyncPromise", world, boxed)]
pub fn get_sync_promise(label: LString) -> Promise<Obj> {
    let fresh: Promise<Obj> = lean_types::externs::init::system::promise::new();
    let r: LeanRef<Obj> =
        lean_ref(crate::lean_globals::lean::server::test::cancel::SYNC_PROMISES_REF.get());
    modify_get(&r, |m| {
        match hm::find_entry(&StrKeyOps, &m, &label.clone().into_obj()) {
            Some((_, p)) => (Promise::from_obj(p.clone()), m),
            None => {
                let m = hm::insert(
                    &StrKeyOps,
                    m,
                    label.clone().into_obj(),
                    fresh.clone().into_obj(),
                    true,
                );
                (fresh.clone(), m)
            }
        }
    })
}

/// `resolveSyncPromise label`.
#[lean_obj::lean_export("Lean.Server.Test.Cancel.resolveSyncPromise", world, boxed)]
pub fn resolve_sync_promise(label: LString) -> Obj {
    let p = get_sync_promise(label);
    lean_types::externs::init::system::promise::resolve(Obj::boxed(0), &p)
}

// ---------------------------------------------------------------------------------------------
// The elaborators without snapshots: `unblock`, `wait_for_test_task`, `wait_for_sync` and
// `block_until_cancelled`.

use lean_obj::closure::est_out;
use lean_types::init::prelude::{Syntax, TSyntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::monad::{CoreM, TacticM};

type TResult<T> = Result<T, Exception>;

fn core<'a, 'b>(t: &'b mut TacticM<'a>) -> &'b mut CoreM<'a> {
    t.inner_mut().inner_mut().inner_mut()
}

/// `throwUnsupportedSyntax`.
fn unsupported_syntax<T>() -> TResult<T> {
    Err(Exception::internal(
        crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// An `IO` action run in `TacticM` (`liftIO`, its error as `Exception.error ref (toString e)`).
fn lift_io(t: &mut TacticM<'_>, act: impl Fn() -> Result<(), IoError> + 'static) -> TResult<()> {
    // Run now by `liftIOCore`, on this thread (spec 003 FR13).
    let clo = Closure::from_fn_local(1, move |_| {
        est_out(act().map(|()| Obj::boxed(0)).map_err(Value::into_obj))
    });
    crate::env::core_m_ops::lift_io_core(core(t), clo.into_obj()).map(drop)
}

/// `IO.eprintln s` in `TacticM`.
fn eprintln_t(t: &mut TacticM<'_>, s: String) -> TResult<()> {
    lift_io(t, move || {
        let inst =
            Value::from_obj(Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj());
        slean_init::system::init::system::io::eprintln(inst, ::lean_obj::retype(LString::new(&s)))
            .map(drop)
    })
}

fn kind(last: &str) -> lean_types::init::prelude::Name {
    crate::server::support::name(&["Lean", "Server", "Test", "Cancel", last])
}

/// The string literal `stx[1]` (`TSyntax.getString`).
fn label_of(stx: &Syntax) -> LString {
    let l = slean_init::core_data::init::prelude::syntax_get_arg(stx, &lean_obj::Nat::small(1));
    slean_init::core_data::init::meta::defs::tsyntax_get_string(&TSyntax::from_obj(l.into_obj()))
}

/// `testTasksRef.get |>.get? label`.
fn test_task(label: &LString) -> Option<Obj> {
    let r: LeanRef<Obj> =
        lean_ref(crate::lean_globals::lean::server::test::cancel::TEST_TASKS_REF.get());
    let m = r.get();
    hm::find_entry(&StrKeyOps, &m, &label.clone().into_obj()).map(|(_, t)| t.clone())
}

/// `IO.wait t` on a `Task (Option Unit)`: whether it resolved.
fn wait_resolved(t: Obj) -> bool {
    let r: LOption<Obj> =
        lean_types::externs::init::system::io::io_wait::<LOption<Obj>>(Value::from_obj(t));
    r.get().is_some()
}

/// `unblock`: sets the shared token.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticUnblock_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_unblock(_t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(stx, &kind("tacticUnblock")) {
        return unsupported_syntax();
    }
    // `dbg_trace "unblocking!"`
    let _ = slean_init::system::init::system::io::eprintln_aux(LString::new("unblocking!"));
    slean_init::system::init::system::cancel_token::set(&get_unblocked_cancel_tk());
    Ok(Obj::boxed(0))
}

/// `wait_for_test_task label`: waits for the task registered under `label`.
#[lean_obj::lean_export("Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_test_task__1", boxed, red_arg(x0, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn elab_wait_for_test_task(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &kind("tacticWait_for_test_task_"),
    ) {
        return unsupported_syntax();
    }
    let label = label_of(&stx);
    match test_task(&label) {
        None => eprintln_t(
            t,
            format!(
                "wait_for_test_task: no task registered for {}",
                label.as_str()
            ),
        )?,
        Some(task) => {
            if !wait_resolved(task) {
                eprintln_t(
                    t,
                    format!(
                        "wait_for_test_task: task {} dropped without resolution",
                        label.as_str()
                    ),
                )?;
            }
        }
    }
    Ok(Obj::boxed(0))
}

/// `wait_for_sync label`: waits for the sync promise registered under `label`.
#[lean_obj::lean_export("Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_sync__1", boxed, red_arg(x0, x7 borrowed, void), red_arg_boxed, types(ret = "()"))]
pub fn elab_wait_for_sync(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &kind("tacticWait_for_sync_"),
    ) {
        return unsupported_syntax();
    }
    let lbl = label_of(&stx);
    let p = get_sync_promise(lbl.clone());
    if !wait_resolved(lean_types::externs::init::system::promise::result_q(&p).into_obj()) {
        eprintln_t(
            t,
            format!(
                "wait_for_sync: sync promise {} dropped without resolution",
                lbl.as_str()
            ),
        )?;
    }
    Ok(Obj::boxed(0))
}

/// `block_until_cancelled label`: registers a test task under `label` and blocks until the
/// elaboration is cancelled (resolving the task then), or waits for the registered one.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticBlock_until_cancelled__1",
    boxed,
    types(ret = "()")
)]
pub fn elab_block_until_cancelled(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &kind("tacticBlock_until_cancelled_"),
    ) {
        return unsupported_syntax();
    }
    let lbl = label_of(&stx);
    match mk_test_task(lbl.clone()).get().cloned() {
        None => {
            let Some(task) = test_task(&lbl) else {
                return unreachable_panic();
            };
            let _ = wait_resolved(task);
            Ok(Obj::boxed(0))
        }
        Some(prom) => {
            eprintln_t(t, format!("{}: blocked", lbl.as_str()))?;
            resolve_sync_promise(lbl);
            // `try while true do (Core.checkInterrupted; IO.sleep 10) finally prom.resolve ()`
            let r: TResult<Obj> = (|| loop {
                crate::env::core_m_ops::check_interrupted(core(t))?;
                lift_io(t, || {
                    slean_init::system::init::system::io::sleep(10);
                    Ok(())
                })?;
            })();
            lean_types::externs::init::system::promise::resolve(Obj::boxed(0), &prom);
            r
        }
    }
}

/// `unreachable!` at `Lean/Server/Test/Cancel.lean:302:50`.
fn unreachable_panic() -> TResult<Obj> {
    let inst: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(Obj::boxed(0));
    slean_init::system::init::util::panic_with_pos_with_decl(
        &inst,
        &LString::new("Lean.Server.Test.Cancel"),
        &LString::new(
            "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticBlock_until_cancelled__1",
        ),
        lean_obj::Nat::small(332),
        lean_obj::Nat::small(50),
        &LString::new("unreachable code has been reached"),
    );
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// The elaborators with snapshots and logs: `wait_for_cancel_once`, `wait_for_unblock`,
// `wait_for_unblock_async`, `wait_for_cancel_once_async`, `wait_for_main_cancel_once_async` and
// the command `wait_for_cancel_once_command`.

use lean_types::Task;
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::lean::elab::term::term_elab_m::{
    TacticParsedSnapshot, TacticParsedSnapshotApi, TacticParsedSnapshotInner,
    TacticParsedSnapshotInnerApi,
};
use lean_types::lean::language::basic::{
    Diagnostics, Snapshot, SnapshotApi, SnapshotBundleApi, SnapshotTask, SnapshotTaskApi,
    SnapshotTree, TransformedSnap, TransformedSnapApi,
};
use lean_types::lean::message::{MessageData, MessageDataApi, MessageDataContextApi};
use lean_types::lean::util::trace::{TraceState, TraceStateApi};
use lean_types::monad::{CommandM, MetaM, TermFamily, TermM};

const MODULE: &str = "Lean.Server.Test.Cancel";

/// The elaborator's declaration name (`decl_name%`), for the snapshots' descriptions and panics.
fn decl(elab: &str) -> String {
    format!(
        "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_{elab}"
    )
}

fn meta<'a, 'b>(t: &'b mut TacticM<'a>) -> &'b mut MetaM<'a> {
    t.inner_mut().inner_mut()
}

/// `MessageData` of a string literal (the coercion `.ofFormat (.text s)`).
fn msg_of_str(s: &str) -> MessageData {
    crate::data::vocab::message::message_of_format(Format::text(LString::new(s)))
}

/// `log msg` (severity `error`) in a monad over `MetaM` (`TacticM`, `TermElabM`): `logAt` at the
/// reference with `addMessageContextFull`'s context (the environment, the metavariable and local
/// contexts and the options), then CoreM's `MonadLog`, which these monads lift.
fn log_meta(m: &mut MetaM<'_>, msg: &str) -> TResult<()> {
    let lctx = m.ctx().lctx().clone();
    let mctx = m.get_state().mctx().clone();
    let core = m.inner_mut();
    let env = core.get_state().env().clone();
    let opts = core.ctx().to_cold().options().clone();
    let r = core.ctx().r#ref().clone();
    let data = MessageData::with_context(
        lean_types::lean::message::MessageDataContext::mk(env, mctx, lctx, opts),
        msg_of_str(msg),
    );
    // The context is in `data` already, so logAt's `addMessageContext` is the identity.
    let id_ctx = Value::from_obj(
        Closure::from_fn(4, |a| {
            est_out(Ok(a.into_iter().next().expect("the message")))
        })
        .into_obj(),
    );
    let act = crate::env::log::log_at(
        crate::lean_globals::lean::core_m::INST_MONAD_CORE_M
            .get()
            .clone(),
        crate::lean_globals::lean::core_m::INST_MONAD_LOG_CORE_M
            .get()
            .clone(),
        id_ctx,
        crate::lean_globals::lean::core_m::INST_MONAD_OPTIONS_CORE_M
            .get()
            .clone(),
        r,
        data,
        lean_types::lean::message::MessageSeverity::from_repr(2), // MessageSeverity.error
        false,
    );
    Closure::from_obj(act)
        .call(core, vec![])
        .map(drop)
        .map_err(Exception::from_obj)
}

/// `logInfo msg` in `CoreM`: runtime's (`crate::core::rt::log`).
fn log_info_core(core: &mut CoreM<'_>, msg: &str) -> TResult<()> {
    crate::core::rt::log::log_info(core, msg_of_str(msg))
}

/// `unreachable!` at `line:col` of `elab` in a `TermElabM`-based or `CoreM` monad: the panic
/// message, then the monad's `default` action, which throws the default exception.
fn unreachable_at<T>(elab: &str, line: usize, col: usize) -> TResult<T> {
    let inst: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(Obj::boxed(0));
    let _: Obj = slean_init::system::init::util::panic_with_pos_with_decl(
        &inst,
        &LString::new(MODULE),
        &LString::new(&decl(elab)),
        lean_obj::Nat::small(line),
        lean_obj::Nat::small(col),
        &LString::new("unreachable code has been reached"),
    );
    // `instInhabitedException`: `Inhabited` is a one-field structure, so the instance is its value.
    Err(Exception::from_obj(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .clone()
            .into_obj(),
    ))
}

/// `onceRef.modifyGet (fun old => (old, old.getD prom.result!))` (the reference holds
/// `Option (Task Unit)`).
fn take_once(r: &Obj, prom: &Promise<Obj>) -> LOption<Task<Obj>> {
    let r: LeanRef<LOption<Task<Obj>>> = lean_ref(r);
    let res = slean_init::system::init::system::promise::result_bang(prom);
    modify_get(&r, |old| {
        let new = old.get().cloned().unwrap_or(res);
        (old, LOption::some(new))
    })
}

/// `IO.sleep 30` until `tk` is set.
fn wait_until_set(tk: impl Fn() -> CancelToken) {
    loop {
        if slean_init::system::init::system::cancel_token::is_set(&tk()) {
            break;
        }
        slean_init::system::init::system::io::sleep(30);
    }
}

/// `tacSnap.new.resolve { transformed.raw := { diagnostics := …, stx := default, finished :=
/// default } }` with the message log so far.
fn resolve_tac_snap(t: &mut TacticM<'_>, elab: &str, line: usize, col: usize) -> TResult<()> {
    let Some(tac_snap) = t.inner_mut().ctx().tac_snap_q().get().cloned() else {
        return unreachable_at(elab, line, col);
    };
    let log = crate::env::core_m_ops::get_message_log(core(t))?;
    let diagnostics: Diagnostics = crate::elab::language::basic::of_message_log(log);
    let snap = Snapshot::mk(
        LString::new(&decl(elab)),
        diagnostics,
        LOption::none(),
        TraceState::mk(
            0,
            ::lean_obj::retype(crate::data::data::persistent_array::empty()),
        ),
        false,
    );
    let finished = lean_obj::Value::from_obj(
        crate::elab::language::basic::derived::lean_language_inst_inhabited_snapshot_task_default(
            crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_TACTIC_FINISHED_SNAPSHOT
                .get()
                .clone(),
        ),
    );
    let inner: TacticParsedSnapshotInner<TacticParsedSnapshot> = TacticParsedSnapshotInner::mk(
        snap,
        Syntax::from_obj(Obj::boxed(0)),
        LOption::none(),
        finished,
    );
    let raw = TransformedSnap::mk(
        inner,
        lean_obj::retype(
            crate::lean_globals::lean::language::basic::INST_INHABITED_SNAPSHOT_TREE_TRANSFORM_DEFAULT
                .get()
                .clone(),
        ),
    );
    let v = TacticParsedSnapshot::mk(raw, lean_obj::LArray::new());
    let _ = lean_types::externs::init::system::promise::resolve(v, tac_snap.new());
    Ok(())
}

/// `Core.logSnapshotTask { stx? := none, task := BaseIO.asTask (act ()), cancelTk? := tk }`.
fn log_async(core: &mut CoreM<'_>, act: Obj, cancel_tk: CancelToken) -> TResult<()> {
    let run = Closure::from_obj(act).apply1(Obj::boxed(0));
    let t: Task<SnapshotTree> =
        lean_types::externs::init::system::io::base_io_as_task(run, lean_obj::Nat::small(0));
    let none = LOption::none();
    let task = SnapshotTask::mk(
        none.clone(),
        crate::elab::language::basic::default_reporting_range(&none),
        LOption::some(cancel_tk),
        t,
    );
    crate::env::core_m_ops::log_snapshot_task(core, task).map(drop)
}

/// `wait_for_cancel_once`: on first use, sends "blocked", blocks until cancelled and eprints
/// "cancelled!"; later uses wait for that.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_cancel_once_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_cancel_once(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "tacticWait_for_cancel_once_1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx,
        &kind("tacticWait_for_cancel_once"),
    ) {
        return unsupported_syntax();
    }
    let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
    if let Some(task) = take_once(
        crate::lean_globals::lean::server::test::cancel::ONCE_REF.get(),
        &prom,
    )
    .get()
    {
        let _: Obj = lean_types::externs::init::system::io::io_wait(task.clone());
        return Ok(Obj::boxed(0));
    }
    let _ = slean_init::system::init::system::io::eprintln_aux(LString::new("blocked!"));
    log_meta(meta(t), "blocked")?;
    resolve_tac_snap(t, ELAB, 44, 37)?;
    let Some(cancel_tk) = core(t).ctx().to_cold().cancel_tk_q().get().cloned() else {
        return unreachable_at(ELAB, 52, 39);
    };
    wait_until_set(|| cancel_tk.clone());
    eprintln_t(t, "cancelled!".into())?;
    log_meta(meta(t), "cancelled (should never be visible)")?;
    let _ = lean_types::externs::init::system::promise::resolve(Obj::boxed(0), &prom);
    crate::env::core_m_ops::check_interrupted(core(t))?;
    Ok(Obj::boxed(0))
}

/// `wait_for_unblock`: sends "blocked" and waits for `unblock`; complains if cancelled first.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_unblock_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_unblock(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "tacticWait_for_unblock_1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx,
        &kind("tacticWait_for_unblock"),
    ) {
        return unsupported_syntax();
    }
    let Some(cancel_tk) = core(t).ctx().to_cold().cancel_tk_q().get().cloned() else {
        return unreachable_at(ELAB, 84, 39);
    };
    let _ = slean_init::system::init::system::io::eprintln_aux(LString::new("blocked!"));
    log_meta(meta(t), "blocked")?;
    resolve_tac_snap(t, ELAB, 89, 37)?;
    wait_until_set(get_unblocked_cancel_tk);
    if slean_init::system::init::system::cancel_token::is_set(&cancel_tk) {
        eprintln_t(t, "cancelled!".into())?;
        log_meta(meta(t), "cancelled (should never be visible)")?;
    }
    Ok(Obj::boxed(0))
}

/// `IO.eprintln s` in `TermElabM`.
fn eprintln_term(m: &mut TermM<'_>, s: &'static str) -> TResult<()> {
    let clo = Closure::from_fn(1, move |_| {
        let inst =
            Value::from_obj(Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj());
        est_out(
            slean_init::system::init::system::io::eprintln(
                inst,
                ::lean_obj::retype(LString::new(s)),
            )
            .map(|_| Obj::boxed(0))
            .map_err(Value::into_obj),
        )
    });
    crate::env::core_m_ops::lift_io_core(m.inner_mut().inner_mut(), clo.into_obj()).map(drop)
}

/// `wait_for_unblock_async`: a snapshot task that waits for `unblock`, then "blocked".
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_unblock_async_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_unblock_async(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "tacticWait_for_unblock_async_1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx,
        &kind("tacticWait_for_unblock_async"),
    ) {
        return unsupported_syntax();
    }
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let body = Closure::from_monadic_fn::<TermFamily>(1, |m, _| {
        let r: TResult<()> = (|| {
            let Some(cancel_tk) = m
                .inner_mut()
                .inner_mut()
                .ctx()
                .to_cold()
                .cancel_tk_q()
                .get()
                .cloned()
            else {
                return unreachable_at(ELAB, 113, 41);
            };
            wait_until_set(get_unblocked_cancel_tk);
            if slean_init::system::init::system::cancel_token::is_set(&cancel_tk) {
                eprintln_term(m, "cancelled!")?;
                log_meta(m.inner_mut(), "cancelled (should never be visible)")?;
            }
            Ok(())
        })();
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    });
    let act = crate::elab::term::term_elab_m::wrap_async_as_snapshot(
        t.inner_mut(),
        body.into_obj(),
        LOption::some(cancel_tk.clone()),
        LString::new(&decl(ELAB)),
    )?;
    log_async(core(t), act, cancel_tk)?;
    log_meta(meta(t), "blocked")?;
    Ok(Obj::boxed(0))
}

/// The body of the async `wait_for_*cancel_once*` tasks in `TermElabM`: waits for `cancel_tk`
/// (or the context's token, when `None`), then eprints "cancelled!" and resolves `prom`.
fn cancel_once_body(prom: Promise<Obj>, cancel_tk: Option<CancelToken>) -> Closure {
    // The promise and the token are the closure's captures (spec 003 FR13): the body runs in a
    // snapshot task, on another thread.
    let caps = vec![prom.into_obj(), LOption::from_option(cancel_tk).into_obj()];
    Closure::from_monadic_fn_with::<TermFamily>(caps, 1, |m, caps, _| {
        let prom = Promise::<Obj>::cast_ref(&caps[0]);
        let cancel_tk: Option<CancelToken> =
            LOption::<CancelToken>::cast_ref(&caps[1]).get().cloned();
        let r: TResult<()> = (|| {
            let tk = match &cancel_tk {
                Some(tk) => tk.clone(),
                None => {
                    let Some(tk) = m
                        .inner_mut()
                        .inner_mut()
                        .ctx()
                        .to_cold()
                        .cancel_tk_q()
                        .get()
                        .cloned()
                    else {
                        return unreachable_at("tacticWait_for_cancel_once_async_1", 147, 41);
                    };
                    tk
                }
            };
            wait_until_set(|| tk.clone());
            eprintln_term(m, "cancelled!")?;
            log_meta(m.inner_mut(), "cancelled (should never be visible)")?;
            let _ = lean_types::externs::init::system::promise::resolve(Obj::boxed(0), prom);
            crate::env::core_m_ops::check_interrupted(m.inner_mut().inner_mut())?;
            Ok(())
        })();
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    })
}

/// `wait_for_cancel_once_async`: like `wait_for_cancel_once`, waiting in a snapshot task for that
/// task's own cancellation.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_cancel_once_async_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_cancel_once_async(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "tacticWait_for_cancel_once_async_1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx,
        &kind("tacticWait_for_cancel_once_async"),
    ) {
        return unsupported_syntax();
    }
    let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
    if let Some(task) = take_once(
        crate::lean_globals::lean::server::test::cancel::ONCE_REF.get(),
        &prom,
    )
    .get()
    {
        let _: Obj = lean_types::externs::init::system::io::io_wait(task.clone());
        return Ok(Obj::boxed(0));
    }
    let cancel_tk = slean_init::system::init::system::cancel_token::new();
    let act = crate::elab::term::term_elab_m::wrap_async_as_snapshot(
        t.inner_mut(),
        cancel_once_body(prom, None).into_obj(),
        LOption::some(cancel_tk.clone()),
        LString::new(&decl(ELAB)),
    )?;
    log_async(core(t), act, cancel_tk)?;
    let _ = slean_init::system::init::system::io::eprintln_aux(LString::new("blocked!"));
    log_meta(meta(t), "blocked")?;
    Ok(Obj::boxed(0))
}

/// `wait_for_main_cancel_once_async`: like `wait_for_cancel_once_async`, waiting for the main
/// thread's token.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticWait_for_main_cancel_once_async_1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_main_cancel_once_async(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "tacticWait_for_main_cancel_once_async_1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx,
        &kind("tacticWait_for_main_cancel_once_async"),
    ) {
        return unsupported_syntax();
    }
    let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
    if let Some(task) = take_once(
        crate::lean_globals::lean::server::test::cancel::ONCE_REF.get(),
        &prom,
    )
    .get()
    {
        let _: Obj = lean_types::externs::init::system::io::io_wait(task.clone());
        return Ok(Obj::boxed(0));
    }
    let Some(cancel_tk) = core(t).ctx().to_cold().cancel_tk_q().get().cloned() else {
        return unreachable_at(ELAB, 177, 60);
    };
    let act = crate::elab::term::term_elab_m::wrap_async_as_snapshot(
        t.inner_mut(),
        cancel_once_body(prom, Some(cancel_tk.clone())).into_obj(),
        LOption::none(),
        LString::new(&decl(ELAB)),
    )?;
    log_async(core(t), act, cancel_tk)?;
    let _ = slean_init::system::init::system::io::eprintln_aux(LString::new("blocked!"));
    log_meta(meta(t), "blocked")?;
    Ok(Obj::boxed(0))
}

/// `wait_for_cancel_once_command n`: the command form, in `liftCoreM`.
#[lean_obj::lean_export(
    "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_commandWait_for_cancel_once_command__1",
    boxed,
    types(ret = "()")
)]
pub fn elab_wait_for_cancel_once_command(c: &mut CommandM<'_>, stx: Syntax) -> TResult<Obj> {
    const ELAB: &str = "commandWait_for_cancel_once_command__1";
    if !slean_init::core_data::init::prelude::syntax_is_of_kind(
        stx.clone(),
        &kind("commandWait_for_cancel_once_command_"),
    ) {
        return unsupported_syntax();
    }
    let body = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(0, |core, _| {
        let r: TResult<()> = (|| {
            let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
            if let Some(task) = take_once(
                crate::lean_globals::lean::server::test::cancel::CMD_ONCE_REF.get(),
                &prom,
            )
            .get()
            {
                let _: Obj = lean_types::externs::init::system::io::io_wait(task.clone());
                return Ok(());
            }
            let Some(cancel_tk) = core.ctx().to_cold().cancel_tk_q().get().cloned() else {
                return unreachable_at(ELAB, 209, 44);
            };
            // The token and the promise are the task body's captures (spec 003 FR13): it runs on
            // another thread.
            let caps = vec![cancel_tk.clone().into_obj(), prom.clone().into_obj()];
            let task_body = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                caps,
                1,
                |core, caps, _| {
                    let tk2 = CancelToken::cast_ref(&caps[0]);
                    let prom = Promise::<Obj>::cast_ref(&caps[1]);
                    let r: TResult<()> = (|| {
                        wait_until_set(|| tk2.clone());
                        let clo = Closure::from_fn(1, |_| {
                            let inst = Value::from_obj(
                                Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj(),
                            );
                            est_out(
                                slean_init::system::init::system::io::eprintln(
                                    inst,
                                    ::lean_obj::retype(LString::new("cancelled!")),
                                )
                                .map(|_| Obj::boxed(0))
                                .map_err(Value::into_obj),
                            )
                        });
                        crate::env::core_m_ops::lift_io_core(core, clo.into_obj())?;
                        log_info_core(core, "cancelled (should never be visible)")?;
                        let _ = lean_types::externs::init::system::promise::resolve(
                            Obj::boxed(0),
                            prom,
                        );
                        crate::env::core_m_ops::check_interrupted(core)?;
                        Ok(())
                    })();
                    r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
                },
            );
            let act = crate::env::core_m_ops::wrap_async_as_snapshot(
                core,
                task_body.into_obj(),
                LOption::none(),
                LString::new(&decl(ELAB)),
            )?;
            log_async(core, act, cancel_tk)?;
            log_info_core(core, "blocked")
        })();
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    });
    crate::elab::command::lift_core_m(c, body.into_obj())
}

// ----- The module's `meta initialize` references, as their `initFn`s (spec 002 FR24) -----

fn ref_none() -> Result<Obj, lean_types::init::system::io_error::Error> {
    Ok(LeanRef::<Obj>::alloc(LOption::<Obj>::none().into_obj())
        .as_obj()
        .clone())
}

/// The empty map (`{}`: `emptyWithCapacity 8`), in a new reference.
fn ref_empty_map() -> Result<Obj, lean_types::init::system::io_error::Error> {
    Ok(LeanRef::<Obj>::alloc(hm::empty(8)).as_obj().clone())
}

/// `meta initialize onceRef : IO.Ref (Option (Task Unit)) ← IO.mkRef none`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.3167384629._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_once_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    ref_none()
}

/// `meta initialize unblockedCancelTkRef : IO.Ref (Option IO.CancelToken) ← IO.mkRef none`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.2861725383._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_unblocked_cancel_tk_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    ref_none()
}

/// `meta initialize registerBuiltinAttribute { name := `wait_for_cancel_once, … }` (Cancel.lean:199).
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.3358870605._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_wait_for_cancel_once_attr() -> Result<Obj, lean_types::init::system::io_error::Error>
{
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let add = Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(3, |core, _args| {
        let r: TResult<()> = (|| {
            let prom: Promise<Obj> = lean_types::externs::init::system::promise::new();
            if let Some(task) = take_once(
                crate::lean_globals::lean::server::test::cancel::ONCE_REF.get(),
                &prom,
            )
            .get()
            {
                let _: Obj = lean_types::externs::init::system::io::io_wait(task.clone());
                return Ok(());
            }
            let cancel_tk = slean_init::system::init::system::cancel_token::new();
            let caps = vec![cancel_tk.clone().into_obj(), prom.clone().into_obj()];
            let task_body = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
                caps,
                1,
                |core, caps, _| {
                    let tk2 = CancelToken::cast_ref(&caps[0]);
                    let prom = Promise::<Obj>::cast_ref(&caps[1]);
                    let r: TResult<()> = (|| {
                        wait_until_set(|| tk2.clone());
                        let clo = Closure::from_fn(1, |_| {
                            let inst = Value::from_obj(
                                Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj(),
                            );
                            est_out(
                                slean_init::system::init::system::io::eprintln(
                                    inst,
                                    ::lean_obj::retype(LString::new("cancelled!")),
                                )
                                .map(|_| Obj::boxed(0))
                                .map_err(Value::into_obj),
                            )
                        });
                        crate::env::core_m_ops::lift_io_core(core, clo.into_obj())?;
                        log_info_core(core, "cancelled (should never be visible)")?;
                        let _ = lean_types::externs::init::system::promise::resolve(
                            Obj::boxed(0),
                            prom,
                        );
                        crate::env::core_m_ops::check_interrupted(core)?;
                        Ok(())
                    })();
                    r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
                },
            );
            let act = crate::env::core_m_ops::wrap_async_as_snapshot(
                core,
                task_body.into_obj(),
                LOption::some(cancel_tk.clone()),
                LString::new("Lean.Server.Test.Cancel.wait_for_cancel_once"),
            )?;
            log_async(core, act, cancel_tk)?;
            eprintln!("blocked!");
            log_info_core(core, "blocked")
        })();
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    });
    let nop_erase =
        Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, |_core, _| Ok(Obj::boxed(0)));
    let core = AttributeImplCore::mk(
        crate::core::rt::names::name(&["Lean", "Server", "Test", "Cancel", "wait_for_cancel_once"]),
        crate::core::rt::names::name(&["wait_for_cancel_once"]),
        LString::new("test helper: spawn a task that waits for its cancellation"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let attr = AttributeImpl::mk(
        core,
        add.into_obj(),
        nop_erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
    crate::env::attributes::register_builtin_attribute(attr)
}

/// `meta initialize cmdOnceRef : IO.Ref (Option (Task Unit)) ← IO.mkRef none`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.4281145543._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cmd_once_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    ref_none()
}

/// `meta initialize testTasksRef : IO.Ref (Std.HashMap String (Task (Option Unit))) ← IO.mkRef
/// {}`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.651650561._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_test_tasks_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    ref_empty_map()
}

/// `meta initialize syncPromisesRef : IO.Ref (Std.HashMap String (IO.Promise Unit)) ← IO.mkRef
/// {}`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Test.Cancel.0.Lean.Server.Test.Cancel.initFn._@.Lean.Server.Test.Cancel.1277954624._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sync_promises_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    ref_empty_map()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr5(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr5";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.commandWait_for_cancel_once_command_", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_commandwait_for_cancel_once_command "Lean.Server.Test.Cancel.commandWait_for_cancel_once_command_" = {
        let v1675_x_1 = s("num");
        let v1676_x_1 = f_l_lean_name_mkstr1(v1675_x_1.clone());
        let v1677_x_1 = ctor(0, [v1676_x_1.clone()], 0).finish();
        let v1673_x_1 = s("wait_for_cancel_once_command");
        let v1677_x_2 = ctor(5, [v1673_x_1.clone()], 0).finish();
        let v1677_x_3 = c_l_lean_server_test_cancel_commandwait_for_cancel_once_command_00_closed_3();
        let v1670_x_1 = ctor(2, [v1677_x_3.clone(), v1677_x_2.clone(), v1677_x_1.clone()], 0).finish();
        let v1670_x_2 = nat(1022);
        let v1669_x_1 = s("commandWait_for_cancel_once_command_");
        let v1669_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1669_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1669_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1669_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1670_x_3 = f_l_lean_name_mkstr5(v1669_x_5.clone(), v1669_x_4.clone(), v1669_x_3.clone(), v1669_x_2.clone(), v1669_x_1.clone());
        ctor(3, [v1670_x_3.clone(), v1670_x_2.clone(), v1670_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_commandwait_for_cancel_once_command_00_closed_3 "Lean.Server.Test.Cancel.commandWait_for_cancel_once_command_._closed_3" = {
        let x_1 = s("andthen");
        f_l_lean_name_mkstr1(x_1.clone())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticBlock_until_cancelled_", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticblock_until_cancelled "Lean.Server.Test.Cancel.tacticBlock_until_cancelled_" = {
        let v1682_x_1 = c_l_lean_server_test_cancel_tacticwait_for_test_task_00_closed_6();
        let v1681_x_1 = 0u8;
        let v1681_x_2 = s("block_until_cancelled");
        let v1682_x_2 = ctor(6, [v1681_x_2.clone()], 1).u8(0, v1681_x_1).finish();
        let v1682_x_3 = c_l_lean_server_test_cancel_commandwait_for_cancel_once_command_00_closed_3();
        let v1683_x_1 = ctor(2, [v1682_x_3.clone(), v1682_x_2.clone(), v1682_x_1.clone()], 0).finish();
        let v1683_x_2 = nat(1022);
        let v1679_x_1 = s("tacticBlock_until_cancelled_");
        let v1679_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1679_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1679_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1679_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1683_x_3 = f_l_lean_name_mkstr5(v1679_x_5.clone(), v1679_x_4.clone(), v1679_x_3.clone(), v1679_x_2.clone(), v1679_x_1.clone());
        ctor(3, [v1683_x_3.clone(), v1683_x_2.clone(), v1683_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticUnblock", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticunblock "Lean.Server.Test.Cancel.tacticUnblock" = {
        let v1687_x_1 = 0u8;
        let v1687_x_2 = s("unblock");
        let v1688_x_1 = ctor(6, [v1687_x_2.clone()], 1).u8(0, v1687_x_1).finish();
        let v1688_x_2 = nat(1024);
        let v1685_x_1 = s("tacticUnblock");
        let v1685_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1685_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1685_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1685_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1688_x_3 = f_l_lean_name_mkstr5(v1685_x_5.clone(), v1685_x_4.clone(), v1685_x_3.clone(), v1685_x_2.clone(), v1685_x_1.clone());
        ctor(3, [v1688_x_3.clone(), v1688_x_2.clone(), v1688_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_cancel_once", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_cancel_once "Lean.Server.Test.Cancel.tacticWait_for_cancel_once" = {
        let v1697_x_1 = 0u8;
        let v1697_x_2 = s("wait_for_cancel_once");
        let v1698_x_1 = ctor(6, [v1697_x_2.clone()], 1).u8(0, v1697_x_1).finish();
        let v1698_x_2 = nat(1024);
        let v1695_x_1 = s("tacticWait_for_cancel_once");
        let v1695_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1695_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1695_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1695_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1698_x_3 = f_l_lean_name_mkstr5(v1695_x_5.clone(), v1695_x_4.clone(), v1695_x_3.clone(), v1695_x_2.clone(), v1695_x_1.clone());
        ctor(3, [v1698_x_3.clone(), v1698_x_2.clone(), v1698_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_cancel_once_async", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_cancel_once_async "Lean.Server.Test.Cancel.tacticWait_for_cancel_once_async" = {
        let v1692_x_1 = 0u8;
        let v1692_x_2 = s("wait_for_cancel_once_async");
        let v1693_x_1 = ctor(6, [v1692_x_2.clone()], 1).u8(0, v1692_x_1).finish();
        let v1693_x_2 = nat(1024);
        let v1690_x_1 = s("tacticWait_for_cancel_once_async");
        let v1690_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1690_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1690_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1690_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1693_x_3 = f_l_lean_name_mkstr5(v1690_x_5.clone(), v1690_x_4.clone(), v1690_x_3.clone(), v1690_x_2.clone(), v1690_x_1.clone());
        ctor(3, [v1693_x_3.clone(), v1693_x_2.clone(), v1693_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0 "Lean.Server.Test.Cancel.tacticWait_for_cancel_once._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1 "Lean.Server.Test.Cancel.tacticWait_for_cancel_once._closed_1" = { s("Server") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2 "Lean.Server.Test.Cancel.tacticWait_for_cancel_once._closed_2" = { s("Test") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3 "Lean.Server.Test.Cancel.tacticWait_for_cancel_once._closed_3" = { s("Cancel") } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_main_cancel_once_async", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_main_cancel_once_async "Lean.Server.Test.Cancel.tacticWait_for_main_cancel_once_async" = {
        let v1702_x_1 = 0u8;
        let v1702_x_2 = s("wait_for_main_cancel_once_async");
        let v1703_x_1 = ctor(6, [v1702_x_2.clone()], 1).u8(0, v1702_x_1).finish();
        let v1703_x_2 = nat(1024);
        let v1700_x_1 = s("tacticWait_for_main_cancel_once_async");
        let v1700_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1700_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1700_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1700_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1703_x_3 = f_l_lean_name_mkstr5(v1700_x_5.clone(), v1700_x_4.clone(), v1700_x_3.clone(), v1700_x_2.clone(), v1700_x_1.clone());
        ctor(3, [v1703_x_3.clone(), v1703_x_2.clone(), v1703_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_sync_", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_sync "Lean.Server.Test.Cancel.tacticWait_for_sync_" = {
        let v1708_x_1 = c_l_lean_server_test_cancel_tacticwait_for_test_task_00_closed_6();
        let v1707_x_1 = 0u8;
        let v1707_x_2 = s("wait_for_sync ");
        let v1708_x_2 = ctor(6, [v1707_x_2.clone()], 1).u8(0, v1707_x_1).finish();
        let v1708_x_3 = c_l_lean_server_test_cancel_commandwait_for_cancel_once_command_00_closed_3();
        let v1709_x_1 = ctor(2, [v1708_x_3.clone(), v1708_x_2.clone(), v1708_x_1.clone()], 0).finish();
        let v1709_x_2 = nat(1022);
        let v1705_x_1 = s("tacticWait_for_sync_");
        let v1705_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1705_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1705_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1705_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1709_x_3 = f_l_lean_name_mkstr5(v1705_x_5.clone(), v1705_x_4.clone(), v1705_x_3.clone(), v1705_x_2.clone(), v1705_x_1.clone());
        ctor(3, [v1709_x_3.clone(), v1709_x_2.clone(), v1709_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_test_task_", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_test_task "Lean.Server.Test.Cancel.tacticWait_for_test_task_" = {
        let v1716_x_1 = c_l_lean_server_test_cancel_tacticwait_for_test_task_00_closed_6();
        let v1713_x_1 = 0u8;
        let v1713_x_2 = s("wait_for_test_task ");
        let v1716_x_2 = ctor(6, [v1713_x_2.clone()], 1).u8(0, v1713_x_1).finish();
        let v1716_x_3 = c_l_lean_server_test_cancel_commandwait_for_cancel_once_command_00_closed_3();
        let v1717_x_1 = ctor(2, [v1716_x_3.clone(), v1716_x_2.clone(), v1716_x_1.clone()], 0).finish();
        let v1717_x_2 = nat(1022);
        let v1711_x_1 = s("tacticWait_for_test_task_");
        let v1711_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1711_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1711_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1711_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1717_x_3 = f_l_lean_name_mkstr5(v1711_x_5.clone(), v1711_x_4.clone(), v1711_x_3.clone(), v1711_x_2.clone(), v1711_x_1.clone());
        ctor(3, [v1717_x_3.clone(), v1717_x_2.clone(), v1717_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_server_test_cancel_tacticwait_for_test_task_00_closed_6 "Lean.Server.Test.Cancel.tacticWait_for_test_task_._closed_6" = {
        let v1715_x_1 = s("str");
        let x_1 = f_l_lean_name_mkstr1(v1715_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_unblock", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_unblock "Lean.Server.Test.Cancel.tacticWait_for_unblock" = {
        let v1726_x_1 = 0u8;
        let v1726_x_2 = s("wait_for_unblock");
        let v1727_x_1 = ctor(6, [v1726_x_2.clone()], 1).u8(0, v1726_x_1).finish();
        let v1727_x_2 = nat(1024);
        let v1724_x_1 = s("tacticWait_for_unblock");
        let v1724_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1724_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1724_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1724_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1727_x_3 = f_l_lean_name_mkstr5(v1724_x_5.clone(), v1724_x_4.clone(), v1724_x_3.clone(), v1724_x_2.clone(), v1724_x_1.clone());
        ctor(3, [v1727_x_3.clone(), v1727_x_2.clone(), v1727_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Server.Test.Cancel.tacticWait_for_unblock_async", module = "Lean.Server.Test.Cancel")] pub c_l_lean_server_test_cancel_tacticwait_for_unblock_async "Lean.Server.Test.Cancel.tacticWait_for_unblock_async" = {
        let v1721_x_1 = 0u8;
        let v1721_x_2 = s("wait_for_unblock_async");
        let v1722_x_1 = ctor(6, [v1721_x_2.clone()], 1).u8(0, v1721_x_1).finish();
        let v1722_x_2 = nat(1024);
        let v1719_x_1 = s("tacticWait_for_unblock_async");
        let v1719_x_2 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_3();
        let v1719_x_3 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_2();
        let v1719_x_4 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_1();
        let v1719_x_5 = c_l_lean_server_test_cancel_tacticwait_for_cancel_once_closed_0();
        let v1722_x_3 = f_l_lean_name_mkstr5(v1719_x_5.clone(), v1719_x_4.clone(), v1719_x_3.clone(), v1719_x_2.clone(), v1719_x_1.clone());
        ctor(3, [v1722_x_3.clone(), v1722_x_2.clone(), v1722_x_1.clone()], 0).finish()
    } }
}
