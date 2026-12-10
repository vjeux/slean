//! Port of `Lean.Server.Test.Cancel` (`src/Lean/Server/Test/Cancel.lean`): the test helpers'
//! references and promises. The tactic and command elaborators stay compiled for now.

use lean_containers::hash_map::raw as hm;
use lean_containers::key::KeyOps;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Obj, Value};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::init::system::promise::Promise;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};

use lean_calls::init::system::{cancel_token as tk, promise as pr};
use lean_calls::lean::server::test::cancel as refs;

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
        let inst = lean_calls::init::prelude::INST_HASHABLE_STRING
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
pub fn get_unblocked_cancel_tk() -> CancelToken {
    let fresh = tk::new();
    let r: LeanRef<LOption<CancelToken>> = lean_ref(refs::UNBLOCKED_CANCEL_TK_REF.get());
    modify_get(&r, |old| match old.get() {
        Some(t) => (t.clone(), old.clone()),
        None => (fresh.clone(), LOption::some(fresh.clone())),
    })
}

/// `mkTestTask label`: a fresh promise registered under `label`, or `none` when one is.
pub fn mk_test_task(label: LString) -> LOption<Promise<Obj>> {
    let prom: Promise<Obj> = pr::new();
    let r: LeanRef<Obj> = lean_ref(refs::TEST_TASKS_REF.get());
    modify_get(&r, |m| {
        if hm::find_entry(&StrKeyOps, &m, &label.clone().into_obj()).is_some() {
            (LOption::none(), m)
        } else {
            let t = pr::result_q(&prom);
            let m = hm::insert(&StrKeyOps, m, label.clone().into_obj(), t.into_obj(), true);
            (LOption::some(prom.clone()), m)
        }
    })
}

/// `getSyncPromise label`: the promise registered under `label`, registering a fresh one.
pub fn get_sync_promise(label: LString) -> Promise<Obj> {
    let fresh: Promise<Obj> = pr::new();
    let r: LeanRef<Obj> = lean_ref(refs::SYNC_PROMISES_REF.get());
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
pub fn resolve_sync_promise(label: LString) -> Obj {
    let p = get_sync_promise(label);
    pr::resolve(Obj::boxed(0), &p)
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
        lean_calls::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
            .get()
            .clone(),
        lean_calls::lean::data::kv_map::EMPTY.get().clone(),
    ))
}

/// An `IO` action run in `TacticM` (`liftIO`, its error as `Exception.error ref (toString e)`).
fn lift_io(t: &mut TacticM<'_>, act: impl Fn() -> Result<(), IoError> + 'static) -> TResult<()> {
    let clo = Closure::from_fn(1, move |_| {
        est_out(act().map(|()| Obj::boxed(0)).map_err(Value::into_obj))
    });
    lean_calls::lean::core_m::lift_io_core::<Obj>(core(t), clo.into_obj()).map(drop)
}

/// `IO.eprintln s` in `TacticM`.
fn eprintln_t(t: &mut TacticM<'_>, s: String) -> TResult<()> {
    lift_io(t, move || {
        let inst =
            Value::from_obj(Closure::from_fn(1, |a| a.into_iter().next().unwrap()).into_obj());
        lean_calls::init::system::io::eprintln::<LString>(inst, LString::new(&s)).map(drop)
    })
}

fn kind(last: &str) -> lean_types::init::prelude::Name {
    crate::support::name(&["Lean", "Server", "Test", "Cancel", last])
}

/// The string literal `stx[1]` (`TSyntax.getString`).
fn label_of(stx: &Syntax) -> LString {
    let l = lean_calls::init::prelude::get_arg(stx, &lean_obj::Nat::small(1));
    lean_calls::init::meta::defs::get_string(&TSyntax::from_obj(l.into_obj()))
}

/// `testTasksRef.get |>.get? label`.
fn test_task(label: &LString) -> Option<Obj> {
    let r: LeanRef<Obj> = lean_ref(refs::TEST_TASKS_REF.get());
    let m = r.get();
    hm::find_entry(&StrKeyOps, &m, &label.clone().into_obj()).map(|(_, t)| t.clone())
}

/// `IO.wait t` on a `Task (Option Unit)`: whether it resolved.
fn wait_resolved(t: Obj) -> bool {
    let r: LOption<Obj> = lean_calls::init::system::io::io_wait::<LOption<Obj>>(Value::from_obj(t));
    r.get().is_some()
}

/// `unblock`: sets the shared token.
pub fn elab_unblock(_t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !lean_calls::init::prelude::is_of_kind(stx, &kind("tacticUnblock")) {
        return unsupported_syntax();
    }
    // `dbg_trace "unblocking!"`
    let _ = lean_calls::init::system::io::eprintln_aux(LString::new("unblocking!"));
    tk::set(&get_unblocked_cancel_tk());
    Ok(Obj::boxed(0))
}

/// `wait_for_test_task label`: waits for the task registered under `label`.
pub fn elab_wait_for_test_task(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), &kind("tacticWait_for_test_task_")) {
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
pub fn elab_wait_for_sync(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), &kind("tacticWait_for_sync_")) {
        return unsupported_syntax();
    }
    let lbl = label_of(&stx);
    let p = get_sync_promise(lbl.clone());
    if !wait_resolved(pr::result_q(&p).into_obj()) {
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
pub fn elab_block_until_cancelled(t: &mut TacticM<'_>, stx: Syntax) -> TResult<Obj> {
    if !lean_calls::init::prelude::is_of_kind(stx.clone(), &kind("tacticBlock_until_cancelled_")) {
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
                lean_calls::lean::core_m::check_interrupted(core(t))?;
                lift_io(t, || {
                    lean_calls::init::system::io::sleep(10);
                    Ok(())
                })?;
            })();
            pr::resolve(Obj::boxed(0), &prom);
            r
        }
    }
}

/// `unreachable!` at `Lean/Server/Test/Cancel.lean:302:50`.
fn unreachable_panic() -> TResult<Obj> {
    let inst: lean_types::init::prelude::Inhabited<Obj> = Value::from_obj(Obj::boxed(0));
    lean_calls::init::util::panic_with_pos_with_decl(
        &inst,
        &LString::new("Lean.Server.Test.Cancel"),
        &LString::new(
            "Lean.Server.Test.Cancel._aux_Lean_Server_Test_Cancel___elabRules_Lean_Server_Test_Cancel_tacticBlock_until_cancelled__1",
        ),
        lean_obj::Nat::small(302),
        lean_obj::Nat::small(50),
        &LString::new("unreachable code has been reached"),
    );
    Ok(Obj::boxed(0))
}
