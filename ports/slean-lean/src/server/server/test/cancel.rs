//! Port of `Lean.Server.Test.Cancel` (`src/Lean/Server/Test/Cancel.lean`): the test helpers'
//! references and promises, and its tactic and command elaborators.

use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LString, Obj, Value};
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
        let r = Closure::from_obj(inst).into_apply1(k.clone());
        Boxed::<u64>::cast_ref(&r).get()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        LString::cast_ref(a).as_bytes() == LString::cast_ref(b).as_bytes()
    }
}

/// `mkTestTask label`: a fresh promise registered under `label`, or `none` when one is.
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
    lean_types::externs::init::system::promise::resolve(Obj::boxed(0), &p);
    Obj::boxed(0)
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
        lean_obj::Nat::small(302),
        lean_obj::Nat::small(50),
        &LString::new("unreachable code has been reached"),
    );
    Ok(Obj::boxed(0))
}

// ---------------------------------------------------------------------------------------------
// The elaborators with snapshots and logs: `wait_for_cancel_once`, `wait_for_unblock`,
// `wait_for_unblock_async`, `wait_for_cancel_once_async`, `wait_for_main_cancel_once_async` and
// the command `wait_for_cancel_once_command`.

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
