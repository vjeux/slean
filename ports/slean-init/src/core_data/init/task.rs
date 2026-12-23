//! `Init.Task` (`src/Init/Task.lean`, Lean 4, Apache 2.0): `Task.mapList`, which maps a function
//! over the results of a list of tasks, chained with `Task.bind` and ending in a `Task.map` (or a
//! `Task.spawn`/`Task.pure` for no tasks) (spec 002 FR29). The continuations are paps of the
//! ported lambdas below, never Rust closures.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};
use lean_types::containers::ListView;

use lean_types::{List, ListApi};

lean_obj::import! {
    fn task_spawn_core(c: Obj, prio: u32, keep_alive: bool) -> Obj = "lean_task_spawn_core";
    fn task_pure(a: Obj) -> Obj = "lean_task_pure";
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: bool, keep_alive: bool) -> Obj = "lean_task_map_core";
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: bool, keep_alive: bool) -> Obj = "lean_task_bind_core";
    pap fn p_go_lam_0(acc: Obj, f: Obj) -> Closure = "l___private_Init_Task_0__Task_mapList_go___redArg___lam__0" / 3;
    pap fn p_go_lam_1(acc: Obj, f: Obj) -> Closure = "l___private_Init_Task_0__Task_mapList_go___redArg___lam__1" / 3;
    pap fn p_go_lam_2(acc: Obj, f: Obj, prio: Obj, sync: Obj, ts: Obj) -> Closure = "l___private_Init_Task_0__Task_mapList_go___redArg___lam__2___boxed" / 6;
}

/// A task priority (`Task.Priority`, a `Nat`) as the runtime takes it.
fn prio_u32(prio: &Obj) -> u32 {
    prio.unbox()
        .map_or(u32::MAX, |p| p.min(u32::MAX as usize) as u32)
}

/// `acc.reverse` as a list object.
fn reversed(acc: Obj) -> Obj {
    let mut v: Vec<Obj> = List::<Obj>::from_obj(acc).iter().cloned().collect();
    v.reverse();
    List::from_vec(v).into_obj()
}

/// `Task.mapList.go f prio sync tasks acc` (private, `_redArg`): the results so far in `acc`
/// (last first), the rest of `tasks` bound one after the other, `f` over all of them at the end.
#[lean_obj::lean_export("_private.Init.Task.0.Task.mapList.go._redArg", boxed)]
pub fn task_map_list_go(f: Obj, prio: Obj, sync: u8, tasks: Obj, acc: Obj) -> Obj {
    go(
        f,
        prio,
        sync != 0,
        List::from_obj(tasks),
        List::from_obj(acc),
    )
}

fn go(f: Obj, prio: Obj, sync: bool, tasks: List<Obj>, acc: List<Obj>) -> Obj {
    let p = prio_u32(&prio);
    match tasks.view() {
        ListView::Nil => {
            if sync {
                task_pure(Closure::from_obj(f).into_apply1(reversed(acc.into_obj())))
            } else {
                task_spawn_core(p_go_lam_0(acc.into_obj(), f).into_obj(), p, false)
            }
        }
        ListView::Cons { head, tail } => match tail.view() {
            ListView::Nil => task_map_core(
                p_go_lam_1(acc.into_obj(), f).into_obj(),
                head.clone(),
                p,
                sync,
                false,
            ),
            ListView::Cons { .. } => {
                let k = p_go_lam_2(
                    acc.into_obj(),
                    f,
                    prio,
                    Obj::boxed(sync as usize),
                    tail.clone().into_obj(),
                );
                task_bind_core(head.clone(), k.into_obj(), p, sync, false)
            }
        },
    }
}

/// `go`'s last step for no tasks (`_lam_0 acc f ()`): `f acc.reverse`.
#[lean_obj::lean_export("_private.Init.Task.0.Task.mapList.go._redArg._lam_0")]
pub fn task_map_list_go_lam_0(acc: Obj, f: Obj, _unit: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(reversed(acc))
}

/// `go`'s last step (`_lam_1 acc f a`): `f (a :: acc).reverse`.
#[lean_obj::lean_export("_private.Init.Task.0.Task.mapList.go._redArg._lam_1")]
pub fn task_map_list_go_lam_1(acc: Obj, f: Obj, a: Obj) -> Obj {
    let acc = List::cons(a, List::<Obj>::from_obj(acc)).into_obj();
    Closure::from_obj(f).into_apply1(reversed(acc))
}

/// `go`'s step (`_lam_2 acc f prio sync ts a`): `go f prio sync ts (a :: acc)`.
#[lean_obj::lean_export("_private.Init.Task.0.Task.mapList.go._redArg._lam_2", boxed)]
pub fn task_map_list_go_lam_2(acc: Obj, f: Obj, prio: Obj, sync: u8, ts: Obj, a: Obj) -> Obj {
    let acc = List::cons(a, List::<Obj>::from_obj(acc));
    go(f, prio, sync != 0, List::from_obj(ts), acc)
}

/// `Task.mapList f tasks prio sync` (`_redArg`): `f` over the results of `tasks`, in order.
#[lean_obj::lean_export("Task.mapList._redArg", boxed)]
pub fn task_map_list(f: Obj, tasks: Obj, prio: Obj, sync: u8) -> Obj {
    go(f, prio, sync != 0, List::from_obj(tasks), List::nil())
}
