//! Port of `Lean.Server.AsyncList` (`src/Lean/Server/AsyncList.lean`): lists whose `delayed`
//! suffixes are server tasks being evaluated asynchronously, ending in an `ε` on failure, with
//! its `Inhabited` and `Coe` instances.
//!
//! Type parameters are erased (`ε` and `α` values are `Obj`); predicates are the caller's Lean
//! closures (`α → Bool`, the result boxed). Continuations handed to tasks capture
//! [`Shared`] values: they may run on the thread finishing the task.

use crate::server::server::server_task::{
    self, base_io_as_task, bind_cheap, has_finished, map_cheap,
};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Shared, Value};
use lean_types::init::core::{Sum, SumApi, SumView};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::lean::server::async_list::{AsyncList, AsyncListApi, AsyncListView};
use lean_types::lean::server::server_task::ServerTask;
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi, Prod, ProdApi};

type AL = AsyncList<Obj, Obj>;

/// `p a` for a Lean predicate `α → Bool`.
fn test(p: &Obj, a: &Obj) -> bool {
    Closure::from_obj(p.clone()).apply1(a.clone()).unbox() == Some(1)
}

fn pair(a: impl Value, b: impl Value) -> Obj {
    Prod::<Obj, Obj>::new(a.into_obj(), b.into_obj()).into_obj()
}

fn triple(a: impl Value, b: impl Value, c: impl Value) -> Obj {
    pair(a, pair(b, c))
}

/// `Lean.AsyncList.ofList`: `List.foldr AsyncList.cons AsyncList.nil`.
#[lean_obj::lean_export("Lean.AsyncList.ofList", erased = [0, 1], red_arg(x2))]
pub fn of_list(l: List<Obj>) -> AL {
    let xs: Vec<Obj> = l.iter().cloned().collect();
    xs.into_iter()
        .rev()
        .fold(AL::nil(), |acc, x| AL::cons(x, acc))
}

/// `Lean.AsyncList.waitUntil p xs`: a task returning the prefix up to and including the first
/// element satisfying `p` (the whole list when none does), and the terminating error, if any.
#[lean_obj::lean_export("Lean.AsyncList.waitUntil", erased = [0, 1], red_arg(x2, x3))]
pub fn wait_until(p: Obj, xs: AL) -> ServerTask<Obj> {
    match xs.view() {
        AsyncListView::Cons { hd, tl } => {
            if !test(&p, hd) {
                let hd = Shared::new(hd.clone());
                let k = crate::server::support::closure_fn(1, move |args| {
                    let r = Prod::<List<Obj>, Obj>::from_obj(args.into_iter().next().unwrap());
                    let (l, e) = r.view();
                    pair(List::cons(hd.get().clone(), l.clone()), e.clone())
                });
                map_cheap(k.into_obj(), wait_until(p, tl.clone()))
            } else {
                server_task::pure(pair(
                    List::from_vec(vec![hd.clone()]),
                    LOption::<Obj>::none(),
                ))
            }
        }
        AsyncListView::Nil => server_task::pure(pair(List::<Obj>::nil(), LOption::<Obj>::none())),
        AsyncListView::Delayed { tl } => {
            let p = Shared::new(p);
            let k = crate::server::support::closure_fn(1, move |args| {
                let r = Except::<Obj, AL>::from_obj(args.into_iter().next().unwrap());
                match r.view() {
                    ExceptView::Ok { a0 } => wait_until(p.get().clone(), a0.clone()).into_obj(),
                    ExceptView::Error { a0 } => {
                        server_task::pure(pair(List::<Obj>::nil(), LOption::some(a0.clone())))
                            .into_obj()
                    }
                    _ => unreachable!(),
                }
            });
            bind_cheap(ServerTask::from_obj(tl.clone().into_obj()), k.into_obj())
        }
        _ => unreachable!(),
    }
}

/// `Lean.AsyncList.waitAll`: `waitUntil (fun _ => false)`.
#[lean_obj::lean_export("Lean.AsyncList.waitAll", erased = [0, 1], red_arg(x2))]
pub fn wait_all(xs: AL) -> ServerTask<Obj> {
    let never = crate::server::support::closure_fn(1, |_| Obj::boxed(0));
    wait_until(never.into_obj(), xs)
}

/// `Lean.AsyncList.waitFind? p xs`: like `List.find?`, waiting for delayed tails; a tail's
/// terminating value is thrown.
#[lean_obj::lean_export("Lean.AsyncList.waitFind?", erased = [0, 1], red_arg(x2, x3))]
pub fn wait_find_q(p: Obj, xs: AL) -> ServerTask<Obj> {
    match xs.view() {
        AsyncListView::Nil => {
            server_task::pure(Except::<Obj, Obj>::ok(LOption::<Obj>::none().into_obj()).into_obj())
        }
        AsyncListView::Cons { hd, tl } => {
            if test(&p, hd) {
                server_task::pure(
                    Except::<Obj, Obj>::ok(LOption::some(hd.clone()).into_obj()).into_obj(),
                )
            } else {
                wait_find_q(p, tl.clone())
            }
        }
        AsyncListView::Delayed { tl } => {
            let p = Shared::new(p);
            let k = crate::server::support::closure_fn(1, move |args| {
                let r = Except::<Obj, AL>::from_obj(args.into_iter().next().unwrap());
                match r.view() {
                    ExceptView::Ok { a0 } => wait_find_q(p.get().clone(), a0.clone()).into_obj(),
                    ExceptView::Error { a0 } => {
                        server_task::pure(Except::<Obj, Obj>::error(a0.clone()).into_obj())
                            .into_obj()
                    }
                    _ => unreachable!(),
                }
            });
            bind_cheap(ServerTask::from_obj(tl.clone().into_obj()), k.into_obj())
        }
        _ => unreachable!(),
    }
}

/// `Lean.AsyncList.getFinishedPrefix xs` (BaseIO): the already computed prefix, the terminating
/// error if computation ended with one, and whether the whole list was returned.
#[lean_obj::lean_export("Lean.AsyncList.getFinishedPrefix", erased = [0, 1], world, boxed, red_arg(x2, void), red_arg_boxed)]
pub fn get_finished_prefix(xs: AL) -> Obj {
    let mut items = Vec::new();
    let mut cur = xs;
    let (err, complete) = loop {
        let next = match cur.view() {
            AsyncListView::Cons { hd, tl } => {
                items.push(hd.clone());
                tl.clone()
            }
            AsyncListView::Nil => break (LOption::<Obj>::none(), true),
            AsyncListView::Delayed { tl } => {
                let t = ServerTask::<Obj>::from_obj(tl.clone().into_obj());
                if has_finished(&t) {
                    let r = Except::<Obj, AL>::from_obj(server_task::wait(t));
                    match r.view() {
                        ExceptView::Ok { a0 } => a0.clone(),
                        ExceptView::Error { a0 } => break (LOption::some(a0.clone()), true),
                        _ => unreachable!(),
                    }
                } else {
                    break (LOption::<Obj>::none(), false);
                }
            }
            _ => unreachable!(),
        };
        cur = next;
    };
    triple(
        List::from_vec(items),
        err,
        Obj::boxed(usize::from(complete)),
    )
}

/// `Lean.AsyncList.getFinishedPrefixWithTimeout xs timeoutMs cancelTks` (BaseIO): the finished
/// prefix, waiting up to `timeoutMs` (0: not at all) or until a cancellation task finishes.
#[lean_obj::lean_export("Lean.AsyncList.getFinishedPrefixWithTimeout", erased = [0, 1], world, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
pub fn get_finished_prefix_with_timeout(
    xs: AL,
    timeout_ms: u32,
    cancel_tks: List<ServerTask<Obj>>,
) -> Obj {
    let timeout_task = if timeout_ms == 0 {
        server_task::pure(Sum::<Obj, Obj>::inl(Obj::boxed(0)).into_obj())
    } else {
        let act = crate::server::support::closure_fn(1, move |_world| {
            let _ = slean_init::system::init::system::io::sleep(timeout_ms);
            Sum::<Obj, Obj>::inl(Obj::boxed(0)).into_obj()
        });
        base_io_as_task(act.into_obj())
    };
    get_finished_prefix_with_timeout_go(
        cancel_tks,
        ServerTask::from_obj(timeout_task.into_obj()),
        xs,
    )
}

/// `Lean.AsyncList.getFinishedPrefixWithTimeout.go`.
#[lean_obj::lean_export("_private.Lean.Server.AsyncList.0.Lean.AsyncList.getFinishedPrefixWithTimeout.go", erased = [0, 1], world, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
pub fn get_finished_prefix_with_timeout_go(
    cancel_tks: List<ServerTask<Obj>>,
    timeout_task: ServerTask<Sum<Obj, Except<Obj, AL>>>,
    xs: AL,
) -> Obj {
    let mut items = Vec::new();
    let mut cur = xs;
    let (err, complete) = loop {
        let next = match cur.view() {
            AsyncListView::Cons { hd, tl } => {
                items.push(hd.clone());
                tl.clone()
            }
            AsyncListView::Nil => break (LOption::<Obj>::none(), true),
            AsyncListView::Delayed { tl } => {
                let tl = ServerTask::<Obj>::from_obj(tl.clone().into_obj());
                if has_finished(&tl) {
                    let r = Except::<Obj, AL>::from_obj(server_task::wait(tl));
                    match r.view() {
                        ExceptView::Ok { a0 } => a0.clone(),
                        ExceptView::Error { a0 } => break (LOption::some(a0.clone()), true),
                        _ => unreachable!(),
                    }
                } else {
                    let inr = crate::server::support::closure_fn(1, |a| {
                        Sum::<Obj, Obj>::inr(a.into_iter().next().unwrap()).into_obj()
                    });
                    let tl = map_cheap(inr.into_obj(), tl);
                    let mut tasks = vec![tl];
                    for tk in cancel_tks.iter() {
                        let inl = crate::server::support::closure_fn(1, |a| {
                            Sum::<Obj, Obj>::inl(a.into_iter().next().unwrap()).into_obj()
                        });
                        tasks.push(map_cheap(inl.into_obj(), tk.clone()));
                    }
                    tasks.push(ServerTask::from_obj(timeout_task.clone().into_obj()));
                    let r = Sum::<Obj, Except<Obj, AL>>::from_obj(server_task::wait_any(
                        List::from_vec(tasks),
                    ));
                    match r.view() {
                        // Timeout or cancellation: stop waiting.
                        SumView::Inl { .. } => break (LOption::<Obj>::none(), false),
                        SumView::Inr { val } => match val.view() {
                            ExceptView::Ok { a0 } => a0.clone(),
                            ExceptView::Error { a0 } => {
                                break (LOption::some(a0.clone()), true);
                            }
                            _ => unreachable!(),
                        },
                        _ => unreachable!(),
                    }
                }
            }
            _ => unreachable!(),
        };
        cur = next;
    };
    triple(
        List::from_vec(items),
        err,
        Obj::boxed(usize::from(complete)),
    )
}

/// `Lean.AsyncList.getFinishedPrefixWithConsistentLatency xs latencyMs cancelTks` (BaseIO): the
/// finished prefix, taking `latencyMs` in total unless cancelled.
#[lean_obj::lean_export("Lean.AsyncList.getFinishedPrefixWithConsistentLatency", erased = [0, 1], world, boxed, red_arg(x2, x3, x4, void), red_arg_boxed)]
pub fn get_finished_prefix_with_consistent_latency(
    xs: AL,
    latency_ms: u32,
    cancel_tks: List<ServerTask<Obj>>,
) -> Obj {
    let timestamp = lean_types::externs::init::system::io::mono_ms_now();
    let r = get_finished_prefix_with_timeout(xs, latency_ms, cancel_tks.clone());
    let passed = lean_types::externs::init::system::io::mono_ms_now().sub(&timestamp);
    // `(latencyMs.toNat - passedTimeMs).toUInt32`: truncated subtraction, then modulo 2^32.
    let remaining = Nat::small(latency_ms as usize).sub(&passed);
    let remaining = remaining.to_u64().map_or(0, |n| n as u32);
    get_finished_prefix_with_consistent_latency_sleep_with_cancellation(cancel_tks, remaining);
    r
}

/// `Lean.AsyncList.getFinishedPrefixWithConsistentLatency.sleepWithCancellation` (BaseIO).
#[lean_obj::lean_export(
    "_private.Lean.Server.AsyncList.0.Lean.AsyncList.getFinishedPrefixWithConsistentLatency.sleepWithCancellation",
    world,
    boxed
)]
pub fn get_finished_prefix_with_consistent_latency_sleep_with_cancellation(
    cancel_tks: List<ServerTask<Obj>>,
    sleep_duration_ms: u32,
) {
    if sleep_duration_ms == 0 {
        return;
    }
    if cancel_tks.is_nil() {
        let _ = slean_init::system::init::system::io::sleep(sleep_duration_ms);
        return;
    }
    if cancel_tks.iter().any(has_finished) {
        return;
    }
    let act = crate::server::support::closure_fn(1, move |_world| {
        slean_init::system::init::system::io::sleep(sleep_duration_ms);
        Obj::boxed(0)
    });
    let sleep_task = base_io_as_task(act.into_obj());
    let mut tasks = vec![sleep_task];
    tasks.extend(cancel_tks.iter().cloned());
    let _ = server_task::wait_any(List::from_vec(tasks));
}

// The module's instances (spec 002 FR16: closed terms built once per process).

lean_obj::import! {
    pap fn of_list_pap(e: Obj, a: Obj) -> Closure = "l_Lean_AsyncList_ofList" / 3;
}

/// `Lean.AsyncList.instInhabited`: `⟨nil⟩`.
#[lean_obj::lean_export("Lean.AsyncList.instInhabited", erased = [0, 1])]
pub fn inst_inhabited() -> lean_types::init::prelude::Inhabited<AL> {
    lean_types::init::prelude::Inhabited::from_obj(AL::nil().into_obj())
}

/// `Lean.AsyncList.instCoeList`: `⟨ofList⟩`.
#[lean_obj::lean_export("Lean.AsyncList.instCoeList", erased = [0, 1])]
pub fn inst_coe_list() -> lean_types::init::coe::Coe<AL> {
    static COE: lean_obj::LeanLazy<Obj> =
        lean_obj::LeanLazy::new(|| of_list_pap(Obj::boxed(0), Obj::boxed(0)).into_obj());
    lean_types::init::coe::Coe::from_obj(COE.get().clone())
}

/// `Lean.AsyncList.instInhabited._redArg`.
#[lean_obj::lean_export("Lean.AsyncList.instInhabited._redArg", world, boxed)]
pub fn inst_inhabited_red_arg() -> Obj {
    inst_inhabited().into_obj()
}

/// `Lean.AsyncList.instCoeList._redArg`.
#[lean_obj::lean_export("Lean.AsyncList.instCoeList._redArg", world, boxed)]
pub fn inst_coe_list_red_arg() -> Obj {
    inst_coe_list().into_obj()
}
