//! Port of Lean v4.36.0's `src/Lean/Elab/Task.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `asTask`/`asTask'` for `CoreM`, `MetaM`, `TermElabM` and `TacticM`. Each runs the action as a
//! task on the current state and returns a cancellation hook and a task of a monadic value that,
//! run later, installs the state the task ended in and returns its value (or rethrows its
//! exception). `CoreM.asTask` gives the task a fresh cancellation token (set when the caller's is),
//! through `Core.wrapAsync`; the other monads run their action down to `CoreM` and map the task
//! back up. The closures handed to the runtime are Rust closures over their Lean values (spec 003
//! FR13). Module handed to meta-match by frontend (Dec 11).

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptView};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::core_m::{ColdApi, ContextApi};
use lean_types::lean::exception::Exception;
use lean_types::monad::{
    CoreFamily, CoreM, MetaFamily, MetaM, TacticFamily, TacticM, TermFamily, TermM,
};
use lean_types::prelude::*;
use lean_types::{Prod, Task};

type R<T> = Result<T, Exception>;

/// `Task.Priority.max`.
const PRIO_MAX: u32 = 8;

mod imports {
    lean_obj::import! {
        /// `Task.map f t prio sync` (lean.h's inline `lean_task_map`: not kept alive).
        pub fn task_map_core(f: lean_obj::Obj, t: lean_obj::Obj, prio: u32, sync: u8, keep_alive: u8) -> lean_obj::Obj = "lean_task_map_core";
    }
}

/// `task.map f (prio) (sync)`.
fn task_map(f: Closure, t: Task<Obj>, prio: u32, sync: bool) -> Task<Obj> {
    Task::from_obj(imports::task_map_core(
        f.into_obj(),
        t.into_obj(),
        prio,
        sync as u8,
        0,
    ))
}

/// The pair `(a, s)` of a task's result.
fn pair(o: &Obj) -> (Obj, Obj) {
    let p = Prod::<Obj, Obj>::cast_ref(o);
    (p.fst().clone(), p.snd().clone())
}

/// `CoreM.asTask t`.
pub fn core_as_task(m: &mut CoreM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
    let cancel_token = slean_init::system::init::system::cancel_token::new();
    // `fun () => do let a ← t; let s ← get; return (a, s)`.
    let act = Closure::from_fn_with(vec![t], 1, |caps, _| {
        Closure::from_monadic_fn_with::<CoreFamily>(vec![caps[0].take()], 0, |m, caps, _| {
            let a = Closure::from_obj(caps[0].take()).into_call(m, Vec::new())?;
            let s = m.get_state();
            Ok(Prod::<Obj, Obj>::new(a, s.into_obj()).into_obj())
        })
        .into_obj()
    });
    let wrapped = crate::env::core_m_ops::wrap_async(
        m,
        act.into_obj(),
        lean_types::Option::some(cancel_token.clone()),
    )?;
    let eio = Closure::from_obj(wrapped).into_apply1(Obj::boxed(0));
    let task: Task<Obj> = Task::from_obj(
        slean_init::system::init::system::io::eio_as_task(eio, Nat::small(0)).into_obj(),
    );
    // The parent's cancellation sets the child's token too.
    let set = set_hook(&cancel_token);
    if let Some(parent) = m.ctx().to_cold().cancel_tk_q().get() {
        let _ =
            slean_init::system::init::system::cancel_token::on_set(parent, set.clone().into_obj());
    }
    // `task.map (sync := true) fun result => match result with | .ok (a, s) => do set s; return a
    // | .error e => throw e`.
    let f = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let result = args.pop().expect("the task's result");
        Closure::from_monadic_fn_with::<CoreFamily>(vec![result], 0, |m, caps, _| {
            match Except::<Exception, Obj>::cast_ref(&caps[0]).view() {
                ExceptView::Ok { a0 } => {
                    let (a, s) = pair(a0);
                    m.state().set(Value::from_obj(s));
                    Ok(a)
                }
                ExceptView::Error { a0 } => Err(a0.clone().into_obj()),
                _ => unreachable!(),
            }
        })
        .into_obj()
    });
    Ok(Prod::new(set.into_obj(), task_map(f, task, 0, true)))
}

/// `cancelToken.set` as a `BaseIO Unit` action, for the program that has the task: it sets it as Lean code does (spec
/// 043 FR19). A `BaseIO` closure returns its value directly, as compiled `IO.CancelToken.set` does (`BaseIO` cannot fail).
fn set_hook(tk: &CancelToken) -> Closure {
    Closure::from_fn_with(vec![tk.clone().into_obj()], 1, |caps, _| {
        slean_init::system::init::system::cancel_token::set_by_lean(CancelToken::cast_ref(
            &caps[0],
        ));
        Obj::boxed(0)
    })
}

/// `t.asTask'`: `(·.2) <$> t.asTask`.
fn snd(p: Prod<Obj, Task<Obj>>) -> Task<Obj> {
    p.snd().clone()
}

/// `MetaM.asTask t`: `(t.run (← read) (← get)).asTask`, the task's `CoreM (α × Meta.State)`
/// mapped to a `MetaM` action setting the state.
pub fn meta_as_task(m: &mut MetaM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
    let run = Closure::from_monadic_fn_with::<CoreFamily>(
        vec![t, m.ctx().clone().into_obj(), m.get_state().into_obj()],
        0,
        |core, caps, _| {
            crate::meta::basic_misc::exports::meta_m_run(
                core,
                caps[0].take(),
                Value::from_obj(caps[1].take()),
                Value::from_obj(caps[2].take()),
            )
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    );
    let p = core_as_task(m.inner_mut(), run.into_obj())?;
    let f = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let c = args.pop().expect("the task's action");
        Closure::from_monadic_fn_with::<MetaFamily>(vec![c], 0, |m, caps, _| {
            let r = Closure::from_obj(caps[0].take()).into_call(m.inner_mut(), Vec::new())?;
            let (a, s) = pair(&r);
            m.state().set(Value::from_obj(s));
            Ok(a)
        })
        .into_obj()
    });
    Ok(Prod::new(
        p.fst().clone(),
        task_map(f, p.snd().clone(), 0, true),
    ))
}

/// `TermElabM.asTask t`: `(t.run (← read) (← get)).asTask`, the task's `MetaM (α × Term.State)`
/// mapped to a `TermElabM` action setting the state.
pub fn term_as_task(m: &mut TermM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
    let run = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![t, m.ctx().clone().into_obj(), m.get_state().into_obj()],
        0,
        |meta, caps, _| {
            use lean_obj::monad::MonadHandle as _;
            let ctx: lean_types::lean::elab::term::term_elab_m::Context =
                Value::from_obj(caps[1].take());
            let action = Closure::from_obj(caps[0].take());
            let (r, s) = lean_obj::monad::Layer::run(
                &ctx,
                Value::from_obj(caps[2].take()),
                meta.reborrow(),
                |m2| {
                    let mut m3 = m2.reborrow();
                    let m: &mut TermM<'_> = &mut m3;
                    action.into_call(m, Vec::new())
                },
            );
            let s: lean_types::lean::elab::term::term_elab_m::TermState = s;
            Ok(Prod::<Obj, Obj>::new(r?, s.into_obj()).into_obj())
        },
    );
    let p = meta_as_task(m.inner_mut(), run.into_obj())?;
    let f = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let c = args.pop().expect("the task's action");
        Closure::from_monadic_fn_with::<TermFamily>(vec![c], 0, |m, caps, _| {
            let r = Closure::from_obj(caps[0].take()).into_call(m.inner_mut(), Vec::new())?;
            let (a, s) = pair(&r);
            m.state().set(Value::from_obj(s));
            Ok(a)
        })
        .into_obj()
    });
    Ok(Prod::new(
        p.fst().clone(),
        task_map(f, p.snd().clone(), 0, true),
    ))
}

/// `TacticM.asTask t`: `(t (← read) |>.run (← get)).asTask`, the task's
/// `TermElabM (α × Tactic.State)` mapped (at `Task.Priority.max`, not synchronously) to a
/// `TacticM` action setting the state.
pub fn tactic_as_task(m: &mut TacticM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
    let run = Closure::from_monadic_fn_with::<TermFamily>(
        vec![t, m.ctx().clone().into_obj(), m.get_state().into_obj()],
        0,
        |term, caps, _| {
            use lean_obj::monad::MonadHandle as _;
            let ctx: lean_types::lean::elab::tactic::basic::Context =
                Value::from_obj(caps[1].take());
            let action = Closure::from_obj(caps[0].take());
            let (r, s) = lean_obj::monad::Layer::run(
                &ctx,
                Value::from_obj(caps[2].take()),
                term.reborrow(),
                |m2| {
                    let mut m3 = m2.reborrow();
                    let m: &mut TacticM<'_> = &mut m3;
                    action.into_call(m, Vec::new())
                },
            );
            let s: lean_types::lean::elab::term::term_elab_m::TacticState = s;
            Ok(Prod::<Obj, Obj>::new(r?, s.into_obj()).into_obj())
        },
    );
    let p = term_as_task(m.inner_mut(), run.into_obj())?;
    let f = Closure::from_fn_with(vec![], 1, |_, mut args| {
        let c = args.pop().expect("the task's action");
        Closure::from_monadic_fn_with::<TacticFamily>(vec![c], 0, |m, caps, _| {
            let r = Closure::from_obj(caps[0].take()).into_call(m.inner_mut(), Vec::new())?;
            let (a, s) = pair(&r);
            m.state().set(Value::from_obj(s));
            Ok(a)
        })
        .into_obj()
    });
    Ok(Prod::new(
        p.fst().clone(),
        task_map(f, p.snd().clone(), PRIO_MAX, false),
    ))
}

/// The entries at their compiled signatures.
pub mod entries {
    use super::*;

    #[lean_obj::lean_export("Lean.Core.CoreM.asTask", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn core_as_task(m: &mut CoreM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
        super::core_as_task(m, t)
    }
    #[lean_obj::lean_export("Lean.Core.CoreM.asTask'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn core_as_task_prime(m: &mut CoreM<'_>, t: Obj) -> R<Task<Obj>> {
        super::core_as_task(m, t).map(snd)
    }
    #[lean_obj::lean_export("Lean.Meta.MetaM.asTask", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn meta_as_task(m: &mut MetaM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
        super::meta_as_task(m, t)
    }
    #[lean_obj::lean_export("Lean.Meta.MetaM.asTask'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn meta_as_task_prime(m: &mut MetaM<'_>, t: Obj) -> R<Task<Obj>> {
        super::meta_as_task(m, t).map(snd)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.asTask", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn term_as_task(m: &mut TermM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
        super::term_as_task(m, t)
    }
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.asTask'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn term_as_task_prime(m: &mut TermM<'_>, t: Obj) -> R<Task<Obj>> {
        super::term_as_task(m, t).map(snd)
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.asTask", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn tactic_as_task(m: &mut TacticM<'_>, t: Obj) -> R<Prod<Obj, Task<Obj>>> {
        super::tactic_as_task(m, t)
    }
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.asTask'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn tactic_as_task_prime(m: &mut TacticM<'_>, t: Obj) -> R<Task<Obj>> {
        super::tactic_as_task(m, t).map(snd)
    }
}
