//! Port of `Lean.Elab.Parallel` (`src/Lean/Elab/Parallel.lean`): the parallel combinators of
//! `CoreM`, `MetaM`, `TermElabM` and `TacticM`, in Rust over each monad's `asTask`/`asTask'`
//! (`Lean.Elab.Task`), `saveState`, `Task.get` and `IO.waitAny'` (no compiled specialization of
//! this module).

#![forbid(unsafe_code)]

use crate::core::rt::trace::TraceM;
use lean_obj::closure::Closure;
use lean_obj::monad::MonadHandle;
use lean_obj::{Obj, Value};
use lean_types::containers::ListApi as _;
use lean_types::lean::exception::Exception;
use lean_types::monad::{CoreM, MetaM, TacticM, TermM};
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

/// A job list and the result iterator, as the generated glue types them.
type Jobs = lean_types::List<Obj>;
type Iter = lean_types::init::data::iterators::basic::IterM<
    Obj,
    Obj,
    lean_types::init::prelude::Except<Exception, Obj>,
>;

lean_obj::import! {
    fn core_as_task(m: &mut CoreM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Core_CoreM_asTask"(_, t, m..2);
    fn core_as_task_prime(m: &mut CoreM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Core_CoreM_asTask_x27"(_, t, m..2);
    fn meta_as_task(m: &mut MetaM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Meta_MetaM_asTask"(_, t, m..4);
    fn meta_as_task_prime(m: &mut MetaM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Meta_MetaM_asTask_x27"(_, t, m..4);
    fn term_as_task(m: &mut TermM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Term_TermElabM_asTask"(_, t, m..6);
    fn term_as_task_prime(m: &mut TermM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Term_TermElabM_asTask_x27"(_, t, m..6);
    fn tactic_as_task(m: &mut TacticM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Tactic_TacticM_asTask"(_, t, m..8);
    fn tactic_as_task_prime(m: &mut TacticM<'_>, t: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Tactic_TacticM_asTask_x27"(_, t, m..8);
    /// `List.forM as f` (Init's, generic).
    fn list_for_m(inst: Obj, xs: Obj, f: Obj) -> Obj = "l_List_forM"(_, inst, _, xs, f);
    pap fn id_pap(e: Obj) -> Closure = "l_id___boxed" / 2;
}

fn list(o: Obj) -> lean_types::List<Obj> {
    lean_obj::Value::from_obj(o)
}

fn to_list(v: Vec<Obj>) -> lean_types::List<Obj> {
    lean_types::List::from_vec(v)
}

fn pair(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// `Except.ok v` / `Except.error ex`.
fn except_ok(v: Obj) -> Obj {
    Obj::new_ctor(1, [v], 0).finish()
}

fn except_error(ex: Exception) -> Obj {
    Obj::new_ctor(0, [ex.into_obj()], 0).finish()
}

/// Runs a task's monadic result (`← task.get`) in `m`.
fn run_task<H: MonadHandle>(m: &mut H, task: &Obj) -> R<Obj> {
    let act = lean_obj::LTask::<Obj>::cast_ref(task).get().clone();
    Closure::from_obj(act)
        .into_call(m, vec![])
        .map_err(Exception::from_obj)
}

/// Whether `try … catch` lets `ex` through (an interrupt or a runtime exception propagates).
fn uncatchable(ex: &Exception) -> bool {
    crate::core::rt::trace::is_uncatchable(ex)
}

/// The `for task in tasks` loop of `par` (each result with the state `save` reads) or `par'`
/// (`save` absent): each task's result, or its catchable exception, in order.
fn collect<H: MonadHandle>(
    m: &mut H,
    tasks: lean_types::List<Obj>,
    save: Option<&dyn Fn(&mut H) -> R<Obj>>,
) -> R<Vec<Obj>> {
    let mut out = Vec::new();
    for t in tasks.iter() {
        match run_task(m, t) {
            Ok(a) => {
                let v = match save {
                    Some(save) => pair(a, save(m)?),
                    None => a,
                };
                out.push(except_ok(v));
            }
            Err(ex) if uncatchable(&ex) => return Err(ex),
            Err(ex) => out.push(except_error(ex)),
        }
    }
    Ok(out)
}

/// `(cancels.forM id, tasks)` from the `(cancel, task)` pairs (the iterator over the tasks is
/// the list itself).
fn with_cancel(pairs: Vec<Obj>) -> Obj {
    let (mut cancels, mut tasks) = (Vec::new(), Vec::new());
    for p in pairs {
        let c = p.ctor().expect("a pair");
        cancels.push(c.field(0).clone());
        tasks.push(c.field(1).clone());
    }
    let inst = slean_init::lean_globals::init::system::io::INST_MONAD_BASE_IO
        .get()
        .clone()
        .into_obj();
    let hook = list_for_m(
        inst,
        to_list(cancels).into_obj(),
        id_pap(Obj::boxed(0)).into_obj(),
    );
    pair(hook, to_list(tasks).into_obj())
}

/// `parFirst`'s loop over the greedy iterator: the first task (in completion order) whose
/// result succeeds, after running the cancellation hook when `cancel`; `None` when all fail.
fn first_success<H: MonadHandle>(
    m: &mut H,
    hook: &Obj,
    tasks: Obj,
    cancel: bool,
) -> R<Option<Obj>> {
    let mut tasks = tasks;
    loop {
        if list(tasks.clone()).iter().next().is_none() {
            return Ok(None);
        }
        let p =
            slean_init::system::init::system::io::wait_any_prime(lean_obj::Value::from_obj(tasks));
        let act = p.fst().clone();
        let rest = p.snd().clone().into_obj();
        match Closure::from_obj(act)
            .into_call(m, vec![])
            .map_err(Exception::from_obj)
        {
            Ok(v) => {
                if cancel {
                    // The hook is a `BaseIO Unit` action.
                    Closure::cast_ref(hook).apply(vec![Obj::boxed(0)]);
                }
                return Ok(Some(v));
            }
            Err(ex) if uncatchable(&ex) => return Err(ex),
            Err(_) => tasks = rest,
        }
    }
}

/// `throwError "All parallel tasks failed"`.
fn all_failed<'a, H: TraceM<'a>, T>(m: &mut H) -> R<T> {
    crate::elab::log::throw_error(
        m,
        crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
            "All parallel tasks failed",
        )),
    )
}

fn iter_of(p: Obj) -> Iter {
    lean_obj::Value::from_obj(p.ctor().expect("a pair").field(1).clone())
}

macro_rules! par_family {
    ($M:ident, $as_task:ident, $as_task_prime:ident, $save:path,
     $(#[$with_cancel_lean:meta])* $with_cancel:ident, $(#[$greedy_with_cancel_lean:meta])* $greedy_with_cancel:ident, $(#[$iter_lean:meta])* $iter:ident, $(#[$greedy_lean:meta])* $greedy:ident,
     $(#[$par_lean:meta])* $par:ident, $(#[$par_prime_lean:meta])* $par_prime:ident, $(#[$first_lean:meta])* $first:ident) => {
        #[doc = concat!("`", stringify!($M), "`'s `parIterWithCancel jobs`: each job started as a task; the combined cancellation hook and the iterator over their results.")]
        $(#[$with_cancel_lean])* pub fn $with_cancel(m: &mut $M<'_>, jobs: Jobs) -> R<Obj> {
            let mut pairs = Vec::new();
            for j in jobs.iter() {
                pairs.push($as_task(m, j.clone())?);
            }
            Ok(with_cancel(pairs))
        }

        #[doc = concat!("`", stringify!($M), "`'s `parIterGreedyWithCancel jobs`: the same tasks, iterated in completion order.")]
        $(#[$greedy_with_cancel_lean])* pub fn $greedy_with_cancel(m: &mut $M<'_>, jobs: Jobs) -> R<Obj> {
            $with_cancel(m, jobs)
        }

        #[doc = concat!("`", stringify!($M), "`'s `parIter jobs`.")]
        $(#[$iter_lean])* pub fn $iter(m: &mut $M<'_>, jobs: Jobs) -> R<Iter> {
            $with_cancel(m, jobs).map(iter_of)
        }

        #[doc = concat!("`", stringify!($M), "`'s `parIterGreedy jobs`.")]
        $(#[$greedy_lean])* pub fn $greedy(m: &mut $M<'_>, jobs: Jobs) -> R<Iter> {
            $greedy_with_cancel(m, jobs).map(iter_of)
        }

        #[doc = concat!("`", stringify!($M), "`'s `par jobs`: each result with the state it ended in (or its exception), in order; the state is put back.")]
        $(#[$par_lean])* pub fn $par(m: &mut $M<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
            let initial = m.get_state();
            let mut tasks = Vec::new();
            for j in jobs.iter() {
                tasks.push($as_task_prime(m, j.clone())?);
            }
            let save = |m: &mut $M<'_>| $save(m).map(|s| s.into_obj());
            let results = collect(m, to_list(tasks), Some(&save))?;
            m.state().set(initial);
            Ok(to_list(results))
        }

        #[doc = concat!("`", stringify!($M), "`'s `par' jobs`: each result (or its exception), in order; the state is put back.")]
        $(#[$par_prime_lean])* pub fn $par_prime(m: &mut $M<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
            let initial = m.get_state();
            let mut tasks = Vec::new();
            for j in jobs.iter() {
                tasks.push($as_task_prime(m, j.clone())?);
            }
            let results = collect::<$M<'_>>(m, to_list(tasks), None)?;
            m.state().set(initial);
            Ok(to_list(results))
        }

        #[doc = concat!("`", stringify!($M), "`'s `parFirst jobs cancel`: the first job to succeed (the others cancelled when `cancel`), or \"All parallel tasks failed\".")]
        $(#[$first_lean])* pub fn $first(m: &mut $M<'_>, jobs: Jobs, cancel: bool) -> R<Obj> {
            let p = $greedy_with_cancel(m, jobs)?;
            let c = p.ctor().expect("a pair").clone();
            match first_success(m, c.field(0), c.field(1).clone(), cancel)? {
                Some(v) => Ok(v),
                None => all_failed(m),
            }
        }
    };
}

par_family!(
    CoreM,
    core_as_task,
    core_as_task_prime,
    crate::env::core_m_ops::save_state,
    #[lean_obj::lean_export("Lean.Core.CoreM.parIterWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par_iter_with_cancel,
    #[lean_obj::lean_export("Lean.Core.CoreM.parIterGreedyWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par_iter_greedy_with_cancel,
    #[lean_obj::lean_export("Lean.Core.CoreM.parIter", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par_iter,
    #[lean_obj::lean_export("Lean.Core.CoreM.parIterGreedy", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par_iter_greedy,
    #[lean_obj::lean_export("Lean.Core.CoreM.par", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par,
    #[lean_obj::lean_export("Lean.Core.CoreM.par'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    core_par_prime,
    #[lean_obj::lean_export("Lean.Core.CoreM.parFirst", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    core_par_first
);
par_family!(
    MetaM,
    meta_as_task,
    meta_as_task_prime,
    crate::meta::basic_state::exports::save_state,
    #[lean_obj::lean_export("Lean.Meta.MetaM.parIterWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par_iter_with_cancel,
    #[lean_obj::lean_export("Lean.Meta.MetaM.parIterGreedyWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par_iter_greedy_with_cancel,
    #[lean_obj::lean_export("Lean.Meta.MetaM.parIter", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par_iter,
    #[lean_obj::lean_export("Lean.Meta.MetaM.parIterGreedy", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par_iter_greedy,
    #[lean_obj::lean_export("Lean.Meta.MetaM.par", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par,
    #[lean_obj::lean_export("Lean.Meta.MetaM.par'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    meta_par_prime,
    #[lean_obj::lean_export("Lean.Meta.MetaM.parFirst", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    meta_par_first
);
par_family!(
    TermM,
    term_as_task,
    term_as_task_prime,
    crate::elab::term::term_elab_m::save_state,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.parIterWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par_iter_with_cancel,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.parIterGreedyWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par_iter_greedy_with_cancel,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.parIter", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par_iter,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.parIterGreedy", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par_iter_greedy,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.par", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.par'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    term_par_prime,
    #[lean_obj::lean_export("Lean.Elab.Term.TermElabM.parFirst", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    term_par_first
);
par_family!(
    TacticM,
    tactic_as_task,
    tactic_as_task_prime,
    crate::tactic::elab::tactic::basic::exports::save_state,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.parIterWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par_iter_with_cancel,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.parIterGreedyWithCancel", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par_iter_greedy_with_cancel,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.parIter", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par_iter,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.parIterGreedy", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par_iter_greedy,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.par", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.par'", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    tactic_par_prime,
    #[lean_obj::lean_export("Lean.Elab.Tactic.TacticM.parFirst", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    tactic_par_first
);

/// `IO.iterTasks tasks` (private): the iterator over `tasks` (`⟨{ tasks }⟩`, the list itself).
#[lean_obj::lean_export("_private.Lean.Elab.Parallel.0.IO.iterTasks", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn iter_tasks(
    tasks: &lean_types::List<lean_types::Task<Obj>>,
) -> lean_types::init::data::iterators::basic::IterM<
    lean_types::lean::elab::parallel::TaskIterator<Obj>,
    Obj,
    Obj,
> {
    lean_obj::Value::from_obj(lean_obj::Value::as_obj(tasks).clone())
}

/// The private `Iterator (TaskIterator α) BaseIO α` instance's `step` (its `_lam_0`, over the
/// task list the iterator is): `IterStep.done` when no task is left, else the value of the first
/// task to finish (`IO.waitAny'`) yielded with the others as the next iterator.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Parallel.0.Std.Iterators.Types.Internal.instIteratorTaskIteratorBaseIO._redArg._lam_0",
    world,
    boxed
)]
pub fn task_iterator_step(tasks: Obj) -> Obj {
    if list(tasks.clone()).iter().next().is_none() {
        // `IterStep.done`
        return Obj::boxed(2);
    }
    let p = slean_init::system::init::system::io::wait_any_prime(lean_obj::Value::from_obj(tasks));
    let (out, rest) = (p.fst().clone(), p.snd().clone().into_obj());
    // `IterStep.yield ⟨{ tasks := remaining }⟩ result`
    Obj::new_ctor(0, [rest, out], 0).finish()
}

/// The instance's `_redArg`: the closure of [`task_iterator_step`] (`step`, the instance's one
/// relevant field).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Parallel.0.Std.Iterators.Types.Internal.instIteratorTaskIteratorBaseIO._redArg",
    world,
    boxed
)]
pub fn inst_iterator_task_iterator_red_arg() -> Obj {
    lean_obj::import! {
        pap fn step() -> lean_obj::closure::Closure =
            "l___private_Lean_Elab_Parallel_0__Std_Iterators_Types_Internal_instIteratorTaskIteratorBaseIO___redArg___lam__0___boxed" / 2;
    }
    step().into_obj()
}

/// The instance (`α` erased): [`inst_iterator_task_iterator_red_arg`].
#[lean_obj::lean_export("_private.Lean.Elab.Parallel.0.Std.Iterators.Types.Internal.instIteratorTaskIteratorBaseIO", erased = [0])]
pub fn inst_iterator_task_iterator() -> lean_types::init::data::iterators::basic::Iterator<
    lean_types::lean::elab::parallel::TaskIterator<Obj>,
    Obj,
> {
    lean_obj::Value::from_obj(inst_iterator_task_iterator_red_arg())
}
