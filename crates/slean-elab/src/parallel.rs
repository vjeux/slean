//! Port of `Lean.Elab.Parallel` (`src/Lean/Elab/Parallel.lean`): the parallel combinators of
//! `CoreM`, `MetaM`, `TermElabM` and `TacticM`. `parIter`/`parIterGreedy` drop the cancellation
//! hook of their `…WithCancel` counterparts (still compiled).

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::lean::exception::Exception;
use lean_types::monad::{CoreM, MetaM, TacticM, TermM};

type R<T> = Result<T, Exception>;

/// A job list and the result iterator, as the generated glue types them.
type Jobs = lean_types::List<Obj>;
type Iter = lean_types::init::data::iterators::basic::IterM<
    Obj,
    Obj,
    lean_types::init::prelude::Except<Exception, Obj>,
>;

lean_obj::import! {
    fn core_with_cancel(m: &mut CoreM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Core_CoreM_parIterWithCancel___redArg"(jobs, m..2);
    fn core_greedy_with_cancel(m: &mut CoreM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Core_CoreM_parIterGreedyWithCancel___redArg"(jobs, m..2);
    fn meta_with_cancel(m: &mut MetaM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Meta_MetaM_parIterWithCancel___redArg"(jobs, m..4);
    fn meta_greedy_with_cancel(m: &mut MetaM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Meta_MetaM_parIterGreedyWithCancel___redArg"(jobs, m..4);
    fn term_with_cancel(m: &mut TermM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Term_TermElabM_parIterWithCancel___redArg"(jobs, m..6);
    fn term_greedy_with_cancel(m: &mut TermM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Term_TermElabM_parIterGreedyWithCancel___redArg"(jobs, m..6);
    fn tactic_with_cancel(m: &mut TacticM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Tactic_TacticM_parIterWithCancel___redArg"(jobs, m..8);
    fn tactic_greedy_with_cancel(m: &mut TacticM<'_>, jobs: Obj) -> Result<Obj, Exception> = "l_Lean_Elab_Tactic_TacticM_parIterGreedyWithCancel___redArg"(jobs, m..8);
}

/// The iterator of a `(cancel, iterator)` pair.
fn iter_of(p: Obj) -> Iter {
    lean_obj::Value::from_obj(p.ctor().expect("a pair").field(1).clone())
}

/// `Lean.Core.CoreM.parIter jobs`: `(·.2) <$> parIterWithCancel jobs`.
pub fn core_par_iter(m: &mut CoreM<'_>, jobs: Jobs) -> R<Iter> {
    core_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Core.CoreM.parIterGreedy jobs`: `(·.2) <$> parIterGreedyWithCancel jobs`.
pub fn core_par_iter_greedy(m: &mut CoreM<'_>, jobs: Jobs) -> R<Iter> {
    core_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Meta.MetaM.parIter jobs`.
pub fn meta_par_iter(m: &mut MetaM<'_>, jobs: Jobs) -> R<Iter> {
    meta_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Meta.MetaM.parIterGreedy jobs`.
pub fn meta_par_iter_greedy(m: &mut MetaM<'_>, jobs: Jobs) -> R<Iter> {
    meta_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Elab.Term.TermElabM.parIter jobs`.
pub fn term_par_iter(m: &mut TermM<'_>, jobs: Jobs) -> R<Iter> {
    term_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Elab.Term.TermElabM.parIterGreedy jobs`.
pub fn term_par_iter_greedy(m: &mut TermM<'_>, jobs: Jobs) -> R<Iter> {
    term_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Elab.Tactic.TacticM.parIter jobs`.
pub fn tactic_par_iter(m: &mut TacticM<'_>, jobs: Jobs) -> R<Iter> {
    tactic_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

/// `Lean.Elab.Tactic.TacticM.parIterGreedy jobs`.
pub fn tactic_par_iter_greedy(m: &mut TacticM<'_>, jobs: Jobs) -> R<Iter> {
    tactic_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs)).map(iter_of)
}

lean_obj::import! {
    fn core_par_tasks(m: &mut CoreM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Core_CoreM_par_spec__0___redArg"(jobs, acc, m..2);
    fn core_par_collect(m: &mut CoreM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_spec__1___redArg"(tasks, acc, m..2);
}

/// `IO.iterTasks tasks` (private): the iterator over `tasks` (`⟨{ tasks }⟩`, the list itself).
pub fn iter_tasks(
    tasks: &lean_types::List<lean_types::Task<Obj>>,
) -> lean_types::init::data::iterators::basic::IterM<
    lean_types::lean::elab::parallel::TaskIterator<Obj>,
    Obj,
    Obj,
> {
    lean_obj::Value::from_obj(lean_obj::Value::as_obj(tasks).clone())
}

/// `Lean.Core.CoreM.par jobs`: every job run as a task, each result (with the state it ended
/// in, or its exception) collected in order; the state is put back as it was.
pub fn core_par(m: &mut CoreM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    use lean_types::containers::ListApi as _;
    let initial = m.get_state();
    let tasks = core_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = core_par_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    let results: lean_types::List<Obj> = lean_obj::Value::from_obj(results);
    let mut v: Vec<Obj> = results.iter().cloned().collect();
    v.reverse();
    Ok(lean_types::List::from_vec(v))
}

lean_obj::import! {
    fn meta_par_tasks(m: &mut MetaM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Meta_MetaM_par_spec__0___redArg"(jobs, acc, m..4);
    fn meta_par_collect(m: &mut MetaM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_spec__1___redArg"(tasks, acc, m..4);
    fn term_par_tasks(m: &mut TermM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_par_spec__0___redArg"(jobs, acc, m..6);
    fn term_par_collect(m: &mut TermM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_spec__1___redArg"(tasks, acc, m..6);
    fn tactic_par_tasks(m: &mut TacticM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__0___redArg"(jobs, acc, m..8);
    fn tactic_par_collect(m: &mut TacticM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_spec__1___redArg"(tasks, acc, m..8);
}

/// The collected results in their original order (`results.reverse`).
fn reversed(results: Obj) -> lean_types::List<Obj> {
    use lean_types::containers::ListApi as _;
    let results: lean_types::List<Obj> = lean_obj::Value::from_obj(results);
    let mut v: Vec<Obj> = results.iter().cloned().collect();
    v.reverse();
    lean_types::List::from_vec(v)
}

/// `Lean.Meta.MetaM.par jobs` (as `CoreM.par`; the `MetaM` state is put back).
pub fn meta_par(m: &mut MetaM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = meta_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = meta_par_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `Lean.Elab.Term.TermElabM.par jobs` (the `TermElabM` state is put back).
pub fn term_par(m: &mut TermM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = term_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = term_par_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `Lean.Elab.Tactic.TacticM.par jobs` (the `TacticM` state is put back).
pub fn tactic_par(m: &mut TacticM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = tactic_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = tactic_par_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

lean_obj::import! {
    fn core_par_prime_collect(m: &mut CoreM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Core_CoreM_par_x27_spec__0___redArg"(tasks, acc, m..2);
    fn meta_par_prime_collect(m: &mut MetaM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Meta_MetaM_par_x27_spec__0___redArg"(tasks, acc, m..4);
    fn term_par_prime_collect(m: &mut TermM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Elab_Term_TermElabM_par_x27_spec__0___redArg"(tasks, acc, m..6);
    fn tactic_par_prime_collect(m: &mut TacticM<'_>, tasks: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_TacticM_par_x27_spec__0___redArg"(tasks, acc, m..8);
    fn core_first_loop(m: &mut CoreM<'_>, cancel: u8, hook: Obj, iter: Obj, init: Obj) -> Result<Obj, Exception> = "l_WellFounded_opaqueFix_u2083___at___00Lean_Core_CoreM_parFirst_spec__0___redArg"(cancel, hook, iter, init, m..2);
    fn meta_first_loop(m: &mut MetaM<'_>, cancel: u8, hook: Obj, iter: Obj, init: Obj) -> Result<Obj, Exception> = "l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MetaM_parFirst_spec__0___redArg"(cancel, hook, iter, init, m..4);
    fn term_first_loop(m: &mut TermM<'_>, cancel: u8, hook: Obj, iter: Obj, init: Obj) -> Result<Obj, Exception> = "l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Term_TermElabM_parFirst_spec__0___redArg"(cancel, hook, iter, init, m..6);
    fn tactic_first_loop(m: &mut TacticM<'_>, cancel: u8, hook: Obj, iter: Obj, init: Obj) -> Result<Obj, Exception> = "l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__0___redArg"(cancel, hook, iter, init, m..8);
    fn core_first_fail<T0: lean_obj::Value>(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Result<T0, Exception> = "l_Lean_throwError___at___00Lean_Core_CoreM_parFirst_spec__1"(_, msg, m..2);
    fn meta_first_fail<T0: lean_obj::Value>(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> Result<T0, Exception> = "l_Lean_throwError___at___00Lean_Meta_MetaM_parFirst_spec__1"(_, msg, m..4);
    fn term_first_fail<T0: lean_obj::Value>(m: &mut TermM<'_>, msg: lean_types::lean::message::MessageData) -> Result<T0, Exception> = "l_Lean_throwError___at___00Lean_Elab_Term_TermElabM_parFirst_spec__1"(_, msg, m..6);
    fn tactic_first_fail<T0: lean_obj::Value>(m: &mut TacticM<'_>, msg: lean_types::lean::message::MessageData) -> Result<T0, Exception> = "l_Lean_throwError___at___00Lean_Elab_Tactic_TacticM_parFirst_spec__1"(_, msg, m..8);
}

/// `Lean.Core.CoreM.par' jobs`: as `par`, each result without its state.
pub fn core_par_prime(m: &mut CoreM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = core_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = core_par_prime_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `Lean.Meta.MetaM.par' jobs`.
pub fn meta_par_prime(m: &mut MetaM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = meta_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = meta_par_prime_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `Lean.Elab.Term.TermElabM.par' jobs`.
pub fn term_par_prime(m: &mut TermM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = term_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = term_par_prime_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `Lean.Elab.Tactic.TacticM.par' jobs`.
pub fn tactic_par_prime(m: &mut TacticM<'_>, jobs: Jobs) -> R<lean_types::List<Obj>> {
    let initial = m.get_state();
    let tasks = tactic_par_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0))?;
    let results = tactic_par_prime_collect(m, tasks, Obj::boxed(0))?;
    m.state().set(initial);
    Ok(reversed(results))
}

/// `parFirst`'s loop start (`(none, ())`) and its failure message.
fn first_init() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0)], 0).finish()
}

fn all_failed() -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(
        "All parallel tasks failed",
    ))
}

/// The first value of a `parFirst` loop result, if any task succeeded.
fn first_value(r: Obj) -> Option<Obj> {
    let p = r.ctor().expect("a pair").clone();
    p.field(0).ctor().map(|v| v.field(0).clone())
}

/// `Lean.Core.CoreM.parFirst jobs cancel`: the first job to succeed (the others cancelled when
/// `cancel`), or "All parallel tasks failed".
pub fn core_par_first(m: &mut CoreM<'_>, jobs: Jobs, cancel: bool) -> R<Obj> {
    let p = core_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs))?;
    let c = p.ctor().expect("a pair").clone();
    let r = core_first_loop(
        m,
        cancel as u8,
        c.field(0).clone(),
        c.field(1).clone(),
        first_init(),
    )?;
    match first_value(r) {
        Some(v) => Ok(v),
        None => core_first_fail(m, all_failed()),
    }
}

/// `Lean.Meta.MetaM.parFirst jobs cancel`.
pub fn meta_par_first(m: &mut MetaM<'_>, jobs: Jobs, cancel: bool) -> R<Obj> {
    let p = meta_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs))?;
    let c = p.ctor().expect("a pair").clone();
    let r = meta_first_loop(
        m,
        cancel as u8,
        c.field(0).clone(),
        c.field(1).clone(),
        first_init(),
    )?;
    match first_value(r) {
        Some(v) => Ok(v),
        None => meta_first_fail(m, all_failed()),
    }
}

/// `Lean.Elab.Term.TermElabM.parFirst jobs cancel`.
pub fn term_par_first(m: &mut TermM<'_>, jobs: Jobs, cancel: bool) -> R<Obj> {
    let p = term_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs))?;
    let c = p.ctor().expect("a pair").clone();
    let r = term_first_loop(
        m,
        cancel as u8,
        c.field(0).clone(),
        c.field(1).clone(),
        first_init(),
    )?;
    match first_value(r) {
        Some(v) => Ok(v),
        None => term_first_fail(m, all_failed()),
    }
}

/// `Lean.Elab.Tactic.TacticM.parFirst jobs cancel`.
pub fn tactic_par_first(m: &mut TacticM<'_>, jobs: Jobs, cancel: bool) -> R<Obj> {
    let p = tactic_greedy_with_cancel(m, lean_obj::Value::into_obj(jobs))?;
    let c = p.ctor().expect("a pair").clone();
    let r = tactic_first_loop(
        m,
        cancel as u8,
        c.field(0).clone(),
        c.field(1).clone(),
        first_init(),
    )?;
    match first_value(r) {
        Some(v) => Ok(v),
        None => tactic_first_fail(m, all_failed()),
    }
}

// ----- `parIterWithCancel` / `parIterGreedyWithCancel`

lean_obj::import! {
    fn core_as_tasks(m: &mut CoreM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Core_CoreM_parIterWithCancel_spec__0___redArg"(jobs, acc, m..2);
    fn meta_as_tasks(m: &mut MetaM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Meta_MetaM_parIterWithCancel_spec__0___redArg"(jobs, acc, m..4);
    fn term_as_tasks(m: &mut TermM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Elab_Term_TermElabM_parIterWithCancel_spec__0___redArg"(jobs, acc, m..6);
    fn tactic_as_tasks(m: &mut TacticM<'_>, jobs: Obj, acc: Obj) -> Result<Obj, Exception> = "l_List_mapM_loop___at___00Lean_Elab_Tactic_TacticM_parIterWithCancel_spec__0___redArg"(jobs, acc, m..8);
    pap fn cancel_all_pap(cancels: Obj) -> lean_obj::closure::Closure = "l_List_forM___at___00Lean_Core_CoreM_parIterWithCancel_spec__1___boxed" / 2;
}

/// `(cancels.forM id, tasks)` from the `(cancel, task)` pairs (`unzip`; the iterator over the
/// tasks is the list itself).
fn with_cancel(pairs: Obj) -> Obj {
    use lean_types::containers::ListApi as _;
    let pairs: lean_types::List<Obj> = lean_obj::Value::from_obj(pairs);
    let (mut cancels, mut tasks) = (Vec::new(), Vec::new());
    for p in pairs.iter() {
        let c = p.ctor().expect("a pair");
        cancels.push(c.field(0).clone());
        tasks.push(c.field(1).clone());
    }
    let cancels = lean_obj::Value::into_obj(lean_types::List::<Obj>::from_vec(cancels));
    let tasks = lean_obj::Value::into_obj(lean_types::List::<Obj>::from_vec(tasks));
    let hook = lean_obj::Value::into_obj(cancel_all_pap(cancels));
    Obj::new_ctor(0, [hook, tasks], 0).finish()
}

/// `Lean.Core.CoreM.parIterWithCancel jobs`: each job started as a task; the combined
/// cancellation hook and the iterator over their results, in order.
pub fn core_par_iter_with_cancel(m: &mut CoreM<'_>, jobs: Jobs) -> R<Obj> {
    core_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Core.CoreM.parIterGreedyWithCancel jobs`: the same tasks, iterated in completion order.
pub fn core_par_iter_greedy_with_cancel(m: &mut CoreM<'_>, jobs: Jobs) -> R<Obj> {
    core_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Meta.MetaM.parIterWithCancel jobs`.
pub fn meta_par_iter_with_cancel(m: &mut MetaM<'_>, jobs: Jobs) -> R<Obj> {
    meta_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Meta.MetaM.parIterGreedyWithCancel jobs`.
pub fn meta_par_iter_greedy_with_cancel(m: &mut MetaM<'_>, jobs: Jobs) -> R<Obj> {
    meta_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Elab.Term.TermElabM.parIterWithCancel jobs`.
pub fn term_par_iter_with_cancel(m: &mut TermM<'_>, jobs: Jobs) -> R<Obj> {
    term_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Elab.Term.TermElabM.parIterGreedyWithCancel jobs`.
pub fn term_par_iter_greedy_with_cancel(m: &mut TermM<'_>, jobs: Jobs) -> R<Obj> {
    term_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Elab.Tactic.TacticM.parIterWithCancel jobs`.
pub fn tactic_par_iter_with_cancel(m: &mut TacticM<'_>, jobs: Jobs) -> R<Obj> {
    tactic_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}

/// `Lean.Elab.Tactic.TacticM.parIterGreedyWithCancel jobs`.
pub fn tactic_par_iter_greedy_with_cancel(m: &mut TacticM<'_>, jobs: Jobs) -> R<Obj> {
    tactic_as_tasks(m, lean_obj::Value::into_obj(jobs), Obj::boxed(0)).map(with_cancel)
}
