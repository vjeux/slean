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
