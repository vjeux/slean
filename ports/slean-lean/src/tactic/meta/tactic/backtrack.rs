//! `Lean.Meta.Tactic.Backtrack` (`Lean/Meta/Tactic/Backtrack.lean`): the backtracking search
//! `solve_by_elim` is built on (`backtrack`, with independent goals worked on first).
//!
//! The configuration's hooks (`proc`, `suspend`, `discharge`) and the `next` iterator are Lean
//! closures, called as such; the callback handed to `next`'s iterator is a Rust closure.

use crate::core::rt::trace::{TraceM, default_trace_result, with_trace_node};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::tactic::backtrack::{BacktrackConfig, BacktrackConfigApi};
use lean_types::monad::{MetaFamily, MetaM};
use lean_types::prelude::*;

/// The search's fixed parameters (`variable (cfg) (trace) (next)` in the Lean file).
struct Search {
    cfg: BacktrackConfig,
    trace: Name,
    /// `next g f`: `(← nextIter g).firstM f`.
    next_iter: Obj,
}

fn call_meta(m: &mut MetaM<'_>, f: &Obj, args: Vec<Obj>) -> MetaResult<Obj> {
    Closure::from_obj(f.clone())
        .into_call(m, args)
        .map_err(Exception::from_obj)
}

fn opt_list(o: Obj) -> Option<List<MVarId>> {
    lean_types::Option::<List<MVarId>>::from_obj(o)
        .get()
        .cloned()
}

fn append(a: &List<MVarId>, b: &List<MVarId>) -> List<MVarId> {
    List::from_vec_onto(a.iter().cloned().collect(), b.clone())
}

fn goal(g: &MVarId) -> MessageData {
    MessageData::of_goal(g.clone())
}

/// `withTraceNode trace (fun _ => return msg) k`.
fn node<T: 'static>(
    m: &mut MetaM<'_>,
    s: &Search,
    msg: MessageData,
    k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    with_trace_node(
        m,
        &s.trace,
        default_trace_result,
        move |_, _| Ok(msg),
        k,
        true,
        "",
    )
}

/// `Backtrack.run goals n curr acc`.
fn run(
    m: &mut MetaM<'_>,
    s: &Search,
    goals: &List<MVarId>,
    n: usize,
    curr: List<MVarId>,
    acc: List<MVarId>,
) -> MetaResult<List<MVarId>> {
    if n == 0 {
        return throw_error(
            m,
            calls::string_to_message_data("Backtrack exceeded the recursion limit"),
        );
    }
    let n = n - 1;
    let proc_result = match call_meta(
        m,
        s.cfg.proc(),
        vec![goals.clone().into_obj(), curr.clone().into_obj()],
    ) {
        Ok(r) => opt_list(r),
        Err(e)
            if lean_obj::except::LeanException::is_interrupt(&e)
                || lean_obj::except::LeanException::is_runtime(&e) =>
        {
            return Err(e);
        }
        Err(e) => {
            let msg = calls::message_append(
                calls::string_to_message_data("BacktrackConfig.proc failed: "),
                crate::env::exception::to_message_data(e.clone()),
            );
            return node(m, s, msg, move |_| Err(e));
        }
    };
    if let Some(curr2) = proc_result {
        return run(m, s, goals, n, curr2, acc);
    }
    let cv: Vec<MVarId> = curr.iter().cloned().collect();
    let Some((g, gs)) = cv
        .split_first()
        .map(|(g, gs)| (g.clone(), List::from_vec(gs.to_vec())))
    else {
        return node(m, s, calls::string_to_message_data("success!"), |_| {
            let mut v: Vec<MVarId> = acc.iter().cloned().collect();
            v.reverse();
            Ok(List::from_vec(v))
        });
    };
    if crate::tactic::meta::tactic::util::is_assigned(m, &g) {
        let msg = m!("discarding already assigned goal ", goal(&g));
        return node(m, s, msg, |m| run(m, s, goals, n + 1, gs, acc));
    }
    let working = m.add_message_context(m!("working on: ", goal(&g)))?;
    node(m, s, working, |m| {
        let suspend = call_meta(m, s.cfg.suspend(), vec![g.clone().into_obj()])?;
        if suspend.unbox() == Some(1) {
            let msg =
                calls::string_to_message_data("⏸️ suspending search and returning as subgoal");
            return node(m, s, msg, |m| {
                run(m, s, goals, n + 1, gs, List::cons(g.clone(), acc))
            });
        }
        // `next g (fun r => observing? do run goals n (r ++ gs) acc)`.
        let search = (s.cfg.clone(), s.trace.clone(), s.next_iter.clone());
        let held = (search, goals.clone(), gs.clone(), acc.clone());
        let f = Closure::monadic_over::<MetaFamily, _>(
            held,
            1,
            move |m, (search, goals, gs, acc), mut args| {
                let (cfg, trace, next_iter) = search;
                let s = Search {
                    cfg,
                    trace,
                    next_iter,
                };
                let r = List::<MVarId>::from_obj(args.pop().expect("one argument"));
                let saved = m.save_state().map_err(|e| e.into_obj())?;
                match run(m, &s, &goals, n, append(&r, &gs), acc) {
                    Ok(l) => Ok(lean_types::Option::some(l).into_obj()),
                    Err(e)
                        if lean_obj::except::LeanException::is_interrupt(&e)
                            || lean_obj::except::LeanException::is_runtime(&e) =>
                    {
                        Err(e.into_obj())
                    }
                    Err(_) => {
                        m.restore(&saved).map_err(|e| e.into_obj())?;
                        Ok(lean_types::Option::<List<MVarId>>::none().into_obj())
                    }
                }
            },
        );
        let attempt = lean_obj::except::try_catch(
            m,
            |m| {
                let iter = call_meta(m, &s.next_iter, vec![g.clone().into_obj()])?;
                crate::meta::iterator::exports::first_m(
                    m,
                    lean_types::lean::meta::iterator::Iterator::from_obj(iter),
                    f.into_obj(),
                )
                .map(List::<MVarId>::from_obj)
                .map(Some)
            },
            |_, _| Ok(None),
        )?;
        if let Some(r) = attempt {
            return Ok(r);
        }
        let discharged = call_meta(m, s.cfg.discharge(), vec![g.clone().into_obj()])?;
        match opt_list(discharged) {
            None => {
                let msg =
                    calls::string_to_message_data("⏭️ deemed acceptable, returning as subgoal");
                node(m, s, msg, |m| {
                    run(m, s, goals, n + 1, gs, List::cons(g.clone(), acc))
                })
            }
            Some(l) => {
                let msg = calls::string_to_message_data("⏬ discharger generated new subgoals");
                node(m, s, msg, |m| run(m, s, goals, n, append(&l, &gs), acc))
            }
        }
    })
}

/// `ppMVarIds gs`: the goals' types, pretty-printed.
fn pp_mvar_ids(m: &mut MetaM<'_>, gs: &List<MVarId>) -> MetaResult<MessageData> {
    let mut items = Vec::new();
    for g in gs.iter() {
        let ty = crate::tactic::meta::tactic::util::get_type(m, g)?;
        let f = crate::meta::basic_misc::exports::pp_expr(m, ty)?;
        items.push(crate::data::vocab::message::message_of_format(f));
    }
    Ok(crate::core::rt::message::of_list(List::from_vec(items)))
}

/// `a <|> b` at `MetaM` (`Meta.orElse`: the state restored before `b`).
fn or_else<T>(
    m: &mut MetaM<'_>,
    a: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    b: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let saved = m.save_state()?;
    lean_obj::except::try_catch(m, a, |m, _| {
        m.restore(&saved)?;
        b(m)
    })
}

/// `Backtrack.processIndependentGoals orig goals remaining`.
fn process_independent_goals(
    m: &mut MetaM<'_>,
    s: &Search,
    orig: &List<MVarId>,
    goals: &List<MVarId>,
    remaining: &List<MVarId>,
) -> MetaResult<List<MVarId>> {
    let max_depth = calls::nat_to_usize(s.cfg.max_depth());
    let mut igs = Vec::new();
    let mut ogs = Vec::new();
    for g in remaining.iter() {
        if crate::tactic_meta::meta::tactic::independent_of::exports::is_independent_of(
            m,
            goals.clone(),
            g.clone(),
        )? {
            igs.push(g.clone());
        } else {
            ogs.push(g.clone());
        }
    }
    if igs.is_empty() {
        return run(m, s, orig, max_depth, remaining.clone(), List::nil());
    }
    let (igs, ogs) = (List::from_vec(igs), List::from_vec(ogs));
    let msg = calls::message_append(
        m!("independent goals ", pp_mvar_ids(m, &igs)?, ","),
        m!(" working on them before ", pp_mvar_ids(m, &ogs)?),
    );
    node(m, s, msg, |m| {
        // `tryAllM igs fun g => run cfg trace next orig cfg.maxDepth [g] []`.
        let mut failed = Vec::new();
        let mut new_subgoals = Vec::new();
        for g in igs.iter() {
            let r = or_else(
                m,
                |m| {
                    run(
                        m,
                        s,
                        orig,
                        max_depth,
                        List::cons(g.clone(), List::nil()),
                        List::nil(),
                    )
                    .map(Some)
                },
                |_| Ok(None),
            )?;
            match r {
                Some(l) => new_subgoals.extend(l.iter().cloned()),
                None => failed.push(g.clone()),
            }
        }
        let (failed, new_subgoals) = (List::from_vec(failed), List::from_vec(new_subgoals));
        let msg = m!(
            "failed: ",
            pp_mvar_ids(m, &failed)?,
            ", new: ",
            pp_mvar_ids(m, &new_subgoals)?
        );
        node(m, s, msg, |m| {
            let mut unassigned = Vec::new();
            for g in goals.iter() {
                if !crate::tactic::meta::tactic::util::is_assigned(m, g) {
                    unassigned.push(g.clone());
                }
            }
            let goals2 = append(&List::from_vec(unassigned), &new_subgoals);
            if s.cfg.commit_independent_goals() && new_subgoals.iter().next().is_some() {
                let rest = or_else(
                    m,
                    |m| process_independent_goals(m, s, orig, &goals2, &ogs),
                    |_| Ok(ogs.clone()),
                )?;
                Ok(append(&append(&new_subgoals, &failed), &rest))
            } else if failed.iter().next().is_some() {
                throw_error(m, calls::string_to_message_data("failed"))
            } else {
                let rest = process_independent_goals(m, s, orig, &goals2, &ogs)?;
                Ok(append(&new_subgoals, &rest))
            }
        })
    })
}

/// `backtrack cfg trace next goals`.
pub fn backtrack(
    m: &mut MetaM<'_>,
    cfg: BacktrackConfig,
    trace: Name,
    next_iter: Obj,
    goals: List<MVarId>,
) -> MetaResult<List<MVarId>> {
    let s = Search {
        cfg,
        trace,
        next_iter,
    };
    process_independent_goals(m, &s, &goals, &goals, &goals)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Tactic.Backtrack.backtrack", boxed)]
    pub fn backtrack(
        m: &mut MetaM<'_>,
        cfg: BacktrackConfig,
        trace: Name,
        next: Obj,
        goals: List<MVarId>,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::backtrack(m, cfg, trace, next, goals)
    }

    #[allow(dead_code)]
    fn _names_in_scope() -> Name {
        names::anonymous()
    }
}
