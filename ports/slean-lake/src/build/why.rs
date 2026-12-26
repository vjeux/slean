//! spec 031 FR18: why a job failed, for whoever waits for it. Lake has a job's log go to the build's monitor alone: a job that
//! waits for one that failed fails without a word ([`crate::build::register::job_renew`]). Where a job may fail without the
//! build failing, as that of a downloaded package's native part, somebody has to say why. So the words go with the failure:
//! in its trace, as the first inputs of it, and from there into the trace of each job that fails for it, as all inputs do.

use crate::build::trace::{build_trace_nil, fields, trace};
use crate::util::elog::{ERROR, TRACE};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi as _;
use std::collections::BTreeSet;

/// What a job said that failed.
pub(crate) struct Said {
    /// Its caption, which is what the user calls it.
    pub(crate) caption: String,
    /// Its errors, and what the commands that it ran said (which is information, as a C compiler's error is that one's).
    pub(crate) text: String,
    /// The commands that it ran.
    pub(crate) commands: String,
    /// Whether it had to build something and may not (`--no-build`).
    pub(crate) wants_rebuild: bool,
}

/// The captions of the traces that hold a [`Said`] (no trace of a target's has a line end in its caption), and the most that one failure
/// brings.
const SAID: &str = "said\n";
const MOST: usize = 8;

fn caption(t: &Obj) -> &str {
    LString::cast_ref(fields(t).0).as_str()
}

/// A trace's inputs, in the order in which they came: v4.37 has them the latest first.
fn inputs(t: &Obj) -> Vec<&Obj> {
    let latest_first = List::<Obj>::cast_ref(fields(t).1);
    let mut all: Vec<&Obj> = latest_first.iter().collect();
    all.reverse();
    all
}

/// `all`, in the order in which they came, as a trace has its inputs.
fn as_inputs(mut all: Vec<Obj>) -> Obj {
    all.reverse();
    List::from_vec(all).into_obj()
}

/// The words of the failure `r` (a `JobResult`) of the job called `name`: its own errors, and what the failures that it had to do with said.
pub(crate) fn of(r: &Obj, name: &str) -> Vec<Obj> {
    let state = r.ctor().expect("a JobResult").field(1);
    let (_, wants_rebuild, _) = crate::build::job_basic::state_flags(state);
    let state = state.ctor().expect("a JobState");
    let log = LArray::<Obj>::cast_ref(state.field(0));
    let level = |e: &Obj| e.ctor().expect("a LogEntry").u8(0);
    let mut all = Vec::new();
    if log.iter().any(|e| level(e) == ERROR) {
        let text = |e: &Obj| {
            let c = e.ctor().expect("a LogEntry");
            LString::cast_ref(c.field(0)).as_str().trim().to_string()
        };
        let (commands, said): (Vec<&Obj>, Vec<&Obj>) = log.iter().partition(|e| level(e) == TRACE);
        let part = |of: Vec<&Obj>| {
            let text = of.into_iter().map(text).collect::<Vec<_>>().join("\n");
            build_trace_nil(LString::new(&text))
        };
        let parts = vec![
            build_trace_nil(LString::new(name)),
            part(said),
            part(commands),
        ];
        let parts = as_inputs(parts);
        let wants = u64::from(wants_rebuild);
        let none = crate::build::trace::mtime_zero();
        all.push(trace(LString::new(SAID), parts, wants, none));
    }
    // (a trace is another's input wherever it's reached from)
    let mut seen = BTreeSet::new();
    let mut work = vec![state.field(1)];
    while let Some(t) = work.pop() {
        if all.len() < MOST && seen.insert(t.addr()) {
            match caption(t) == SAID {
                true => all.push(t.clone()),
                false => work.extend(inputs(t)),
            }
        }
    }
    all
}

/// The trace `t` of a failure, with its words `said`.
pub(crate) fn carried(t: Obj, said: Vec<Obj>) -> Obj {
    let (caption, _, mtime, hash) = fields(&t);
    trace(
        LString::cast_ref(caption).clone(),
        as_inputs(said),
        hash,
        mtime.clone(),
    )
}

/// What the failure `r` says, or those that it had to do with, each once.
pub(crate) fn said(r: &Obj) -> Vec<Said> {
    let one = |t: &Obj| {
        let all = inputs(t);
        let part = |i: usize| all.get(i).map_or("", |t| caption(t)).to_string();
        Said {
            caption: part(0),
            text: part(1),
            commands: part(2),
            wants_rebuild: fields(t).3 != 0,
        }
    };
    of(r, "").iter().map(one).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::job_basic::{job, job_state};
    use crate::build::register::job_renew;
    use lean_obj::{LTask, Nat};

    fn failed(caption: &str, log: &[(u8, &str)]) -> Obj {
        let entry = |(level, text): &(u8, &str)| {
            Obj::new_ctor(0, [LString::new(text).into_obj()], 1)
                .u8(0, *level)
                .finish()
        };
        let log = LArray::from_vec(log.iter().map(entry).collect()).into_obj();
        let nothing = || Nat::from_u64(0).into_obj();
        let state = job_state(
            log,
            build_trace_nil(LString::new("t")),
            nothing(),
            0,
            false,
            false,
        );
        let r = Obj::new_ctor(1, [nothing(), state], 0).finish();
        let caption = LString::new(caption).into_obj();
        job(LTask::pure(r).into_obj(), Obj::boxed(0), caption, false)
    }

    /// spec 031 FR18: whoever waits for a job that failed knows its words, through any number of jobs that say nothing themselves,
    /// though its log is the monitor's alone.
    #[test]
    fn a_failure_brings_its_words() {
        let log = [
            (TRACE, ".> cc a.c"),
            (1, "stderr:\nno cc"),
            (ERROR, "exit code 1"),
        ];
        let other = [(ERROR, "no such file")];
        let jobs = [failed("dep/a.o", &log), failed("dep/b.o", &other)].map(job_renew);
        let empty = |j: &Obj| {
            let r = crate::build::job_monad::wait(j.clone());
            let state = r.ctor().expect("a JobResult").field(1).clone();
            LArray::<Obj>::cast_ref(state.ctor().expect("a JobState").field(0)).is_empty()
        };
        assert!(jobs.iter().all(empty));
        let all = LArray::from_vec(jobs.to_vec());
        let above = crate::build::job_monad::collect_array(&all, LString::new("all"));
        let above = job_renew(job_renew(above));
        let r = crate::build::job_monad::wait(above);
        let mut said: Vec<_> = said(&r)
            .into_iter()
            .map(|s| (s.caption, s.text, s.commands, s.wants_rebuild))
            .collect();
        said.sort();
        let of = |a: &str, b: &str, c: &str| (a.to_string(), b.to_string(), c.to_string(), false);
        let first = of("dep/a.o", "stderr:\nno cc\nexit code 1", ".> cc a.c");
        assert_eq!(said, [first, of("dep/b.o", "no such file", "")]);
    }
}
