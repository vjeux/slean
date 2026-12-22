//! `SLEAN_LOG=engine-answers` (spec 040 FR94): which of slean's engines answered Meta's questions,
//! and how often, printed when the process exits. The oracle compares the counts of a run that records
//! its steps with those of the same run without: recording them must have every question answered as
//! it is otherwise. What the printer asks to print a term (a trace's own) is not counted.

use std::collections::BTreeMap;
use std::sync::{Mutex, Once, OnceLock};

/// Who answered a question.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum By {
    /// The native engine.
    Engine,
    /// The native engine, with the exception Lean throws there.
    Exception,
    /// Lean's own code, ported: the engine declined.
    Lean,
    /// No engine: the terms say the answer.
    Glance,
    /// An earlier answer.
    Kept,
}

static COUNTS: Mutex<BTreeMap<(&'static str, By), u64>> = Mutex::new(BTreeMap::new());

fn log() -> Option<&'static slean_base::LogTarget> {
    static TO: OnceLock<Option<slean_base::LogTarget>> = OnceLock::new();
    TO.get_or_init(|| slean_base::log("engine-answers"))
        .as_ref()
}

/// Counts an answer to `question`.
#[inline]
pub(crate) fn count(question: &'static str, by: By) {
    if log().is_some() {
        add(question, by);
    }
}

#[cold]
fn add(question: &'static str, by: By) {
    if crate::env::pp_ext::printing() {
        return;
    }
    static HOOKED: Once = Once::new();
    HOOKED.call_once(|| {
        slean_rt::io::at_exit(|| {
            let counts = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
            let lines: String = counts
                .iter()
                .map(|((q, by), n)| format!("{q} {by:?}: {n}\n"))
                .collect();
            if let Some(to) = log() {
                to.write(&lines);
            }
        })
    });
    let mut counts = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    *counts.entry((question, by)).or_insert(0) += 1;
}
