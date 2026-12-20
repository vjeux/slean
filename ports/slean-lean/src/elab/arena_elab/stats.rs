//! `SLEAN_DEBUG=elab-native-stats`: Stage 4c's outcomes (spec 027), counted by the reason a term
//! the native elaborator could take was left to the standard one, and written to standard error
//! when the process exits (Lean's shell ends with `IO.Process.exit`, which runs the runtime's exit
//! hooks).

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Mutex;

/// Whether the outcomes are counted.
pub(crate) fn on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| slean_base::debug("elab-native-stats"))
}

thread_local! {
    /// Why the term being lowered or elaborated on this thread declined: the first reason noted
    /// (the innermost one), until [`take`].
    static WHY: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Notes why the term declines, unless a reason was noted already (an inner one).
pub(crate) fn note(why: impl FnOnce() -> String) {
    if on() {
        WHY.with(|w| {
            let mut w = w.borrow_mut();
            if w.is_none() {
                *w = Some(why());
            }
        });
    }
}

/// `n` as text (a syntax kind's name).
pub(crate) fn name(n: &lean_types::init::prelude::Name) -> String {
    crate::meta_match::util::name_to_string(n)
}

/// The reason noted, cleared.
pub(crate) fn take() -> Option<String> {
    WHY.with(|w| w.borrow_mut().take())
}

/// The outcomes counted so far, by `(outcome, reason)`.
static COUNTS: Mutex<Option<HashMap<(&'static str, String), u64>>> = Mutex::new(None);

/// Counts one term's outcome (`native`, `lower` or `arena`) with its reason.
pub(crate) fn count(outcome: &'static str, why: String) {
    static HOOKED: std::sync::Once = std::sync::Once::new();
    HOOKED.call_once(|| slean_rt::io::at_exit(report));
    let mut c = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    *c.get_or_insert_with(HashMap::new)
        .entry((outcome, why))
        .or_insert(0) += 1;
}

fn report() {
    let c = COUNTS.lock().unwrap_or_else(|e| e.into_inner());
    let Some(c) = c.as_ref() else {
        return;
    };
    let mut rows: Vec<_> = c.iter().collect();
    rows.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    let mut out = String::from("elab-native-stats:\n");
    for ((outcome, why), n) in rows {
        out.push_str(&format!("{n}\t{outcome}\t{why}\n"));
    }
    eprint!("{out}");
}
