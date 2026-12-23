//! spec 017 FR48: the proof-term cache's bodies whose elaboration printed. A proof elaborated
//! asynchronously (`Elab.async`) runs in Lean's `wrapAsyncAsSnapshot`, whose isolated streams
//! capture what it prints (`IO.println` in a tactic) and report it as a message at the command; a
//! hit elaborates nothing and prints nothing, so a body stored from such a run would print in
//! the first build and never again. The bodies a thread stores inside an isolated action are
//! noted ([`note`]) between the action's [`mark`] and its end ([`since`]), and those of an action
//! that printed are not written ([`printed`]).

use crate::sync::Mutex;
use std::cell::RefCell;

thread_local! {
    /// The keys stored on this thread inside its isolated actions, and how many actions it is in.
    static NOTED: RefCell<(Vec<[u8; 32]>, usize)> = const { RefCell::new((Vec::new(), 0)) };
}

/// The keys stored inside an action that printed, until the store asks ([`printed`]).
static PRINTED: Mutex<Vec<[u8; 32]>> = Mutex::new(Vec::new());

/// An isolated action begins on this thread: what [`since`] is given when it ends.
pub fn mark() -> usize {
    NOTED.with(|n| {
        let mut n = n.borrow_mut();
        n.1 += 1;
        n.0.len()
    })
}

/// A body stored under `key` on this thread (none is noted outside an isolated action).
pub fn note(key: [u8; 32]) {
    NOTED.with(|n| {
        let mut n = n.borrow_mut();
        if n.1 > 0 {
            n.0.push(key);
        }
    })
}

/// The isolated action [`mark`] began ends, having printed or not.
pub fn since(mark: usize, printed: bool) {
    let keys = NOTED.with(|n| {
        let mut n = n.borrow_mut();
        n.1 = n.1.saturating_sub(1);
        let at = mark.min(n.0.len());
        n.0.split_off(at)
    });
    if printed && !keys.is_empty() {
        PRINTED
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .extend(keys);
    }
}

/// The isolated actions this thread is in, noted before an evaluation ([`crate::scoped::note`]).
pub(crate) fn note_actions() -> crate::scoped::PutBack {
    let (keys, actions) = NOTED.with(|n| (n.borrow().0.len(), n.borrow().1));
    crate::scoped::PutBack::always(move || {
        NOTED.with(|n| {
            let mut n = n.borrow_mut();
            n.0.truncate(keys);
            n.1 = actions;
        });
    })
}

/// Whether the body stored under `key` was stored inside an action that printed (asked once).
pub fn printed(key: &[u8; 32]) -> bool {
    let mut p = PRINTED.lock().unwrap_or_else(|e| e.into_inner());
    match p.iter().position(|k| k == key) {
        Some(i) => {
            p.swap_remove(i);
            true
        }
        None => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR48: a body stored inside an action that printed is not written, one stored in
    /// an action that did not (nested in it, or after it), or outside any action, is.
    #[test]
    fn bodies_stored_in_an_action_that_printed_are_not_written() {
        note([1; 32]);
        let outer = mark();
        note([2; 32]);
        let inner = mark();
        note([3; 32]);
        since(inner, false);
        note([4; 32]);
        since(outer, true);
        note([5; 32]);
        assert!(!printed(&[1; 32]), "outside any action");
        assert!(printed(&[2; 32]));
        assert!(!printed(&[3; 32]), "its own action printed nothing");
        assert!(printed(&[4; 32]));
        assert!(!printed(&[4; 32]), "asked once");
        assert!(!printed(&[5; 32]), "after the action");
    }
}
