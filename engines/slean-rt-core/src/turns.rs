//! spec 044 FR56: what many threads want at once is made by one of them, and the others wait for it.
//!
//! A `lake build` runs the imports of a hundred modules at the same moment, and they come to the same files together. Whoever comes first
//! gets the turn ([`Turns::begin`]) and makes it. Whoever comes meanwhile waits ([`Gate::wait`]), and then looks for what was made where it
//! belongs, as if it had come later: the other one may have failed, or have made something that this one can't use, and then it's this one's
//! turn.
//!
//! A turn is over when it's dropped, by a panic too, and when the evaluation that it's in is left for good (spec 015 FR90), whose frames
//! never drop. And a thread may stay where it is with a turn: where its session is stopped (FR10), where it goes on after its session's end
//! and fails, where its run left the process (FR48). Whoever waits looks from time to time whether the turn's session has ended
//! ([`Gate::may_be_lost`]), and the turn is the next one's then. So nobody waits for ever.
//!
//! And nobody sees what a turn left half done: whoever has one puts what it made where others look for it as the last thing. Two may make
//! the same thing where a session has ended, each a whole one, and whoever comes finds one of them.

use crate::session::{Session, current};
use slean_base::scoped::{IfLeft, if_left};
use slean_base::shares::Shares;
use slean_base::sync::{Condvar, Mutex};
use std::collections::hash_map::Entry;
use std::hash::Hash;
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

/// The things of one kind that are made now, by their keys.
pub struct Turns<K>(Shares<K, Arc<Gate>>);

/// Where the others wait for a turn to be over.
pub struct Gate {
    /// Whose turn it is, if it's a session's.
    whose: Option<Weak<Session>>,
    over: Mutex<bool>,
    told: Condvar,
}

/// The calling thread's turn to make something, until this is dropped.
#[must_use = "the turn is over when this is dropped"]
pub struct Turn<K: Copy + Eq + Hash + Send + 'static> {
    of: &'static Turns<K>,
    key: K,
    gate: Arc<Gate>,
    _if_left: IfLeft,
}

impl<K: Copy + Eq + Hash + Send + 'static> Turns<K> {
    pub const fn new() -> Turns<K> {
        Turns(Shares::new())
    }

    /// The caller's turn to make what `key` stands for; or, while it's another's, where to wait for that one.
    ///
    /// (Who gets it looks once more whether the thing is there: another's turn may have ended since the caller looked.)
    pub fn begin(&'static self, key: K) -> Result<Turn<K>, Arc<Gate>> {
        let gate = Arc::new(Gate {
            whose: current().as_ref().map(Arc::downgrade),
            over: Mutex::new(false),
            told: Condvar::new(),
        });
        loop {
            let others = self.0.change(key, |its| match its {
                Entry::Occupied(others) => Some(others.get().clone()),
                Entry::Vacant(mine) => {
                    mine.insert(gate.clone());
                    None
                }
            });
            let Some(others) = others else { break };
            // (asked without the lock: the session may go with this look at it)
            if !others.may_be_lost() {
                return Err(others);
            }
            self.over(key, &others);
        }
        let over = {
            let gate = gate.clone();
            move || self.over(key, &gate)
        };
        Ok(Turn {
            of: self,
            key,
            _if_left: if_left(over),
            gate,
        })
    }

    /// What `there` finds, waited for while it's another's turn to make that; or else the caller's turn. (`there` says none of what the caller can't use, though another
    /// one just made it: then it's the turn of whoever comes first.)
    pub fn there_or_turn<R>(
        &'static self,
        key: K,
        there: impl Fn() -> Option<R>,
    ) -> Result<R, Turn<K>> {
        loop {
            if let Some(it) = there() {
                return Ok(it);
            }
            match self.begin(key) {
                // (another's turn may have ended since it was looked for)
                Ok(turn) => return there().ok_or(turn),
                Err(others) => slean_base::desks::rests(|| others.wait(None)),
            }
        }
    }

    /// The turn of `gate` is over, if it wasn't before.
    fn over(&self, key: K, gate: &Arc<Gate>) {
        let its = self.0.change(key, |its| match its {
            Entry::Occupied(its) if Arc::ptr_eq(its.get(), gate) => Some(its.remove()),
            _ => None,
        });
        drop(its);
        *gate.over.lock().unwrap_or_else(|e| e.into_inner()) = true;
        gate.told.notify_all();
    }
}

impl<K: Copy + Eq + Hash + Send + 'static> Drop for Turn<K> {
    fn drop(&mut self) {
        self.of.over(self.key, &self.gate);
    }
}

/// How long whoever waits for a turn sleeps at most before it looks whether that may be lost.
const LOOKS_AGAIN: Duration = Duration::from_millis(100);

impl Gate {
    /// Whether the turn's session has ended, however it did: a thread of it that has the turn may stay where it is for good.
    fn may_be_lost(&self) -> bool {
        let has_ended = |s: &Weak<Session>| s.upgrade().is_none_or(|s| s.stop().gone());
        self.whose.as_ref().is_some_and(has_ended)
    }

    /// Waits until the turn is over or may be lost, and for `at_most` if that's given. (Nobody has to look out for this wait, as for
    /// one at a lock that a stopped session may hold: it does so itself. And a turn may well take longer than anybody has a lock.)
    pub fn wait(&self, at_most: Option<Duration>) {
        let until = at_most.map(|d| Instant::now() + d);
        while !self.may_be_lost() {
            let left = until.map(|until| until.saturating_duration_since(Instant::now()));
            let sleeps = left.map_or(LOOKS_AGAIN, |left| left.min(LOOKS_AGAIN));
            let over = self.over.lock().unwrap_or_else(|e| e.into_inner());
            let over = self.told.wait_timeout_while(over, sleeps, |over| !*over);
            if *over.unwrap_or_else(|e| e.into_inner()).0 || left.is_some_and(|d| d.is_zero()) {
                return;
            }
        }
    }
}
