//! spec 044 FR59: what a run has of its own in this crate: what its initializers gave, the constants that compiled code read for it, its environments, and the libraries that it
//! loaded. Nobody else asks for these. So they lie together, one of these for each session, which goes when the session has ended. (Each was a table of the process by session
//! and name, with one lock: 176 threads that each made a module of their own came to it for the same names, and none of them wanted what another one had put there.)

use crate::{abi, initialized, interp, library};
use slean_base::shares::Shares;
use slean_base::sync::OnceLock;
use std::cell::RefCell;
use std::sync::{Arc, Weak};

/// What a session has of its own here, or the process outside any.
#[derive(Default)]
pub(crate) struct Own {
    pub(crate) ran: initialized::Its,
    pub(crate) interp: interp::Its,
    pub(crate) library: library::Its,
}

/// Each session's, from when it's first asked for until the session has ended.
static SESSIONS: Shares<u64, Arc<Own>> = Shares::new();

/// What the process has outside any session, once it was asked for there. It stays.
static OUTSIDE: OnceLock<Own> = OnceLock::new();

thread_local! {
    /// The session's that this thread asked for last, so that it finds it again without a lock. The session alone keeps it (FR47).
    static LAST: RefCell<(u64, Weak<Own>)> = const { RefCell::new((0, Weak::new())) };
}

/// `f` with what the bound session has, or what the process has where none is bound.
pub(crate) fn with<R>(f: impl FnOnce(&Own) -> R) -> R {
    match abi::session_id() {
        0 => f(OUTSIDE.get_or_init(Own::default)),
        session => f(&of(session)),
    }
}

/// What the session `session` has.
pub(crate) fn of(session: u64) -> Arc<Own> {
    let of_last = |last: &RefCell<(u64, Weak<Own>)>| {
        let last = last.borrow();
        let is_its = last.0 == session;
        is_its.then(|| last.1.upgrade()).flatten()
    };
    // (a thread that ends may ask still)
    if let Some(its) = LAST.try_with(of_last).ok().flatten() {
        return its;
    }
    let its = SESSIONS.change(session, |its| its.or_default().clone());
    let _ = LAST.try_with(|last| last.replace((session, Arc::downgrade(&its))));
    its
}

/// What `f` finds in what the bound session has, or else in what the process has outside any.
pub(crate) fn find<R>(f: impl Fn(&Own) -> Option<R>) -> Option<R> {
    let session = abi::session_id();
    let bound = (session != 0).then(|| f(&of(session)));
    bound.flatten().or_else(|| f(OUTSIDE.get()?))
}

/// What each session has, in the order of their numbers.
pub(crate) fn each() -> Vec<Arc<Own>> {
    let mut all = Vec::new();
    SESSIONS.for_each(|session, its| all.push((*session, its.clone())));
    // order: a session is there once
    all.sort_unstable_by_key(|(session, _)| *session);
    all.into_iter().map(|(_, its)| its).collect()
}

/// What the session `session` had, which has ended: whoever takes it lets go of it.
pub(crate) fn take(session: u64) -> Option<Arc<Own>> {
    SESSIONS.remove(&session)
}
