//! spec 015 FR9: how many panics have said their message on this thread, for slean-ir, which doesn't need the runtime: a program's constant that says
//! one as it's computed is computed again by each evaluation, which says it again. Whoever reads such a constant has come to that panic, too.
//! And spec 043 FR39: nobody hears of one in what's done only to see what comes of it ([`unheard`]).

use core::cell::Cell;
use slean_base::scoped::{self, Set};

std::thread_local! {
    static SAID: Cell<u64> = const { Cell::new(0) };
    /// Whether this thread is at work [`unheard`].
    static UNHEARD: Cell<bool> = const { Cell::new(false) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { unheard: cell(UNHEARD) }
}

/// A panic says its message, or somebody reads what was computed as one did.
pub fn says() {
    SAID.set(SAID.get() + 1);
}

/// How many have.
pub fn said() -> u64 {
    SAID.get()
}

/// spec 043 FR39: `f`, which no Lean does there: slean does it only to see what comes of it. A panic that it comes to says nothing and ends nothing, whatever the process does on one; what's behind it goes on with the value that
/// Lean's function has for that. So it is with each task that `f` makes, wherever that runs ([`crate::task_context`]), and with nobody else's.
pub fn unheard<T>(f: impl FnOnce() -> T) -> T {
    let _its = scoped::set(&UNHEARD, true);
    f()
}

/// Whether nobody is to hear of a panic that this thread comes to now.
pub(crate) fn is_unheard() -> bool {
    UNHEARD.get()
}

/// This thread goes on with the work of somebody of whose panics nobody is to hear, or not, until the guard drops: none where that's so already.
pub(crate) fn as_the_work_of(is_unheard: bool) -> Option<Set<bool>> {
    (UNHEARD.get() != is_unheard).then(|| scoped::set(&UNHEARD, is_unheard))
}
