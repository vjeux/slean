//! spec 027 FR75: a step of slean's own whose result may be used again, on the thread that makes it. While it runs, whoever does something
//! that a list of what the step read can't tell of says so ([`spoils`]), and the result isn't kept: a user's code that runs, a walk
//! over the environment's constants, an order that a new name's hash decides, work on another thread, a cell that others have, too.

use crate::desks::Apart;
use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// How many steps all threads make now. While there's none, nobody asks for its own thread's: that's one load at each of the many places
/// that say something of a step. (A thread that makes one has counted it before, and finds it here.)
static MAKING: Apart<AtomicUsize> = Apart(AtomicUsize::new(0));

thread_local! {
    /// The number of the step that this thread makes, 0 for none.
    static NOW: Cell<u64> = const { Cell::new(0) };
    /// The last step that this thread began, or that was spoiled, and why its result isn't to be used again. (It stays when an error
    /// leaves the frames of a step in another one, which finds a number here that isn't its own.)
    static SPOILED: Cell<(u64, Option<&'static str>)> = const { Cell::new((0, None)) };
    /// How often its steps were spoiled ([`spoiled`]).
    static TIMES: Cell<u64> = const { Cell::new(0) };
    /// The cells that it may read ([`compared`]).
    static COMPARED: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

crate::noted! {
    /// What this thread makes, noted before an evaluation ([`crate::scoped`]).
    pub fn note { now: cell(NOW), compared: copied(COMPARED) }
}

/// The number of the step that this thread makes, 0 for none: another one for each, and none that numbers a recording's frame.
#[inline(always)]
pub fn now() -> u64 {
    match MAKING.0.load(Ordering::Relaxed) {
        0 => 0,
        _ => of_this_thread(),
    }
}

#[cold]
#[inline(never)]
fn of_this_thread() -> u64 {
    NOW.get()
}

/// The result of the step isn't to be used again. (Of several reasons, the first one stays.)
#[inline(always)]
pub fn spoils(why: &'static str) {
    #[cold]
    #[inline(never)]
    fn in_a_step(step: u64, why: &'static str) {
        TIMES.set(TIMES.get() + 1);
        if !matches!(SPOILED.get(), (of, Some(_)) if of == step) {
            SPOILED.set((step, Some(why)));
        }
    }
    match now() {
        0 => {}
        step => in_a_step(step, why),
    }
}

/// How often somebody has spoiled a step of this thread's so far, asked in one; none outside. Where it's the same before and after something, that did
/// nothing of the kind, whatever the rest of the step does.
pub fn spoiled() -> Option<u64> {
    (now() != 0).then(|| TIMES.get())
}

/// [`spoils`] where `is` says so, which nobody asks outside of a step.
#[inline(always)]
pub fn spoils_if(is: impl FnOnce() -> bool, why: &'static str) {
    #[cold]
    #[inline(never)]
    fn asks(is: impl FnOnce() -> bool, why: &'static str) {
        if is() {
            spoils(why);
        }
    }
    if now() != 0 {
        asks(is, why);
    }
}

/// The step reads or writes the shared cell at `cell`, which is one of [`compared`] where that's no matter.
#[cold]
pub fn reaches(cell: usize) {
    if !COMPARED.with_borrow(|cells| cells.contains(&cell)) {
        spoils("a cell that others have, too");
    }
}

/// While `f` runs, a step may read the cells `cells`: whoever keeps one compares what's in them.
pub fn compared<R>(cells: Vec<usize>, f: impl FnOnce() -> R) -> R {
    let _cells = crate::scoped::replace(&COMPARED, cells);
    f()
}

/// `f`, which finds what's worked out once and for all, or works it out: no part of the step that this thread makes. Whoever makes that
/// step again is given the very same by `f`, whatever `f` read or did the first time, and that isn't done again.
pub fn beside<R>(f: impl FnOnce() -> R) -> R {
    let _step = crate::scoped::set(&NOW, 0);
    f()
}

/// Makes the step `f`: its result, and why that isn't to be used again. A step in another one spoils that one.
pub fn make<R>(f: impl FnOnce() -> R) -> (R, Option<&'static str>) {
    static LAST: AtomicU64 = AtomicU64::new(1 << 63);
    let number = LAST.fetch_add(1, Ordering::Relaxed) + 1;
    let _counted = Counted::new();
    let _step = crate::scoped::set(&NOW, number);
    SPOILED.set((number, None));
    let r = f();
    let why = match SPOILED.get() {
        (of, why) if of == number => why,
        _ => Some("a step in it"),
    };
    (r, why)
}

/// A step in [`MAKING`], until it's over, however it ends.
struct Counted(Option<crate::scoped::IfLeft>);

impl Counted {
    fn new() -> Counted {
        MAKING.0.fetch_add(1, Ordering::Relaxed);
        Counted(Some(crate::scoped::if_left(Counted::ends)))
    }

    fn ends() {
        MAKING.0.fetch_sub(1, Ordering::Relaxed);
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        drop(self.0.take());
        Counted::ends();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 027 FR75: a step knows who spoiled it, another one doesn't, and outside of one nobody does.
    #[test]
    fn a_step_knows_who_spoiled_it() {
        spoils("nobody asks");
        assert_eq!(spoiled(), None);
        assert_eq!(now(), 0);
        let (first, why) = make(now);
        assert_eq!(why, None);
        let ((), why) = make(|| {
            let before = spoiled();
            assert!(before.is_some() && before == spoiled());
            spoils("a walk");
            let first = spoiled();
            spoils("a task");
            assert!(first > before && spoiled() > first);
        });
        assert_eq!(why, Some("a walk"));
        let ((), why) = make(|| {
            spoils_if(|| false, "a walk");
            spoils_if(|| true, "a task");
        });
        assert_eq!(why, Some("a task"));
        spoils_if(|| unreachable!("outside of a step nobody asks"), "a walk");
        let ((), why) = make(|| compared(vec![8], || reaches(8)));
        assert_eq!(why, None);
        let ((), why) = make(|| compared(vec![8], || reaches(16)));
        assert_eq!(why, Some("a cell that others have, too"));
        let (second, why) = make(|| make(now).0);
        assert_eq!(why, Some("a step in it"));
        assert!(first != 0 && second != first);
        assert_eq!(now(), 0);
    }

    /// spec 027 FR75: what's worked out beside a step doesn't spoil it, but for another step, which would have its list.
    #[test]
    fn beside_a_step_nothing_spoils_it() {
        let ((), why) = make(|| {
            let number = now();
            beside(|| {
                assert_eq!(now(), 0);
                spoils("a walk");
            });
            assert_eq!(now(), number);
        });
        assert_eq!(why, None);
        let ((), why) = make(|| {
            spoils("a walk");
            beside(|| ());
        });
        assert_eq!(why, Some("a walk"));
        let ((), why) = make(|| beside(|| make(|| ()).0));
        assert_eq!(why, Some("a step in it"));
        beside(|| assert_eq!(now(), 0));
    }
}
