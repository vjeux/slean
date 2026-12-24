//! spec 014 FR94: a check that its thread's stack is too small for is made on a larger one.
//!
//! How much stack a thread of Lean's has is the user's choice (`lean --tstack`, `LEAN_STACK_SIZE_KB`,
//! 1 GiB without), and stock Lean's kernel uses what there is of it. slean-kernel starts no check with
//! less than 64 MiB left ([`room_to_check`]), so in a project that builds with `--tstack=65536` it
//! starts none on the threads that elaborate: every declaration, and every question `Meta` asks of the
//! kernel, comes here.

use crate::exception::{KernelError, R};
use crate::ffi::catch;
use crate::interrupt::{Scope, set_ticks, ticks};
use lean_obj::{Obj, Shared};
use slean_kernel::limits::STACK_MARGIN;
use std::cell::Cell;

/// The stacks asked of the system for such a check's thread, in turn: where it refuses one, it may give
/// a smaller one (`RLIMIT_AS` counts a stack in full, used or not: spec 010 FR21). The first is twice what a thread of
/// Lean's has: for each level that a recursion goes down, slean-kernel takes about what Lean's kernel does or less, and
/// keeps [`STACK_MARGIN`] free. (Not more than twice: a check that goes ever deeper takes ten times as much memory beside
/// its stack, until the stack ends it.)
const LARGE: [usize; 5] = [2 << 30, 1 << 30, 1 << 29, 1 << 28, 1 << 27];

/// The least stack left that a check is made on when the system gives no thread for it.
const LEAST: usize = 4 << 20;

thread_local! {
    /// The system gave no thread for the check made here now: it has to do with what this one has left.
    static NO_OTHER: Cell<bool> = const { Cell::new(false) };
}

slean_base::noted! {
    /// spec 015 FR90: what a check changes for its extent, noted before an evaluation.
    pub fn note { no_other: cell(NO_OTHER) }
}

/// The stack that a check starting here may take: what this thread has left, but the margin that
/// slean-kernel keeps below its recursion. `None` where that would be less than the margin again, too
/// little to start on: [`enough_for`] finds the check another. (Here where it can be: a thread for each
/// declaration cost more than most checks, by its start, its runtime heap and its scheduling on a loaded
/// machine.)
pub(crate) fn room_to_check() -> Option<usize> {
    let left = slean_base::stack::left();
    let room = left.saturating_sub(STACK_MARGIN);
    if room >= STACK_MARGIN {
        return Some(room);
    }
    (NO_OTHER.get() && left >= LEAST).then_some(left)
}

/// What `check` says of the objects `of`, as Lean's `Except`: here, and where this thread has too little
/// stack for it, on a thread with a large one.
pub(crate) fn enough_for(of: &[&Obj], check: impl Fn(&[&Obj]) -> R<Obj> + Sync) -> Obj {
    enough_in(&LARGE, of, &check)
}

/// [`enough_for`] with the first of the stacks `sizes` that the system gives, and where it gives none,
/// with what is left here. One that's no larger than what the check had here would be no help.
fn enough_in(sizes: &[usize], of: &[&Obj], check: &(impl Fn(&[&Obj]) -> R<Obj> + Sync)) -> Obj {
    let (start, had) = (ticks(), slean_base::stack::left());
    let r = check(of);
    let sizes: Vec<usize> = sizes.iter().copied().filter(|&s| s > had).collect();
    if sizes.is_empty() || !matches!(&r, Err(e) if matches!(**e, KernelError::OutOfStack)) {
        return catch(r);
    }
    // The check made again counts once.
    set_ticks(start);
    on_a_thread_of_its_own(&sizes, of, check).unwrap_or_else(|| {
        NO_OTHER.set(true);
        let r = check(of);
        NO_OTHER.set(false);
        catch(r)
    })
}

/// `check` on a thread of its own, in this thread's session (whose stores the kernel takes), recording
/// frame and kernel scope, whose tick count it leaves where the check ends. `None` when the system gives
/// no thread with one of the stacks `sizes`.
fn on_a_thread_of_its_own(
    sizes: &[usize],
    of: &[&Obj],
    check: &(impl Fn(&[&Obj]) -> R<Obj> + Sync),
) -> Option<Obj> {
    let of: Vec<Shared<Obj>> = of.iter().map(|&o| Shared::new(o.clone())).collect();
    let scope = Scope::current();
    let frame = slean_record::active()
        .then(slean_record::current_frame)
        .flatten();
    let run = || {
        let _scopes = scope.enter();
        let answer = || {
            let of: Vec<&Obj> = of.iter().map(Shared::get).collect();
            Shared::new(catch(check(&of)))
        };
        let answer = match &frame {
            Some(frame) => slean_record::with_frame(frame.clone(), answer),
            None => answer(),
        };
        let counted = ticks();
        slean_rt::init::run_thread_finalizers();
        (answer, counted)
    };
    let joined = sizes.iter().find_map(|&size| {
        slean_base::sync::scope(|s| {
            let run = lean_obj::session::carry(&run);
            let thread = slean_base::thread::Builder::new()
                .name("slean-kernel-deep".into())
                .stack_size(size)
                .spawn_scoped(s, move || {
                    let _signals = slean_base::stack::started_with(size);
                    run()
                });
            thread.ok().map(|h| h.join())
        })
    })?;
    // A panic goes on here, where the check would have panicked.
    let (answer, counted) = joined.unwrap_or_else(|p| std::panic::resume_unwind(p));
    set_ticks(counted);
    Some(answer.into_inner())
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::sync::Mutex;

    /// A stack no system gives.
    const TOO_LARGE: usize = 1 << 50;

    /// `f` on a thread that has at most `mib` MiB of stack left, or nearly that.
    fn on<T: Send>(mib: usize, f: impl FnOnce() -> T + Send) -> T {
        slean_base::sync::scope(|s| {
            let thread = slean_base::thread::Builder::new().stack_size(mib.max(8) << 20);
            let thread = thread.spawn_scoped(s, || below(mib << 20, f));
            thread.expect("a thread").join().expect("no panic")
        })
    }

    /// `f`, called from where at most `most` bytes of stack are left. (The C library may give a thread a
    /// larger stack than it asked for, one that another has left.)
    #[inline(never)]
    fn below<T>(most: usize, f: impl FnOnce() -> T) -> T {
        if slean_base::stack::left() <= most {
            return f();
        }
        let taken = std::hint::black_box([0u8; 16 << 10]);
        let r = below(most, f);
        std::hint::black_box(&taken);
        r
    }

    /// Where a check was made.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Made {
        Here,
        /// Here, with too little stack left.
        AsItIs,
        Elsewhere,
    }

    /// Where [`enough_in`] makes a check that is out of stack anywhere but in `enough`, on a thread with
    /// `stack` MiB left that may ask for a stack of `sizes`; whether the answer is `Except.ok`; and the
    /// ticks counted at its end, of 5 that each check counts.
    fn made(stack: usize, sizes: &[usize], enough: &[Made]) -> (Vec<Made>, bool, usize) {
        let made = Mutex::new(Vec::new());
        let (ok, counted) = on(stack, || {
            let here = std::thread::current().id();
            let answer = enough_in(sizes, &[], &|_| {
                let room = room_to_check().ok_or(KernelError::OutOfStack)?;
                let at = if std::thread::current().id() != here {
                    Made::Elsewhere
                } else if slean_base::stack::left() > room + STACK_MARGIN / 2 {
                    Made::Here
                } else {
                    Made::AsItIs
                };
                made.lock().expect("the checks").push(at);
                set_ticks(ticks() + 5);
                if enough.contains(&at) {
                    Ok(Obj::boxed(0))
                } else {
                    Err(Box::new(KernelError::OutOfStack))
                }
            });
            (answer.ctor().expect("an Except").tag() == 1, ticks())
        });
        (made.into_inner().expect("the checks"), ok, counted)
    }

    /// spec 014 FR94: a check is made on its own thread where that has room for it; else on one with the
    /// first large stack that the system gives; else, where it gives no thread at all, on its own thread
    /// with what is left; and only there, or out of the large one, or of one that no other is larger than,
    /// is it out of stack. Made twice, it counts once.
    #[test]
    fn a_check_is_made_where_there_is_stack_for_it() {
        use Made::*;
        let (any, large) = ([Here, AsItIs, Elsewhere], 256 << 20);
        assert_eq!(made(256, &[large], &any), (vec![Here], true, 5));
        assert_eq!(made(60, &[large], &any), (vec![Elsewhere], true, 5));
        assert_eq!(
            made(8, &[TOO_LARGE, large], &any),
            (vec![Elsewhere], true, 5)
        );
        assert_eq!(
            made(256, &[large], &[Elsewhere]),
            (vec![Here, Elsewhere], true, 5)
        );
        assert_eq!(
            made(256, &[large / 2], &[Elsewhere]),
            (vec![Here], false, 5)
        );
        assert_eq!(made(8, &[TOO_LARGE], &any), (vec![AsItIs], true, 5));
        assert_eq!(made(2, &[TOO_LARGE], &any), (vec![], false, 0));
        assert_eq!(made(8, &[large], &[]), (vec![Elsewhere], false, 5));
        assert_eq!(made(8, &[TOO_LARGE], &[]), (vec![AsItIs], false, 5));
    }

    /// spec 014 FR94: a check made on another thread is the calling thread's: in its session, with its
    /// limits, from its ticks on, and what it reads is recorded for the caller's command.
    #[test]
    fn a_check_made_on_another_thread_is_its_callers() {
        use crate::interrupt::{Scopes, heartbeat_budget, rec_depth_budget};
        use slean_record::{ConstPart, Read};
        use slean_rt::session::{Session, bound_session_id};
        let read = on(8, || {
            let session = Session::new();
            let here = std::thread::current().id();
            let check = |_: &[&Obj]| {
                room_to_check().ok_or(KernelError::OutOfStack)?;
                assert_ne!(std::thread::current().id(), here);
                assert_eq!(bound_session_id(), session.id());
                assert_eq!(
                    (heartbeat_budget(), rec_depth_budget()),
                    (Some(100), Some(16 * 7))
                );
                assert_eq!(ticks(), 3);
                slean_record::record_local(1, ConstPart::Kind);
                Ok(Obj::boxed(0))
            };
            let (answer, read) = slean_record::recording(|| {
                session.run(|| {
                    let _scopes = Scopes::new(100, 7, None);
                    set_ticks(3);
                    enough_in(&[256 << 20], &[], &check)
                })
            });
            assert!(answer.is_ok_and(|a| a.ctor().expect("an Except").tag() == 1));
            read
        });
        let read: Vec<Read> = read.reads.into_iter().map(|(r, _)| r).collect();
        let (name, part) = (1, ConstPart::Kind);
        assert_eq!(read, [Read::Const { name, part }]);
    }
}
