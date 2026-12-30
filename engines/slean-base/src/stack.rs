//! How much stack the calling thread has left: what every recursion of slean's asks before it goes on (the
//! interpreter's, the kernel's, `Meta`'s), and what says that a stack ran over. One answer for all of them: the
//! interpreter, the kernels and the signal handler asked the system each for themselves, and where it doesn't say,
//! one took 8 MiB for granted and another never stopped.
//!
//! The system doesn't always say. glibc asks for the thread's processors too, and gives no answer at all where a
//! sandbox refuses `sched_getaffinity`; for a process's first thread it reads `/proc`. Then what counts is the size
//! that the thread was started with ([`started_with`]), as in stock Lean, which never asks for more.
//!
//! A thread that works for one run after another may be kept to a part of its stack for one of them ([`keep_to`]): to what
//! `lean --tstack` asks for, where a run shares its threads with others.

use std::cell::Cell;

/// What every recursion leaves free at the end of its thread's stack, and what a thread gets on top of the stack that
/// was asked for (Lean's `LEAN_STACK_BUFFER_SPACE`).
pub const MARGIN: usize = 128 * 1024;

/// The stack taken for granted, below whoever asks first, where neither the system nor who started the thread says.
const LEAST: usize = 8 << 20;

thread_local! {
    /// The lowest address of this thread's stack, 0 until somebody asked, and whether the system said it.
    static END: Cell<(usize, bool)> = const { Cell::new((0, false)) };
    /// How far down a recursion may go: to [`END`], or not that far ([`keep_to`]).
    static LOW: Cell<usize> = const { Cell::new(0) };
    /// Where [`ends_below`] has put its end, 0 where it didn't.
    static CUT: Cell<usize> = const { Cell::new(0) };
    /// An address near its first frame, 0 where whoever started the thread didn't say so ([`started_with`]).
    static FIRST: Cell<usize> = const { Cell::new(0) };
}

/// How far the calling thread's stack is in use: what lies below isn't. (All that slean asks of a stack goes by this one, and never by where a local variable lies.)
#[inline(always)]
pub fn here() -> usize {
    slean_os::stack_pointer()
}

/// The lowest address of the calling thread's stack from now on: the one that the system said, else `size` bytes below
/// here. (That is a little below the end, by what the stack holds already, which [`MARGIN`] has room for: stock Lean's
/// `save_stack_info`.)
#[cold]
fn note(said: Option<usize>, size: usize) -> usize {
    let low = said.unwrap_or_else(|| here().saturating_sub(size)).max(1);
    END.set((low, said.is_some()));
    LOW.set(low);
    low
}

fn ask(size: usize) -> usize {
    // (the system knows nothing of where [`ends_below`] has put its end)
    let cut = CUT.get();
    note(slean_os::stack().map(|(low, _)| low.max(cut)), size)
}

/// The calling thread was started with a stack of `size` bytes: whoever starts one that may ask here says so, first
/// thing on it, and keeps what this gives while the thread runs: room for the signal handler that says when the stack
/// has run over.
#[must_use]
pub fn started_with(size: usize) -> slean_os::SignalStack {
    ask(size);
    FIRST.set(here());
    slean_os::SignalStack::new()
}

/// The lowest address of the calling thread's stack.
///
/// spec 010 FR65: the system is asked once a thread, as glibc allocates and makes a system call for the answer. A
/// thread's stack stays where it is until the thread ends, and the answer is the thread's own: work that moves to
/// another thread asks there.
pub fn end() -> usize {
    match END.get() {
        (0, _) => ask(LEAST),
        (end, _) => end,
    }
}

/// The address that a recursion of the calling thread's may go down to: the [`end`] of its stack, or not that far, where the thread
/// is kept to a part of it ([`keep_to`]).
#[inline]
pub fn low() -> usize {
    match LOW.get() {
        0 => ask(LEAST),
        low => low,
    }
}

/// [`end`], if this thread asked for it before and the system said it: for a signal handler, where the system can't be
/// asked, as its answer may allocate, and for whoever gives memory back by it, which nobody's word but the system's is
/// good enough for.
pub fn noted_end() -> Option<usize> {
    let (end, said) = END.try_with(Cell::get).ok()?;
    said.then_some(end)
}

/// An address near the first frame of the calling thread's stack, if whoever started the thread said that it begins there ([`started_with`]): for a signal
/// handler, which runs on another stack and can't tell from where it is.
pub fn noted_first() -> Option<usize> {
    let first = FIRST.try_with(Cell::get).ok()?;
    (first != 0).then_some(first)
}

/// What [`end`] and [`low`] say, kept while the thread runs on another stack ([`moved`]) or on a part of this one ([`keep_to`]).
#[derive(Clone, Copy, Debug)]
pub struct Before((usize, bool), usize);

fn now() -> Before {
    let low = low();
    Before(END.get(), low)
}

/// The calling thread, at `here` on its stack, goes on at `top` of another one, on which a recursion may go as far as it might have gone
/// here (the second one that an evaluation runs on, spec 015 FR90): what [`end`] and [`low`] say from now on, until the thread
/// is [`back`].
pub fn moved(here: usize, top: usize) -> Before {
    let before = now();
    let there = |low: usize| top - here.saturating_sub(low);
    END.set((there(before.0.0), true));
    LOW.set(there(before.1));
    before
}

/// spec 044 FR57: a recursion of the calling thread's may use `most` bytes of its stack from here on, [`MARGIN`] among them, as on a
/// thread that's started here with a stack of that size; or all that there is, where that's less. Until the thread is [`back`].
pub fn keep_to(most: usize) -> Before {
    let before = now();
    LOW.set(before.0.0.max(here().saturating_sub(most)));
    before
}

/// The calling thread goes on on the stack that it ran on before, with as much of it as it had.
pub fn back(before: Before) {
    END.set(before.0);
    LOW.set(before.1);
}

/// The bytes of stack that a recursion may still use here: what is left above [`MARGIN`].
#[inline]
pub fn left() -> usize {
    here().saturating_sub(low().saturating_add(MARGIN))
}

/// The stack that Lean gives each of its threads: a gigabyte, or what `lean --tstack` or `LEAN_STACK_SIZE_KB` says ([`leans_is`]).
static LEANS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new((1 << 30) + MARGIN);

pub fn leans_is(size: usize) {
    LEANS.store(size, std::sync::atomic::Ordering::Relaxed);
}

pub(crate) fn leans() -> usize {
    LEANS.load(std::sync::atomic::Ordering::Relaxed)
}

/// The calling thread's stack ends as far below here as one of Lean's does, though more was asked for: so a recursion without an end ends where it does in Lean, and
/// takes no more memory. Until [`is_whole`].
pub(crate) fn is_as_leans() {
    ends_below(leans());
}

/// The calling thread's stack ends `most` bytes below here, as on a thread that was started here with that much, if this one has more. Until [`is_whole`].
pub(crate) fn ends_below(most: usize) {
    if let Some(low) = slean_os::end_stack_below(most) {
        CUT.set(low);
        END.set((low, true));
        LOW.set(low);
    }
}

/// All of the calling thread's stack is there (again). So it has to be as the thread ends: the C library keeps the stack, for a thread that's started later.
pub(crate) fn is_whole() {
    if slean_os::whole_stack() {
        CUT.set(0);
    }
    ask(LEAST);
}

/// What the desks' own code may take, with their locks held, and whoever waits for one of these would wait for good where a stack ran over just there: less than this
/// is as good as none.
const FOR_THE_DESKS: usize = 64 << 10;

/// Ends here, by the stack running over, where that's about to happen: before any lock is held, and said as wherever it happens.
#[inline]
pub(crate) fn has_some() {
    if here().saturating_sub(end()) < FOR_THE_DESKS {
        runs_over(0);
    }
}

#[cold]
#[inline(never)]
fn runs_over(n: u64) -> u64 {
    let frame = std::hint::black_box([n; 64]);
    if n == u64::MAX {
        return 0;
    }
    runs_over(n + 1) + std::hint::black_box(&frame)[7]
}

/// The stack for a thread that wants `full` bytes. A limit on the address space (`ulimit -v`) counts all of it, used or not:
/// there it's no more than one of `parts` of what's left, as the threads after it need stacks as well, and all of them memory.
pub fn share_of(full: usize, parts: usize) -> usize {
    slean_os::address_space_left().map_or(full, |left| full.min(left / parts))
}

/// Whether the process has a limit on its address space (`ulimit -v`): what it only may come to use counts there, each thread's stack as well,
/// and where that's too much it's over with it.
pub fn is_limited() -> bool {
    slean_os::address_space_left().is_some()
}

/// Whether the system has room now for the stack of one more thread, of `size` bytes (a limit on the address space
/// counts a stack in full, used or not).
pub fn has_room_for(size: usize) -> bool {
    slean_os::has_room_for(size)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR65: what is left goes down with each frame and ends [`MARGIN`] above the stack's lowest address,
    /// which every thread has for itself, and which stays the same however often it asks.
    #[test]
    fn each_thread_knows_what_is_left_of_its_own_stack() {
        #[inline(never)]
        fn deeper(left_before: usize) {
            let frame = std::hint::black_box([0u8; 16 << 10]);
            let now = left();
            assert!(now + frame.len() <= left_before, "{now} of {left_before}");
            if now > 64 << 10 {
                deeper(now);
            } else {
                let end = here();
                assert!(end > low() + MARGIN && end < low() + MARGIN + (96 << 10));
            }
            std::hint::black_box(&frame);
        }
        let run = || {
            let first = low();
            assert_eq!(low(), first);
            deeper(left());
            first
        };
        let ends = std::sync::Arc::new(std::sync::Barrier::new(2));
        let threads = [(); 2].map(|()| {
            let ends = ends.clone();
            let run = move || {
                let low = run();
                ends.wait();
                low
            };
            let thread = crate::thread::Builder::new().stack_size(2 << 20);
            thread.spawn(run).unwrap()
        });
        let lows = threads.map(|t| t.join().unwrap());
        assert_ne!(lows[0], lows[1]);
    }

    /// spec 010 FR65: where the system doesn't say where a thread's stack ends, the size that the thread was started with
    /// does, to within [`MARGIN`], and it isn't taken for the system's word. (A Mac gives a thread some KiB more than it was asked for.)
    #[test]
    fn where_the_system_does_not_say_the_size_at_the_start_does() {
        const SIZE: usize = 96 << 20;
        let run = || {
            let (said, _) = slean_os::stack().expect("the system says here");
            let low = note(None, SIZE);
            assert!(low.abs_diff(said) < MARGIN, "{low:#x} for {said:#x}");
            assert_eq!((end(), super::low(), noted_end()), (low, low, None));
            assert!((SIZE - 2 * MARGIN..SIZE).contains(&left()), "{}", left());
        };
        let thread = crate::thread::Builder::new().stack_size(SIZE);
        thread.spawn(run).unwrap().join().unwrap();
    }

    /// spec 044 FR57: a thread that's kept to a part of its stack has that much from where it stands, and never more than there is; kept
    /// to another size in the middle of that, it has that; and afterwards it has what it had. Where the stack ends stays the same,
    /// and on another stack as much is left.
    #[test]
    fn a_thread_is_kept_to_a_part_of_its_stack() {
        const SIZE: usize = 64 << 20;
        /// `much` is left, but for some frames.
        fn left_is(much: usize) {
            assert!(left().abs_diff(much) < 4096, "{} of {much}", left());
        }
        let run = || {
            let _signals = started_with(SIZE);
            let (at, whole) = (end(), left());
            assert_eq!(low(), at);
            let first = keep_to((8 << 20) + MARGIN);
            left_is(8 << 20);
            let second = keep_to((32 << 20) + MARGIN);
            left_is(32 << 20);
            let third = keep_to(usize::MAX);
            left_is(whole);
            back(third);
            back(second);
            left_is(8 << 20);
            assert_eq!((end(), noted_end()), (at, Some(at)));
            // (another stack, a tebibyte above this one)
            let top = here() + (1 << 40);
            let there = moved(here(), top);
            let (its_end, its_low) = (end(), low());
            back(there);
            for (goes_to, much) in [(its_low, 8 << 20), (its_end, whole)] {
                let there = top - goes_to - MARGIN;
                assert!(there.abs_diff(much) < 4096, "{there} of {much}");
            }
            back(first);
            left_is(whole);
            assert_eq!((end(), low()), (at, at));
        };
        let thread = crate::thread::Builder::new().stack_size(SIZE);
        thread.spawn(run).unwrap().join().unwrap();
    }
}
