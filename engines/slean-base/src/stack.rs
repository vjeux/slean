//! How much stack the calling thread has left: what every recursion of slean's asks before it goes on (the
//! interpreter's, the kernel's, `Meta`'s), and what says that a stack ran over. One answer for all of them: the
//! interpreter, the kernels and the signal handler asked the system each for themselves, and where it doesn't say,
//! one took 8 MiB for granted and another never stopped.
//!
//! The system doesn't always say. glibc asks for the thread's processors too, and gives no answer at all where a
//! sandbox refuses `sched_getaffinity`; for a process's first thread it reads `/proc`. Then what counts is the size
//! that the thread was started with ([`started_with`]), as in stock Lean, which never asks for more.

use std::cell::Cell;

/// What every recursion leaves free at the end of its thread's stack, and what a thread gets on top of the stack that
/// was asked for (Lean's `LEAN_STACK_BUFFER_SPACE`).
pub const MARGIN: usize = 128 * 1024;

/// The stack taken for granted, below whoever asks first, where neither the system nor who started the thread says.
const LEAST: usize = 8 << 20;

thread_local! {
    /// The lowest address of this thread's stack, 0 until somebody asked, and whether the system said it.
    static LOW: Cell<(usize, bool)> = const { Cell::new((0, false)) };
}

/// An address on the calling thread's stack, near its end that is in use.
#[inline(always)]
pub fn here() -> usize {
    let x = 0u8;
    std::hint::black_box(&raw const x).addr()
}

/// The lowest address of the calling thread's stack from now on: the one that the system said, else `size` bytes below
/// here. (That is a little below the end, by what the stack holds already, which [`MARGIN`] has room for: stock Lean's
/// `save_stack_info`.)
#[cold]
fn note(said: Option<usize>, size: usize) -> usize {
    let low = said.unwrap_or_else(|| here().saturating_sub(size)).max(1);
    LOW.set((low, said.is_some()));
    low
}

fn ask(size: usize) -> usize {
    note(slean_os::stack().map(|(low, _)| low), size)
}

/// The calling thread was started with a stack of `size` bytes: whoever starts one that may ask here says so, first
/// thing on it, and keeps what this gives while the thread runs: room for the signal handler that says when the stack
/// has run over.
#[must_use]
pub fn started_with(size: usize) -> slean_os::SignalStack {
    ask(size);
    slean_os::SignalStack::new()
}

/// The lowest address of the calling thread's stack.
///
/// spec 010 FR65: the system is asked once a thread, as glibc allocates and makes a system call for the answer. A
/// thread's stack stays where it is until the thread ends, and the answer is the thread's own: work that moves to
/// another thread asks there.
#[inline]
pub fn low() -> usize {
    match LOW.get() {
        (0, _) => ask(LEAST),
        (low, _) => low,
    }
}

/// [`low`], if this thread asked for it before and the system said it: for a signal handler, where the system can't be
/// asked, as its answer may allocate, and for whoever gives memory back by it, which nobody's word but the system's is
/// good enough for.
pub fn noted_low() -> Option<usize> {
    let (low, said) = LOW.try_with(Cell::get).ok()?;
    said.then_some(low)
}

/// What [`low`] says of a stack, kept while its thread runs on another one ([`moved`]).
#[derive(Clone, Copy, Debug)]
pub struct Before(usize, bool);

/// The calling thread goes on on another stack, which a recursion may use down to `to` (the second one that an
/// evaluation runs on, spec 015 FR90): what [`low`] says from now on, until the thread is [`back`].
pub fn moved(to: usize) -> Before {
    let (low, said) = LOW.replace((to, true));
    Before(low, said)
}

/// The calling thread goes on on the stack that it ran on before.
pub fn back(before: Before) {
    LOW.set((before.0, before.1));
}

/// The bytes of stack that a recursion may still use here: what is left above [`MARGIN`].
#[inline]
pub fn left() -> usize {
    here().saturating_sub(low().saturating_add(MARGIN))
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
    /// does, to within [`MARGIN`], and it isn't taken for the system's word.
    #[test]
    fn where_the_system_does_not_say_the_size_at_the_start_does() {
        const SIZE: usize = 96 << 20;
        let run = || {
            let (end, _) = slean_os::stack().expect("the system says here");
            let low = note(None, SIZE);
            assert!(low <= end && end - low < MARGIN, "{low:#x} for {end:#x}");
            assert_eq!((super::low(), noted_low()), (low, None));
            assert!((SIZE - 2 * MARGIN..SIZE).contains(&left()), "{}", left());
        };
        let thread = crate::thread::Builder::new().stack_size(SIZE);
        thread.spawn(run).unwrap().join().unwrap();
    }
}
