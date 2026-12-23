//! How much stack the calling thread has left: what every recursion of slean's asks before it goes on (the
//! interpreter's, the kernel's, `Meta`'s), and what says that a stack ran over. One answer for all of them: the
//! interpreter, the kernels and the signal handler asked the system each for themselves, and where it doesn't say,
//! one took 8 MiB for granted and another never stopped.

use std::cell::Cell;

/// What every recursion leaves free at the end of its thread's stack, and what a thread gets on top of the stack that
/// was asked for (Lean's `LEAN_STACK_BUFFER_SPACE`).
pub const MARGIN: usize = 128 * 1024;

/// The stack taken for granted, below whoever asks first, where the system does not say.
const LEAST: usize = 8 << 20;

thread_local! {
    /// The lowest address of this thread's stack; 0 until somebody asked.
    static LOW: Cell<usize> = const { Cell::new(0) };
}

/// An address on the calling thread's stack, near its end that is in use.
#[inline(always)]
fn here() -> usize {
    let x = 0u8;
    std::hint::black_box(&raw const x).addr()
}

/// The lowest address of the calling thread's stack.
///
/// spec 010 FR65: the system is asked once a thread, as glibc allocates and makes a system call for the answer. A
/// thread's stack stays where it is until the thread ends, and the answer is the thread's own: work that moves to
/// another thread asks there.
#[inline]
pub fn low() -> usize {
    #[cold]
    fn ask() -> usize {
        let low = slean_os::stack().map_or_else(|| here().saturating_sub(LEAST), |(low, _)| low);
        LOW.set(low.max(1));
        low
    }
    match LOW.get() {
        0 => ask(),
        low => low,
    }
}

/// [`low`], if this thread asked for it before: for a signal handler, where the system can't be asked, as its answer
/// may allocate.
pub fn noted_low() -> Option<usize> {
    let low = LOW.try_with(Cell::get).ok()?;
    (low != 0).then_some(low)
}

/// The bytes of stack that a recursion may still use here: what is left above [`MARGIN`].
#[inline]
pub fn left() -> usize {
    here().saturating_sub(low().saturating_add(MARGIN))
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
            assert_eq!(noted_low(), None);
            let first = low();
            assert_eq!((low(), noted_low()), (first, Some(first)));
            deeper(left());
            first
        };
        let thread = || std::thread::Builder::new().stack_size(2 << 20);
        let ends = &std::sync::Barrier::new(2);
        let lows = std::thread::scope(|s| {
            let threads = [(); 2].map(|()| {
                let run = move || {
                    let low = run();
                    ends.wait();
                    low
                };
                thread().spawn_scoped(s, run).unwrap()
            });
            threads.map(|t| t.join().unwrap())
        });
        assert_ne!(lows[0], lows[1]);
    }
}
