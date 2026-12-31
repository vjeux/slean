//! A process that the system gives no more memory: the addresses are taken. (A limit, as `ulimit -v` sets one, is kept by Linux alone.)

use slean_os::pages;

/// A block for which a process then asks. (Where macOS 26 has no room for one of up to 1 MiB, its C library ends the process by a trap and tells nobody that there's no memory. It says so of 3 MiB and more.)
pub const A_BLOCK: usize = 4 << 20;

/// The addresses that are taken, until this is dropped.
pub struct Taken(Vec<(usize, usize)>);

/// From now on the system refuses the process each block of `least` bytes or more: wherever so many addresses were free together, they're taken. (The small ones cost Windows up to
/// half a minute. A test that wants only something large refused leaves them alone.)
pub fn refuse(least: usize) -> Taken {
    // (room for all of them, while there's some)
    let mut taken = Vec::with_capacity(4096);
    let mut len = 1 << 46;
    while len >= least && taken.len() < taken.capacity() {
        match pages::reserve(len) {
            Some(at) => taken.push((at, len)),
            None => len /= 2,
        }
    }
    Taken(taken)
}

impl Drop for Taken {
    fn drop(&mut self) {
        for (at, len) in self.0.drain(..) {
            // SAFETY: taken above, and nobody has it.
            unsafe { pages::free(at, len) };
        }
    }
}
