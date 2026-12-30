//! A process that the system gives no more memory: all addresses are taken but for a few. (A limit, as `ulimit -v` sets one, is kept by Linux alone.)

use slean_os::pages;

/// The addresses that are taken, until this is dropped.
pub struct Taken(Vec<(usize, usize)>);

/// From now on the system gives the process one block of `most` bytes, or as much in smaller ones, and refuses what is over that.
pub fn leave(most: usize) -> Taken {
    // (room for all of them, while there's some)
    let mut taken = Vec::with_capacity(4096);
    let left = (most > 0).then(|| pages::reserve(most).expect("so much is there"));
    let mut len = 1 << 46;
    while len >= 1 << 16 && taken.len() < taken.capacity() {
        match pages::reserve(len) {
            Some(at) => taken.push((at, len)),
            None => len /= 2,
        }
    }
    if let Some(left) = left {
        // SAFETY: taken above, and nobody has it.
        unsafe { pages::free(left, most) };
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
