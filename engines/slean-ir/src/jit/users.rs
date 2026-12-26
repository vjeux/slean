//! spec 010 FR103: where the just-in-time code of the functions lies that Lean's interpreter runs, those of the user's files. The handler
//! of a stack overflow asks for it, in the middle of anything, so what it reads takes no lock. Such code is never freed.

use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

/// The code of one function, and the one noted before it.
struct Users {
    start: usize,
    end: usize,
    before: *mut Users,
}

/// The one noted last.
static LAST: AtomicPtr<Users> = AtomicPtr::new(std::ptr::null_mut());

/// A bit for each page that such code is in, by the page's number modulo how many bits there are (32 GiB of pages). The handler asks for
/// each of the 16,384 words at the end of a stack, most of which are in no such page, and for those nobody walks the list. Whoever runs a
/// function's code has learned of it after its bits were set.
static PAGES: [AtomicU64; 1 << 17] = [const { AtomicU64::new(0) }; 1 << 17];

const PAGE: usize = 4096;

/// Where the bit of the page numbered `page` is, and the bit.
fn bit(page: usize) -> (&'static AtomicU64, u64) {
    (&PAGES[page / 64 % PAGES.len()], 1 << (page % 64))
}

/// Notes the `size` bytes of code at `start`.
pub(super) fn note(start: usize, size: usize) {
    for page in start / PAGE..(start + size).div_ceil(PAGE) {
        let (word, bit) = bit(page);
        word.fetch_or(bit, Ordering::Relaxed);
    }
    let new = Box::leak(Box::new(Users {
        start,
        end: start + size,
        before: LAST.load(Ordering::Relaxed),
    }));
    let at: *mut Users = new;
    let set = |before| LAST.compare_exchange_weak(before, at, Ordering::Release, Ordering::Relaxed);
    while let Err(before) = set(new.before) {
        new.before = before;
    }
}

/// Whether `at` is in the code of such a function.
pub fn has(at: usize) -> bool {
    let (word, bit) = bit(at / PAGE);
    if word.load(Ordering::Relaxed) & bit == 0 {
        return false;
    }
    let mut next = LAST.load(Ordering::Acquire);
    // SAFETY: null, or one that `note` leaked, which nobody changes once it can be read here.
    while let Some(of) = unsafe { next.as_ref() } {
        if (of.start..of.end).contains(&at) {
            return true;
        }
        next = of.before;
    }
    false
}

#[cfg(test)]
mod tests {
    /// spec 010 FR103: what several threads note at the same time is all there, and nothing beside it.
    #[test]
    fn code_that_was_noted_is_found_by_any_address_in_it() {
        const EACH: usize = 1000;
        let start = |thread: usize, n: usize| (1 << 60) + (thread * EACH + n) * 0x100;
        slean_base::sync::scope(|s| {
            for thread in 0..8 {
                s.spawn(move || (0..EACH).for_each(|n| super::note(start(thread, n), 0x80)));
            }
        });
        for at in (0..8).flat_map(|thread| (0..EACH).map(move |n| start(thread, n))) {
            assert!(super::has(at) && super::has(at + 0x7f));
            assert!(!super::has(at + 0x80) && !super::has(at - 1));
        }
        // (one that goes over two pages' ends)
        let long = 1 << 61;
        super::note(long + 0x800, 0x2000);
        assert!([0x800, 0x1000, 0x27ff].iter().all(|n| super::has(long + n)));
        assert!(
            [0, 0x7ff, 0x2800, 0x3000]
                .iter()
                .all(|n| !super::has(long + n))
        );
    }
}
