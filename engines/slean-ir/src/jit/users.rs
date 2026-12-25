//! spec 010 FR103: where the just-in-time code of the functions lies that Lean's interpreter runs, those of the user's files. The handler
//! of a stack overflow asks for it, in the middle of anything, so what it reads takes no lock. Such code is never freed.

use std::sync::atomic::{AtomicPtr, Ordering};

/// The code of one function, and the one noted before it.
struct Users {
    start: usize,
    end: usize,
    before: *mut Users,
}

/// The one noted last.
static LAST: AtomicPtr<Users> = AtomicPtr::new(std::ptr::null_mut());

/// Notes the `size` bytes of code at `start`.
pub(super) fn note(start: usize, size: usize) {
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
    }
}
