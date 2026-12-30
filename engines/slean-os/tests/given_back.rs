//! What the process holds of memory that it gives back ([`slean_os::pages::anew`]), in a process of its own: it's counted for all of it.
#![cfg(unix)]

use slean_os::pages;

/// spec 044 FR10: the process no longer holds the memory of what was written, and can write there again, which counts as its memory once more. What's beside it stays.
#[test]
fn memory_that_is_new_again_takes_none_until_somebody_writes() {
    const LEN: usize = 256 << 20;
    let own = || slean_os::held(None).unwrap().own as usize;
    let at = pages::new(LEN).unwrap();
    for round in 1..4 {
        let before = own();
        // SAFETY: memory of this test's own, as long as this.
        let bytes = unsafe { core::slice::from_raw_parts_mut(at as *mut u8, LEN) };
        bytes.fill(round);
        assert!(own() > before + LEN / 2);
        // SAFETY: whole pages of it, whose bytes nobody reads any more.
        unsafe { pages::anew(at + LEN / 4, LEN / 2) };
        assert!(own() < before + LEN * 3 / 4, "{round}");
        // SAFETY: as above.
        let read = |i: usize| unsafe { *((at + i) as *const u8) };
        assert_eq!([0, LEN / 4 - 1, LEN * 3 / 4, LEN - 1].map(read), [round; 4]);
        // SAFETY: as above.
        unsafe { pages::anew(at, LEN) };
    }
    // SAFETY: this test's, and done with.
    unsafe { pages::free(at, LEN) };
}
