//! What the elaborator keeps of a thread's file, once a region was freed: in a process of its own, since a free here counts for all of it.

use slean_cadical as _;
use slean_frontend as _;
use slean_init as _;
use slean_lean::session::*;
use slean_rt as _;

/// spec 003 FR17: a free of a region starts the session over as a whole, on the thread that frees it and, at its next use, on another.
/// (Red first: `whnf`'s answers about names outlived the free, and the next one let go of a name in a file that was empty by then.)
#[test]
fn a_session_starts_over_when_a_region_is_freed() {
    const PART: Field<std::cell::Cell<(u128, u128)>> = Field(|s| &s.proof_cache.pre_split);
    let part = || PART.with(std::cell::Cell::get);
    std::thread::scope(|s| {
        let (tell, told) = std::sync::mpsc::channel();
        let (freed, once_freed) = std::sync::mpsc::channel();
        let other = s.spawn(move || {
            PART.with(|p| p.set((1, 1)));
            tell.send(()).unwrap();
            once_freed.recv().unwrap();
            PART.with(std::cell::Cell::get)
        });
        told.recv().unwrap();
        PART.with(|p| p.set((2, 2)));
        slean_rt::containers::regions::note_freed();
        freed.send(()).unwrap();
        assert_eq!((part(), other.join().unwrap()), ((0, 0), (0, 0)));
    });
}
