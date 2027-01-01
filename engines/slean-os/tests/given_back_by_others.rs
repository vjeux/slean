//! What can be read of memory that another thread may have given back ([`slean_os::copies_if_there`]).

/// spec 010 FR34: whoever takes a census of another thread's memory reads what's there, and is told where the system has it back: on Windows nobody can read it then. (Red there without asking:
/// the process ends.)
#[test]
fn what_another_thread_may_have_given_back_is_copied_if_its_there() {
    const PAGES: usize = 4;
    let page = slean_os::page_size();
    let at = slean_os::pages::new(PAGES * page).unwrap();
    // SAFETY: memory of this test's own, as long as this.
    let bytes = unsafe { core::slice::from_raw_parts_mut(at as *mut u8, PAGES * page) };
    bytes.fill(7);
    let copy = |from: usize, pages: usize| {
        let mut to = vec![0u64; pages * page / 8];
        // SAFETY: as above, there or given back.
        let is_there = unsafe { slean_os::copies_if_there(at + from * page, &mut to) };
        (is_there, to)
    };
    let sevens = u64::from_ne_bytes([7; 8]);
    let whole = |(is_there, to): (bool, Vec<u64>)| is_there && to.iter().all(|w| *w == sevens);
    assert!(whole(copy(0, PAGES)));
    // SAFETY: whole pages of it, whose bytes nobody reads any more.
    unsafe { slean_os::give_back(at + page, page) };
    for (from, pages) in [(1, 1), (0, 2), (1, 2), (0, PAGES)] {
        assert_eq!(copy(from, pages).0, !cfg!(windows), "{from}, {pages}");
    }
    assert!(whole(copy(0, 1)) && whole(copy(2, 2)));
    // SAFETY: this test's, and done with.
    unsafe { slean_os::pages::free(at, PAGES * page) };
}
