//! A process that comes out of this one by a `fork`. It has a process of its own here: its child has each file open that this process has, and with it the locks on them, until it ends. Beside
//! it `a_lock_keeps_nobody_from_the_file` found a lock still held that it had just let go, in 49 of 300 runs (Dec 29).
#![cfg(unix)]

use slean_os::fork::Mark;

/// spec 017 FR83: a mark is there in the process that made it, and not in one that came out of that by a `fork`; a mark of that one's own is there.
#[test]
fn a_mark_is_not_there_in_a_process_that_came_out_of_this_one() {
    let mark = Mark::new().unwrap();
    assert!(mark.is_there());
    // SAFETY: the new process asks the marks, and ends.
    let child = unsafe { libc::fork() };
    if child == 0 {
        let own = Mark::new().is_some_and(|own| own.is_there());
        // SAFETY: as said.
        unsafe { libc::_exit(i32::from(mark.is_there() || !own)) };
    }
    let mut how = 1;
    // SAFETY: this test's child.
    unsafe { libc::waitpid(child, &mut how, 0) };
    assert_eq!(how, 0);
    assert!(mark.is_there());
}
