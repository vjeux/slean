//! What a signal's handler is told ([`slean_os::fault`]), in a process of its own: a page is taken away and put back, and no other test's memory may come between.
#![cfg(unix)]

use slean_os::{fault, pages};
use std::ffi::c_void;
use std::sync::atomic::{AtomicI32, AtomicUsize, Ordering::SeqCst};

/// 1 where the handler was told of memory that isn't for that, 2 of any other.
static SAID: AtomicI32 = AtomicI32::new(0);
static AT: AtomicUsize = AtomicUsize::new(0);
/// A page, which the handler makes one that can be written.
static PAGE: AtomicUsize = AtomicUsize::new(0);

extern "C" fn handler(signal: i32, info: *mut libc::siginfo_t, context: *mut c_void) {
    // SAFETY: what the kernel gave this handler; a page of the test's.
    unsafe {
        SAID.store(
            1 + i32::from(!fault::may_not(signal, info, context)),
            SeqCst,
        );
        AT.store(fault::stopped_at(context), SeqCst);
        let both = libc::PROT_READ | libc::PROT_WRITE;
        let new = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED;
        let at = PAGE.load(SeqCst) as *mut c_void;
        if libc::mmap(at, slean_os::page_size(), both, new, -1, 0) == libc::MAP_FAILED {
            libc::_exit(9);
        }
    }
}

#[inline(never)]
extern "C" fn writes(at: *mut u64) {
    // SAFETY: a page of the test's, which the handler makes one that can be written.
    unsafe { at.write_volatile(1) }
}

/// spec 003 FR32, spec 044 FR10: a write into memory that nobody can write is told from one where nothing is, and where the thread was is within the function that wrote.
#[test]
fn a_handler_is_told_where_the_thread_was_and_what_it_may_not() {
    let len = slean_os::page_size();
    // SAFETY: a handler for two signals that nothing else in this process raises, and pages of this test's own.
    unsafe {
        for signal in [libc::SIGSEGV, libc::SIGBUS] {
            let mut does: libc::sigaction = core::mem::zeroed();
            does.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            does.sa_sigaction = handler as *const () as usize;
            assert_eq!(libc::sigaction(signal, &does, core::ptr::null_mut()), 0);
        }
        for (is_there, said) in [(true, 1), (false, 2)] {
            let page = pages::new(len).unwrap();
            PAGE.store(page, SeqCst);
            assert!(slean_os::read_only(page as *mut u8, len));
            if !is_there {
                pages::free(page, len);
            }
            writes(page as *mut u64);
            assert_eq!(SAID.load(SeqCst), said, "{is_there}");
            let from = writes as *const () as usize;
            assert!((from..from + 256).contains(&AT.load(SeqCst)));
            assert_eq!(*(page as *const u64), 1);
            pages::free(page, len);
        }
    }
}
