//! spec 003 FR33: a process that comes out of this one by a `fork` takes no memory of the heap and gives none back before whoever forked goes on there. The other threads aren't there, and one of them
//! may have had a lock of the heap's at that moment, as the memory checker has some (`lake` of a checked build stood still so, where it started a program).
#![cfg(unix)]

use slean_rt_core::alloc::{close, persistent};
use slean_rt_core::given::arrays;
use slean_rt_core::making::Of;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering::SeqCst};

/// The process that forks, once it does; and how often one that came out of it has asked for memory or given some back.
static FORKS: AtomicU32 = AtomicU32::new(0);
static ASKED: AtomicUsize = AtomicUsize::new(0);

struct Counts;

fn is_asked() {
    let forks = FORKS.load(SeqCst);
    if forks != 0 && std::process::id() != forks {
        ASKED.fetch_add(1, SeqCst);
    }
}

// SAFETY: each call is passed on to the system's allocator.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        is_asked();
        // SAFETY: the caller's.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        is_asked();
        // SAFETY: the caller's.
        unsafe { System.dealloc(p, layout) }
    }
}

#[global_allocator]
static HEAP: Counts = Counts;

#[test]
fn a_new_process_takes_no_memory_as_it_forks() {
    let (is_on_the_list, goes_on) = (AtomicBool::new(false), AtomicBool::new(false));
    let until = |it: &AtomicBool| {
        while !it.load(SeqCst) {
            std::thread::yield_now();
        }
    };
    // (what gets its elements later is of two processes as they fork, too)
    let _later = arrays(&[3]);
    close();
    slean_base::sync::scope(|s| {
        // (somebody who makes something meanwhile, and isn't there in the new process)
        s.spawn(|| {
            persistent(Of::file(7), || {
                is_on_the_list.store(true, SeqCst);
                until(&goes_on);
            });
        });
        until(&is_on_the_list);
        FORKS.store(std::process::id(), SeqCst);
        // SAFETY: the new process ends at once.
        let child = unsafe { libc::fork() };
        if child == 0 {
            let asked = ASKED.load(SeqCst).min(100);
            // SAFETY: as said.
            unsafe { libc::_exit(asked as i32) };
        }
        let mut how = 1;
        // SAFETY: this test's child.
        unsafe { libc::waitpid(child, &mut how, 0) };
        FORKS.store(0, SeqCst);
        goes_on.store(true, SeqCst);
        assert!(libc::WIFEXITED(how), "{how:#x}");
        assert_eq!(libc::WEXITSTATUS(how), 0, "times that the heap was asked");
    });
}
