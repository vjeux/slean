//! spec 010 FR95: the C library's `pthread_detach`, which std calls for a thread that nobody joins, is this binary's own here and notes
//! who asks for whose thread.
#![cfg(target_os = "linux")]

use slean_base::concurrency::{Budget, par_map_on};
use std::ffi::c_int;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

/// How many threads were let go of by another one, and by themselves.
static BY_ANOTHER: AtomicUsize = AtomicUsize::new(0);
static BY_ITSELF: AtomicUsize = AtomicUsize::new(0);

#[unsafe(no_mangle)]
unsafe extern "C" fn pthread_detach(thread: libc::pthread_t) -> c_int {
    type Detach = unsafe extern "C" fn(libc::pthread_t) -> c_int;
    // SAFETY: the C library's function of this name, which has this type; its caller's contract is this one's.
    unsafe {
        let by = match libc::pthread_self() == thread {
            true => &BY_ITSELF,
            false => &BY_ANOTHER,
        };
        by.fetch_add(1, Ordering::SeqCst);
        let detach = libc::dlsym(libc::RTLD_NEXT, c"pthread_detach".as_ptr());
        assert!(!detach.is_null(), "the C library's pthread_detach");
        std::mem::transmute::<*mut libc::c_void, Detach>(detach)(thread)
    }
}

/// spec 010 FR95: a thread that nobody joins lets go of itself, once its work is done, and however short that is, no other thread does:
/// a burst's helpers, threads in a scope, and those that nobody waits for. (Control: std's own are let go of by whoever started them.)
#[test]
fn a_thread_is_let_go_of_by_itself() {
    let by = || {
        (
            BY_ANOTHER.load(Ordering::SeqCst),
            BY_ITSELF.load(Ordering::SeqCst),
        )
    };
    drop(std::thread::spawn(|| ()));
    assert_eq!(by(), (1, 0), "std's own");

    let (go, wait) = mpsc::channel::<()>();
    let wait = Arc::new(Mutex::new(wait));
    for _ in 0..50 {
        let wait = wait.clone();
        slean_base::thread::spawn(move || {
            let _ = wait.lock().expect("no panic").recv();
        });
    }
    assert_eq!(by(), (1, 0), "while they work");
    drop(go);
    let until = Instant::now() + Duration::from_secs(60);
    while by().1 < 50 && Instant::now() < until {
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(by(), (1, 50), "once their work is done");

    let budget = Budget::new(16);
    for items in (0..400).map(|i| 2 + i % 40) {
        let doubled = par_map_on(&budget, items, 0, None, |i| 2 * i);
        assert_eq!(doubled.len(), items);
    }
    slean_base::sync::scope(|s| {
        for _ in 0..200 {
            s.spawn(|| ());
            slean_base::thread::spawn(|| ());
        }
    });
    assert_eq!(by().0, 1, "of threads with short work");
}
