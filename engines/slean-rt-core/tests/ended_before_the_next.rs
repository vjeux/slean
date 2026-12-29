//! spec 044 FR47: a process that runs many sessions keeps no more of the ended ones than it has threads. A binary of its own: it says how many threads there are.
#![cfg(feature = "abi")]
use slean_base::desks::{self, Kind, each, later, rests};
use slean_init as _;
use slean_rt as _;
use slean_rt_core::session::{self, Session, SessionLocal};
use slean_rt_core::stop::run_apart;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

/// How many sessions keep something now, and how many did at once at most.
static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);
/// How many were freed with a session bound.
static BOUND: AtomicUsize = AtomicUsize::new(0);

/// What a session keeps, which takes longer to free than the session runs.
struct Kept;
impl Default for Kept {
    fn default() -> Kept {
        MOST.fetch_max(NOW.fetch_add(1, SeqCst) + 1, SeqCst);
        Kept
    }
}
impl Drop for Kept {
    fn drop(&mut self) {
        BOUND.fetch_add(usize::from(session::bound()), SeqCst);
        std::thread::sleep(Duration::from_millis(5));
        NOW.fetch_sub(1, SeqCst);
    }
}
static KEPT: SessionLocal<Kept> = SessionLocal::new();

/// spec 044 FR47: 200 sessions lie there to be run, and three threads run them. What each one leaves is freed before any of them begins another: so one waits for each thread, and one is
/// freed by it, at most. (Behind the others that wait, all 200 would be there at once.) And no session is bound where it's freed.
#[test]
fn what_a_session_left_goes_before_the_next_one_begins() {
    const THREADS: usize = 3;
    // SAFETY: once, as a program starts.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    session::enable();
    session::freeze();
    slean_base::concurrency::set_budget(THREADS);
    let run = || {
        let ran = run_apart(&Session::new(), || drop(KEPT.get()));
        ran.expect("a thread").expect("it ends as it should");
    };
    let all: Vec<_> = (0..200).map(|i| later(Kind::ranked(i), run)).collect();
    rests(|| {
        let since = Instant::now();
        while all.iter().any(|one| !one.is_over()) || NOW.load(SeqCst) > 0 {
            assert!(
                since.elapsed() < Duration::from_secs(60),
                "{NOW:?} are left"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
    });
    let most = MOST.load(SeqCst);
    println!("{most} sessions at most kept something at once");
    assert!((1..=3 * THREADS).contains(&most), "{most}");
    assert_eq!(BOUND.load(SeqCst), 0, "freed in a session");

    // And what's lent to others doesn't hold it up either: whoever helps leaves that for it.
    let long = std::thread::spawn(|| each(3000, |_| std::thread::sleep(Duration::from_millis(1))));
    std::thread::sleep(Duration::from_millis(50));
    let since = Instant::now();
    drop(Session::new().run(|| drop(KEPT.get())));
    desks::rests(|| {
        while NOW.load(SeqCst) > 0 {
            std::thread::sleep(Duration::from_millis(1));
        }
    });
    assert!(
        since.elapsed() < Duration::from_millis(500),
        "{:?}",
        since.elapsed()
    );
    assert!(!long.is_finished());
    let _ = long.join();
}
