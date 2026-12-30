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
/// freed by it, at most. (Behind the others that wait, all 200 would be there at once.) So it is where each of them hands in the next one, from within work that somebody lends, as a build's
/// modules come: these stood above what the ended ones had left, and a build held all of its modules (72 GiB for 17). And no session is bound where it's freed.
#[test]
fn what_a_session_left_goes_before_the_next_one_begins() {
    const THREADS: usize = 3;
    // SAFETY: once, as a program starts.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    session::enable();
    session::freeze();
    slean_base::concurrency::set_budget(THREADS);
    /// How many have run.
    static RAN: AtomicUsize = AtomicUsize::new(0);
    fn run() {
        let ran = run_apart(&Session::new(), || drop(KEPT.get()));
        ran.expect("a thread").expect("it ends as it should");
        RAN.fetch_add(1, SeqCst);
    }
    /// One after the other in one place, as Lake's modules.
    fn runs_and_hands_in_the_next(left: usize) {
        run();
        if left > 0 {
            drop(later(Kind::ranked(1), move || {
                runs_and_hands_in_the_next(left - 1)
            }));
        }
    }
    let all_at_once = || (0..200).for_each(|i| drop(later(Kind::ranked(i), run)));
    let in_a_row = || {
        // (Lake finds out in work that it lends to others which modules may begin)
        each(THREADS, |_| {
            drop(later(Kind::ranked(1), || runs_and_hands_in_the_next(65)))
        });
    };
    let ways: [(&str, &dyn Fn(), usize); 2] = [
        ("all at once", &all_at_once, 200),
        ("in a row", &in_a_row, 66 * THREADS),
    ];
    for (how, begin, count) in ways {
        (MOST.store(0, SeqCst), RAN.store(0, SeqCst));
        begin();
        rests(|| {
            let since = Instant::now();
            while RAN.load(SeqCst) < count || NOW.load(SeqCst) > 0 {
                let is_late = since.elapsed() > Duration::from_secs(60);
                assert!(!is_late, "{how}: {RAN:?} have run, {NOW:?} are left");
                std::thread::sleep(Duration::from_millis(1));
            }
        });
        let most = MOST.load(SeqCst);
        println!("{how}: {most} sessions at most kept something at once");
        assert!((1..=3 * THREADS).contains(&most), "{how}: {most}");
    }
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
