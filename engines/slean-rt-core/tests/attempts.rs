//! spec 010 FR118: several tries side by side, each of which may never end (`slean_rt_core::attempt`). Each case is a process of its own, with one thread and with more, for one that never ends
//! stays there.
#![cfg(feature = "abi")]
use slean_base::desks::{self, Kind};
use slean_init as _;
use slean_rt as _;
use slean_rt_core::attempt::{Came, Stop, Tries, lets_go, side_by_side};
use slean_rt_core::session::Session;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const MARK: &str = "SLEAN_INTERNAL_TEST_ALONE";

fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

/// `f` with 1, 2, 3, 4 and 16 threads, each in a process of its own.
fn with_threads(test: &str, f: fn(u32)) {
    if let Ok(threads) = std::env::var(MARK) {
        // SAFETY: once, before any Lean code runs in this process.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        slean_rt_core::session::enable();
        slean_rt_core::session::freeze();
        let threads = threads.parse().unwrap();
        slean_rt_core::task::lean_init_task_manager_using(threads);
        // (on a thread that has as much stack as those of Lean's, as whoever asks for tries is on)
        let on = std::thread::Builder::new().stack_size(1 << 30);
        return on.spawn(move || f(threads)).unwrap().join().unwrap();
    }
    for threads in ["1", "2", "3", "4", "16"] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env(MARK, threads)
            .env("LEAN_NUM_THREADS", threads)
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        let is_right = out.status.success() && said.contains("1 passed");
        assert!(is_right, "with {threads} threads: {said}");
    }
}

/// What each of them does.
#[derive(Clone, Copy, PartialEq)]
enum Does {
    /// It gives its number.
    Ends,
    /// It stops as soon as it's told to.
    Asks,
    /// It never asks and never ends, until the test lets it.
    Never,
    Panics,
}

struct All {
    does: Vec<Does>,
    /// Which of them have begun, in their order.
    begun: Arc<Mutex<Vec<usize>>>,
    lets_go: Arc<AtomicBool>,
    given_up: Arc<AtomicUsize>,
    after_all: Arc<AtomicUsize>,
    /// How many may be given up before no more are made.
    enough: usize,
}

impl All {
    fn new(does: &[Does]) -> All {
        All {
            does: does.to_vec(),
            begun: Arc::default(),
            lets_go: Arc::default(),
            given_up: Arc::default(),
            after_all: Arc::default(),
            enough: usize::MAX,
        }
    }
}

impl Tries for All {
    type Out = usize;

    fn run(&self, i: usize, stops: &dyn Fn(Stop)) -> usize {
        self.begun.lock().unwrap().push(i);
        let is_told = Arc::new(AtomicBool::new(false));
        let its = is_told.clone();
        stops(Box::new(move || its.store(true, SeqCst)));
        match self.does[i] {
            Does::Ends => {}
            Does::Asks => {
                while !is_told.load(SeqCst) {
                    std::thread::yield_now();
                }
            }
            Does::Never => {
                while !self.lets_go.load(SeqCst) {
                    std::thread::yield_now();
                }
            }
            Does::Panics => panic!("this one can't"),
        }
        i
    }

    fn is_given_up(&self, _: usize) -> bool {
        self.given_up.fetch_add(1, SeqCst) + 1 < self.enough
    }

    fn has_ended_after_all(&self, _: usize) {
        self.after_all.fetch_add(1, SeqCst);
    }
}

fn until(is_so: impl Fn() -> bool) {
    let from = Instant::now();
    while !is_so() {
        assert!(from.elapsed() < Duration::from_secs(30), "it never comes");
        std::thread::sleep(ms(1));
    }
}

/// What came of each, without how long it took.
fn short(came: &[Came<usize>]) -> String {
    let one = |came: &Came<usize>| match came {
        Came::Ended(i, why) => format!("{i}{}", why.map_or("", |_| " when told")),
        Came::GoesOn(why, ran) => {
            assert!(*ran >= ms(1000), "{ran:?}");
            format!("goes on ({why:?})")
        }
        Came::Never(why) => format!("never ({why:?})"),
    };
    came.iter().map(one).collect::<Vec<_>>().join(", ")
}

/// Those that end give what they have in their order; one that's too late is told; one that never ends is given up; and as often as that is asked, one that's asked for later comes to its end:
/// with as many threads as there are, more of them have been given up than that.
#[test]
fn what_never_ends_holds_up_nobody() {
    with_threads("what_never_ends_holds_up_nobody", |threads| {
        use Does::{Asks, Ends, Never};
        let mut left = Vec::new();
        for round in 0..=threads {
            let all = All::new(&[Never, Ends, Asks, Ends, Never, Ends]);
            left.push((all.lets_go.clone(), all.after_all.clone()));
            let given_up = all.given_up.clone();
            let from = Instant::now();
            let came = side_by_side(all, vec![Some(ms(50)); 6], None, &|| false);
            let says = "goes on (Late), 1, 2 when told, 3, goes on (Late), 5";
            assert_eq!(short(&came), says, "round {round}");
            assert_eq!(given_up.load(SeqCst), 2);
            // (with one thread they come one after the other)
            assert!(
                from.elapsed() < Duration::from_secs(20),
                "{:?}",
                from.elapsed()
            );
            // whatever slean or a program does after it has its threads
            assert_eq!(desks::later(Kind::default(), || 7).get(), 7);
            assert_eq!(desks::each(100, |i| i).len(), 100);
        }
        // those that end after all say so, and nobody waits for them
        assert!(
            left.iter()
                .all(|(_, after_all)| after_all.load(SeqCst) == 0)
        );
        left.iter()
            .for_each(|(lets_go, _)| lets_go.store(true, SeqCst));
        until(|| {
            left.iter()
                .all(|(_, after_all)| after_all.load(SeqCst) == 2)
        });
    });
}

/// Where nobody says how many, as many are at work at once as there are threads: the desks' places say that, and nothing here does. Those that were given up count for nothing.
#[test]
fn as_many_at_once_as_there_are_threads() {
    with_threads("as_many_at_once_as_there_are_threads", |threads| {
        struct Sees(Arc<[AtomicUsize; 2]>, usize);
        impl Tries for Sees {
            type Out = ();
            fn run(&self, _: usize, _: &dyn Fn(Stop)) {
                let [now, most] = &*self.0;
                most.fetch_max(now.fetch_add(1, SeqCst) + 1, SeqCst);
                // (until all are there, and a while longer, for one too many)
                until(|| most.load(SeqCst) >= self.1);
                std::thread::sleep(ms(2));
                now.fetch_sub(1, SeqCst);
            }
        }
        let most = || {
            let seen: Arc<[AtomicUsize; 2]> = Arc::default();
            side_by_side(
                Sees(seen.clone(), threads as usize),
                vec![None; 100],
                None,
                &|| false,
            );
            seen[1].load(SeqCst)
        };
        assert_eq!(most(), threads as usize);
        let all = All::new(&vec![Does::Never; threads as usize]);
        let lets_go = all.lets_go.clone();
        let came = side_by_side(all, vec![Some(ms(20)); threads as usize], None, &|| false);
        assert!(came.iter().all(|came| matches!(came, Came::GoesOn(..))));
        assert_eq!(most(), threads as usize);
        lets_go.store(true, SeqCst);
    });
}

/// One by itself is told to stop when its time is over, each time: whoever waits is woken as it begins, also where he waits for something else just then. (Of 179 requests of a REPL with one
/// such try 5 got no answer: another wait of the same thread had taken that.)
#[test]
fn one_by_itself_is_told_in_time() {
    with_threads("one_by_itself_is_told_in_time", |threads| {
        let round = Arc::new(AtomicUsize::new(0));
        let its = round.clone();
        std::thread::spawn(move || {
            loop {
                let before = its.load(SeqCst);
                std::thread::sleep(Duration::from_secs(10));
                if its.load(SeqCst) == before {
                    eprintln!("with {threads} threads round {before} never ends");
                    std::process::exit(3);
                }
            }
        });
        for _ in 0..1000 {
            // (until the desks' threads sleep: one that has to be woken for it begins it a moment later)
            std::thread::sleep(ms(1));
            let came = side_by_side(All::new(&[Does::Asks]), vec![Some(ms(1))], None, &|| false);
            assert_eq!(short(&came), "0 when told");
            // the same for one that's called off just as it begins
            std::thread::sleep(ms(1));
            let all = All::new(&[Does::Asks]);
            let (begun, is_off) = (all.begun.clone(), Arc::new(AtomicBool::new(false)));
            let (off, me) = (is_off.clone(), std::thread::current());
            let calls = std::thread::spawn(move || {
                while begun.lock().unwrap().is_empty() {
                    std::hint::spin_loop();
                }
                off.store(true, SeqCst);
                me.unpark();
            });
            let came = side_by_side(all, vec![None], None, &|| is_off.load(SeqCst));
            assert_eq!(short(&came), "0 when told");
            calls.join().unwrap();
            round.fetch_add(1, SeqCst);
        }
    });
}

/// It spins once it's dropped, until the test lets it: what a program has registered for the end of something that it made.
struct SpinsAsItGoes(Arc<AtomicBool>, Arc<AtomicUsize>);

impl Drop for SpinsAsItGoes {
    fn drop(&mut self) {
        self.1.fetch_add(1, SeqCst);
        while !self.0.load(SeqCst) {
            std::thread::yield_now();
        }
    }
}

/// What a program has registered for being stopped, and what goes with what it made, runs its code and may never end either: nobody waits for that, and it holds up nobody, however many there are
/// of it. So a try that stops as it's told is over right then, and one that ends in time gives its answer. (It ran on the thread that waits for all of them, which never came back.)
#[test]
fn what_runs_as_one_stops_or_goes_may_never_end() {
    with_threads("what_runs_as_one_stops_or_goes_may_never_end", |threads| {
        struct Leaves {
            may_end: Arc<AtomicBool>,
            spins: Arc<AtomicUsize>,
        }
        impl Tries for Leaves {
            type Out = SpinsAsItGoes;
            fn run(&self, i: usize, stops: &dyn Fn(Stop)) -> SpinsAsItGoes {
                let new = || SpinsAsItGoes(self.may_end.clone(), self.spins.clone());
                let (is_told, goes) = (Arc::new(AtomicBool::new(false)), new());
                let told = is_told.clone();
                stops(Box::new(move || {
                    told.store(true, SeqCst);
                    drop(goes);
                }));
                while i == 0 && !is_told.load(SeqCst) {
                    std::thread::yield_now();
                }
                new()
            }
        }
        let (may_end, spins) = (Arc::new(AtomicBool::new(false)), Arc::default());
        for round in 1..=threads as usize + 2 {
            let all = Leaves {
                may_end: may_end.clone(),
                spins: Arc::clone(&spins),
            };
            let from = Instant::now();
            let came = side_by_side(all, vec![Some(ms(50)), None], None, &|| false);
            assert!(
                from.elapsed() < ms(900),
                "{:?}: it's over as soon as it stops",
                from.elapsed()
            );
            for (i, came) in came.into_iter().enumerate() {
                let Came::Ended(out, why) = came else {
                    panic!("{i} didn't stop");
                };
                assert_eq!(why.is_some(), i == 0);
                lets_go(out);
            }
            // (what stops the first one, what would have stopped the second, and both answers)
            // (this thread has the only place where there's one, and gives it away as it waits)
            desks::rests(|| until(|| spins.load(SeqCst) == 4 * round));
            assert_eq!(desks::later(Kind::default(), || 7).get(), 7);
            assert_eq!(desks::each(100, |i| i).len(), 100);
        }
        may_end.store(true, SeqCst);
    });
}

/// At most so many at once, the first ones first; and with no limit of time nobody is told anything.
#[test]
fn they_come_in_their_order() {
    with_threads("they_come_in_their_order", |_| {
        let all = All::new(&[Does::Ends; 200]);
        let begun = all.begun.clone();
        let came = side_by_side(all, vec![None; 200], Some(1), &|| false);
        assert!((came.iter().enumerate()).all(|(i, came)| *came == Came::Ended(i, None)));
        assert_eq!(*begun.lock().unwrap(), (0..200).collect::<Vec<_>>());
        let came = side_by_side(All::new(&[]), vec![], None, &|| false);
        assert!(came.is_empty());
    });
}

/// Once they're called off, those that nobody has begun never are, those that ask stop, and one that doesn't is given up.
#[test]
fn they_are_called_off() {
    with_threads("they_are_called_off", |_| {
        use Does::{Asks, Ends, Never};
        let all = All::new(&[Asks, Never, Ends, Ends]);
        let (begun, is_off) = (all.begun.clone(), Arc::new(AtomicBool::new(false)));
        let (off, me) = (is_off.clone(), std::thread::current());
        let calls = std::thread::spawn(move || {
            until(|| !begun.lock().unwrap().is_empty());
            off.store(true, SeqCst);
            me.unpark();
        });
        // (two at a time at most, so that the others can't have begun)
        let from = Instant::now();
        let came = side_by_side(all, vec![None; 4], Some(2), &|| is_off.load(SeqCst));
        calls.join().unwrap();
        let said = short(&came);
        let second = ["goes on (CalledOff)", "never (CalledOff)"];
        let right =
            second.map(|s| format!("0 when told, {s}, never (CalledOff), never (CalledOff)"));
        assert!(right.contains(&said), "{said}");
        assert!(
            from.elapsed() < Duration::from_secs(5),
            "{:?}",
            from.elapsed()
        );
    });
}

/// Whoever counts those that are given up can say that it's enough: no more are begun.
#[test]
fn no_more_are_begun_once_it_is_enough() {
    with_threads("no_more_are_begun_once_it_is_enough", |_| {
        use Does::{Ends, Never};
        let mut all = All::new(&[Never, Ends, Ends]);
        all.enough = 1;
        let begun = all.begun.clone();
        let came = side_by_side(all, vec![Some(ms(20)); 3], Some(1), &|| false);
        assert_eq!(
            short(&came),
            "goes on (Late), never (Enough), never (Enough)"
        );
        assert_eq!(*begun.lock().unwrap(), [0]);
    });
}

/// Each begins as a task does: what the kernel counts on its thread starts at 0, whatever the one before it on that thread has left there. (A check that ran into its limit leaves the count at
/// that, and every later one with that limit would be refused.)
#[test]
fn each_begins_with_the_kernels_count_at_0() {
    with_threads("each_begins_with_the_kernels_count_at_0", |_| {
        thread_local! { static COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
        slean_rt_core::init::set_kernel_reset_hook(|| COUNT.set(0));
        struct Counts;
        impl Tries for Counts {
            type Out = usize;
            fn run(&self, _: usize, _: &dyn Fn(Stop)) -> usize {
                COUNT.replace(5)
            }
        }
        let came = side_by_side(Counts, vec![None; 50], None, &|| false);
        assert!(
            came.iter().all(|came| *came == Came::Ended(0, None)),
            "{came:?}"
        );
    });
}

/// A panic of one comes out where they were asked for, once the others are over; and they're all of the session that asks for them, which ends once they're over.
#[test]
fn a_panic_comes_out_and_a_session_has_them() {
    with_threads("a_panic_comes_out_and_a_session_has_them", |_| {
        let session = Session::new();
        let its = session.clone();
        let ran = session.run(move || {
            struct Sees(Arc<Session>, Arc<AtomicUsize>);
            impl Tries for Sees {
                type Out = ();
                fn run(&self, _: usize, _: &dyn Fn(Stop)) {
                    let here = slean_rt_core::session::current().expect("its session");
                    assert!(Arc::ptr_eq(&here, &self.0));
                    self.1.fetch_add(1, SeqCst);
                }
            }
            let seen = Arc::new(AtomicUsize::new(0));
            side_by_side(
                Sees(its.clone(), seen.clone()),
                vec![None; 20],
                None,
                &|| false,
            );
            let all = All::new(&[Does::Ends, Does::Panics, Does::Ends]);
            let begun = all.begun.clone();
            let run = || side_by_side(all, vec![None; 3], None, &|| false);
            let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
            let said = ended.expect_err("one can't").downcast::<&str>().unwrap();
            (seen.load(SeqCst), *said, begun.lock().unwrap().len())
        });
        assert_eq!(ran.ok(), Some((20, "this one can't", 3)));
        session.end();
        assert!(session.wait_idle(Some(Duration::from_secs(20))));
    });
}
