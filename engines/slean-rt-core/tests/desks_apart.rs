//! spec 010 FR116: what becomes of work and of who waits for it, where stacks run over, sessions are stopped, threads are refused, or many come at once. Each case is a process of its
//! own, for some end what they're in, or take all places. (By alloc-proof, as they tried `slean_base::desks`.) [`each_case_says_what_it_has_to`] starts them all, with one thread, a
//! few and many; one by itself is `DESKS_CASE=<name> desks_apart-… --exact case --nocapture`.
//! Before a release `release verify` runs them on an ARM machine, too (spec 035 FR52).
#![cfg(all(feature = "abi", unix))]
use slean_base::desks::{self, Kind, Later, after, both, each, each_of, later, promised, rests};
use slean_init as _;
use slean_rt as _;
use slean_rt_core::second_stack::{evaluate, leave};
use slean_rt_core::session::Session;
use slean_rt_core::stop::run_apart;
use std::cell::Cell;
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Barrier, Mutex};
use std::time::{Duration, Instant};

#[inline(never)]
fn deep(n: u64) -> u64 {
    let mut a = [n; 32];
    std::hint::black_box(&mut a);
    if n == u64::MAX {
        return a[3];
    }
    deep(n + 1) + a[(n % 32) as usize]
}
/// What `/proc/self/statm` counts in: an ARM kernel may have pages of 64 KiB.
fn page() -> u64 {
    slean_os::page_size() as u64
}
fn threads() -> u32 {
    std::env::var("LEAN_NUM_THREADS").map_or(16, |n| n.parse().unwrap())
}
fn overflow() {
    std::hint::black_box(deep(0));
}
fn start() {
    slean_base::panic::install_hook();
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // (as `lean --tstack`: this program isn't one of Lean's, which read the variable as they start)
    if let Ok(kib) = std::env::var("LEAN_STACK_SIZE_KB") {
        slean_rt_core::init::told_stack_size(kib.parse::<usize>().unwrap() << 10);
    }
    slean_rt_core::session::enable();
    slean_rt_core::session::freeze();
    slean_rt_core::task::lean_init_task_manager_using(threads());
}
thread_local! { static IN_B: Cell<bool> = const { Cell::new(false) }; }
thread_local! { static WAITS_IN_B: Cell<bool> = const { Cell::new(false) }; }
fn start_with_a_cell() -> usize {
    slean_base::panic::install_hook();
    // SAFETY: once, before any Lean code runs in this process; a new cell with a number.
    unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::session::enable();
        let g = slean_rt_core::lean::lean_st_mk_ref(slean_rt_core::lean::lean_box(1));
        slean_rt_core::session::freeze();
        slean_rt_core::task::lean_init_task_manager_using(threads());
        g as usize
    }
}
fn desks_run(s: &Arc<Session>) -> Arc<desks::Run> {
    s.as_a_run().clone()
}
fn sleep(ms: u64) {
    std::thread::sleep(Duration::from_millis(ms));
}

/// A nap in one of many pieces that begin at `from`, as long as these have taken less than 8 s together: it takes longer than it's asked for, on GitHub's Macs some 17 ms.
fn nap(from: Instant, ms: u64) {
    if from.elapsed() < Duration::from_secs(8) {
        sleep(ms);
    }
}

fn cpu() -> f64 {
    let mut t: libc::timespec = unsafe { std::mem::zeroed() };
    unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) };
    t.tv_sec as f64 + t.tv_nsec as f64 / 1e9
}
/// What another thread puts there, once it has: a `later` may have begun before whoever hands it in puts it down.
fn from_there<T>(there: &Mutex<Option<T>>) -> T {
    rests(|| {
        loop {
            if let Some(x) = there.lock().unwrap().take() {
                return x;
            }
            sleep(1);
        }
    })
}
fn here() -> std::thread::ThreadId {
    std::thread::current().id()
}

/// The calling thread is in a run of its own from now on, with so many threads (0: as many as there are).
fn in_a_run(n: usize) -> Arc<desks::Run> {
    let run = desks::Run::new(|| None);
    if n > 0 {
        run.keep_to(n);
    }
    desks::in_run(Some(run.clone()));
    run
}

fn alive(secs: u64) {
    for s in 1..=secs {
        sleep(1000);
        println!("alive after {s} s");
    }
}

const END: &str = "END of ";

/// What a case says when it's right, besides that it comes to its end; some assert all of it themselves.
fn says(case: &str, threads: u32) -> &'static [&'static str] {
    match case {
        "helper-stops" => &["the session ended: true"],
        "long-piece-after-a-stop" | "long-piece-after-a-stop-by-join" => {
            &["the first session ended: true", "the long piece is done"]
        }
        "ends-at-work" => &["the process ends"],
        "kept-of-another-session" => &["rounds beside another session"],
        "stacks-of-those-that-ended" => &["a later one had all of its stack"],
        "a-run-inside-of-a-small-one" => &["Some(7)"],
        "a-session-inside-of-a-small-one" => &["Ok(Some(7))"],
        "a-small-run-in-a-rest" | "a-small-run-outside" => &["said"],
        "steps-in-a-piece" | "steps-in-a-piece-without-a-desk" => &["round 39: 4000"],
        "steps-without-a-desk" | "deep-steps-without-a-desk" => &["round 39: 4000"],
        "a-list-that-nobody-has" => &["round 39: 4000"],
        "chain-in-a-lost-run" => &["the session ended: true", "the process goes on"],
        "chain-behind-a-dropped-word" => &["the last one ended well: true"],
        "outside-fetches" => &["7"],
        "deep-and-no-memory" => &["[0, 1, 2]"],
        "one-thread" | "two-threads" | "much-memory" => &["said: 5"],
        "no-threads" => &["refused from now on: true", "done: 2"],
        "heartbeats-seen" => &["at most Some(1000000) on the thread", "a later finds 0"],
        "owner-stops" => &[
            "the session ended: true",
            "0 of them begun after the stop, 0 wrong",
        ],
        "queue" => &["(799980000)", "a chain of 100000: 100000 after"],
        "queue-of-one-thread" => &["(127992000)"],
        "rests" => &["it came"],
        "rests-in-a-run-of-one" | "rests-in-a-run-of-two" => &["says so: Ok(5)"],
        "another-s-overflow" => &[
            "run B came to its end, and got it: true",
            "run A came to its end: true",
        ],
        "another-s-heartbeats" => &["had 1000 heartbeats before the wait, and has 1000 after it"],
        "no-run-waits" => &["goes on, and got it: false", "run A came to its end: false"],
        // (with one thread nobody else does an item, and it's another one's that is lost)
        "lost-in-a-later" if threads == 1 => &["run B goes on, and got it: true"],
        "lost-in-a-later" => &[
            "run A came to its end: false",
            "run B goes on, and got it: false",
        ],
        "promise-of-a-lost-run" => &["run A came to its end: false", "and got: None"],
        // (a run that fetches by `get` what a lost one was at is ended, and told why)
        "get-of-a-lost-run" => &["(`try_get` says so)", "run B came to its end: false"],
        "no-desk" => &["4 done"],
        "deep-stack-of-waits" => &["a chain of 3000 that fetch one another: 2999"],
        "deep-waiter" => &["with 300 KiB left: 1724"],
        "promise-in-a-session" => &["is held 0 times; one that kept a promise 0 times"],
        "borrowed" => &["by the one who waits: 0 of 200"],
        "run-and-end" => &["with 1 threads: done 2, the session is held 0 times"],
        "leaves" => &[
            "0 left it",
            "evaluations begun in a piece: 64 of 64 were left",
        ],
        _ => &[],
    }
}

/// Those that end the process themselves, as what they ask.
const ENDS_ITSELF: &[&str] = &["ends-at-work"];

/// Two threads have to be there at once in these.
const NEEDS_TWO: &[&str] = &[
    "stacks-of-those-that-ended",
    "helper-stops",
    "long-piece-after-a-stop",
    "long-piece-after-a-stop-by-join",
    "owner-stops",
];

/// Those that wait for more than 10 s: they look whether the process lives on when it's watched for a stop (`stop::watch`).
const LONG: &[&str] = &[
    "a-list-that-nobody-has",
    "helper-stops",
    "long-piece-after-a-stop",
    "long-piece-after-a-stop-by-join",
    "overflow-in-desks",
    "overflow-with-a-lock",
    "owner-stops",
    "steps-in-a-piece",
    "steps-in-a-piece-without-a-desk",
];

/// Those that ask Linux something: what a process has by `/proc`, or a limit that Linux alone keeps.
const LINUX_ALONE: &[&str] = &[
    "deep-piece-s-memory",
    "deep-piece-s-memory-in-the-runtime",
    "deep-evaluations",
    "deep-steps-again",
    "no-threads",
    "refused-and-nobody-waits",
    "stacks-of-those-that-ended",
    "threads-refused-and-given",
];

/// In so many rounds a run is lost. (Each leaves the threads behind that were at it, up to two a round, and macOS gives a process a few thousand.)
const LOST: usize = if cfg!(target_os = "macos") { 500 } else { 3000 };

/// The rounds of a case that looks for something rare: `most` of them, or as many as there's time for where all processors have other work, and one at least.
/// (Whoever starts a case gives it 120 s, and says after that that it stands still.)
fn rounds(most: usize) -> impl Iterator<Item = usize> {
    let from = Instant::now();
    (0..most).take_while(move |&round| round == 0 || from.elapsed() < Duration::from_secs(20))
}

/// The names of all cases, by this file's own text.
fn cases() -> Vec<&'static str> {
    let arms = include_str!("desks_apart.rs").split_once("fn case() {");
    let arms = arms.unwrap().1.lines();
    let arms = arms.filter_map(|l| l.strip_prefix("        \"")?.strip_suffix("\" => {"));
    arms.flat_map(|names| names.split("\" | \"")).collect()
}

/// `case` in a process of its own with so many threads: why it isn't right, if it isn't.
fn wrong(case: &str, threads: u32) -> Option<String> {
    let mut c = std::process::Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", "case", "--nocapture", "--test-threads=1"]);
    c.env("DESKS_CASE", case);
    c.env("LEAN_NUM_THREADS", threads.to_string());
    // (Stacks run over in many of them, up to fifteen at once, or hundreds one after the other. With a gigabyte each, as Lean's have, one of these takes 14.5 GiB.)
    let of_lean = if case.starts_with("overflow-") {
        256
    } else {
        8 << 10
    };
    c.env("LEAN_STACK_SIZE_KB", of_lean.to_string());
    let its = format!("desks-apart-{}-{case}-{threads}", std::process::id());
    let out = std::env::temp_dir().join(its);
    let to = std::fs::File::create(&out).unwrap();
    c.stdout(to.try_clone().unwrap()).stderr(to);
    let (mut its, from) = (c.spawn().unwrap(), Instant::now());
    let status = loop {
        if let Some(status) = its.try_wait().unwrap() {
            break Some(status);
        }
        if from.elapsed() > Duration::from_secs(120) {
            tells_where(case, its.id());
            its.kill().unwrap();
            its.wait().unwrap();
            break None;
        }
        sleep(20);
    };
    let said = String::from_utf8_lossy(&std::fs::read(&out).unwrap()).into_owned();
    let _ = std::fs::remove_file(&out);
    let ended = ENDS_ITSELF.contains(&case) || said.contains(&format!("{END}{case}"));
    let why = match status {
        None => "stands still (120 s)".to_string(),
        Some(status) if !status.success() => status.to_string(),
        _ if !ended => "doesn't come to its end".to_string(),
        _ => {
            let lacks = says(case, threads).iter().find(|s| !said.contains(**s));
            format!("doesn't say `{}`", lacks?)
        }
    };
    let last: Vec<&str> = said.lines().filter(|l| !l.is_empty()).collect();
    let last = last[last.len().saturating_sub(12)..].join("\n    ");
    Some(format!(
        "{case}, {threads} threads: {why}. It said:\n    {last}"
    ))
}

/// Says where the threads of the process `pid` are, which stands still in `case`, each place once and how many are there: if this machine has a program that tells it, and that is
/// through in 20 s. (It says so as it's found, so that the list of what's wrong stays the end of all that this test says.)
fn tells_where(case: &str, pid: u32) {
    let id = pid.to_string();
    let out = std::env::temp_dir().join(format!("desks-apart-{id}-stands-still"));
    let line: &[&str] = match cfg!(target_os = "macos") {
        true => &["sample", &id, "1", "-file", out.to_str().unwrap()],
        false => &["eu-stack", "-p", &id],
    };
    let mut c = std::process::Command::new(line[0]);
    c.args(&line[1..]).env_remove("DEBUGINFOD_URLS");
    if !cfg!(target_os = "macos") {
        c.stdout(std::fs::File::create(&out).unwrap());
    }
    let Ok(mut its) = c.spawn() else {
        return eprintln!(
            "{case} stands still, and no {} is here to say where",
            line[0]
        );
    };
    let from = Instant::now();
    while its.try_wait().unwrap().is_none() && from.elapsed() < Duration::from_secs(20) {
        sleep(20);
    }
    let _ = its.kill();
    let _ = its.wait();
    let said = std::fs::read(&out).unwrap_or_default();
    let _ = std::fs::remove_file(&out);
    let said = String::from_utf8_lossy(&said).into_owned();
    // (`eu-stack` has a line `TID <number>:` for each thread, and its frames below that)
    let mut all: Vec<(&str, usize)> = vec![];
    for thread in said.split("TID ").skip(1) {
        let place = thread.split_once('\n').map_or("", |(_, place)| place);
        match all.iter_mut().find(|(there, _)| *there == place) {
            Some((_, n)) => *n += 1,
            None => all.push((place, 1)),
        }
    }
    let each = all
        .iter()
        .map(|(place, n)| format!("{n} thread(s):\n{place}"));
    let all: String = if all.is_empty() {
        said.clone()
    } else {
        each.collect()
    };
    eprintln!("{case} stands still here:\n{all}");
}

/// `DESKS_THREADS`: the one number of threads that every case gets then, on a machine that does nothing else (`cargo xtask release orders`).
fn told_threads() -> Option<u32> {
    let n = std::env::var("DESKS_THREADS").ok()?;
    Some(n.parse().expect("DESKS_THREADS"))
}

#[test]
fn each_case_says_what_it_has_to() {
    let cases = cases();
    let lists = [ENDS_ITSELF, NEEDS_TWO, LONG, LINUX_ALONE].concat();
    assert!(lists.iter().all(|n| cases.contains(n)));
    let told = told_threads();
    let sizes = told.map_or(vec![1, 3, 16], |n| vec![n]);
    let sizes = |case| sizes.iter().map(move |n| (case, *n));
    let is_here = |case: &&str| cfg!(target_os = "linux") || !LINUX_ALONE.contains(case);
    let can = |&(case, n): &(&str, u32)| n > 1 || !NEEDS_TWO.contains(&case);
    let all = cases
        .into_iter()
        .filter(is_here)
        .flat_map(sizes)
        .filter(can);
    let (long, short): (Vec<_>, Vec<_>) = all.partition(|(case, _)| LONG.contains(case));
    let wrongs = Mutex::new(Vec::new());
    let asks = |all: &[(&str, u32)], at_once: usize| {
        let next = AtomicUsize::new(0);
        slean_base::sync::scope(|s| {
            for _ in 0..at_once {
                s.spawn(|| {
                    while let Some((case, n)) = all.get(next.fetch_add(1, SeqCst)) {
                        let its = wrong(case, *n);
                        wrongs.lock().unwrap().extend(its);
                    }
                });
            }
        });
    };
    // (the first do nothing for most of their time, but six of them have 1,100 threads each, for which macOS may have no room all at once; the others are at work,
    // with up to sixteen threads each)
    let at_once = if cfg!(target_os = "macos") {
        4
    } else {
        long.len()
    };
    asks(&long, at_once);
    let processors = slean_base::concurrency::processors();
    let at_once = match told {
        Some(_) => processors.clamp(2, 24),
        None => (processors / 8).clamp(2, 24),
    };
    asks(&short, at_once);
    let wrongs = wrongs.into_inner().unwrap();
    let (n, of) = (wrongs.len(), long.len() + short.len());
    assert!(n == 0, "{n} of {of}:\n{}", wrongs.join("\n"));
}

#[test]
fn case() {
    let Ok(case) = std::env::var("DESKS_CASE") else {
        return;
    };
    // (One that's wrong ends by a signal: no image of its memory, for which it would stay until the system has written it. A limit of 1 says so also where a program
    // takes the image.)
    let none = libc::rlimit {
        rlim_cur: 1,
        rlim_max: 1,
    };
    // SAFETY: a limit of this process's own.
    unsafe { libc::setrlimit(libc::RLIMIT_CORE, &none) };
    match case.as_str() {
        // a helper's stack runs over in one session: what becomes of the process, which has others?
        "helper-stops" => {
            start();
            let r = run_apart(&Session::new(), || {
                let (me, both_there) = (here(), Barrier::new(2));
                each(2, |_| {
                    both_there.wait();
                    if here() != me {
                        overflow();
                    }
                });
            });
            println!("the session ended: {:?}", r.unwrap().is_err());
            alive(16);
        }
        // one session was stopped for a reason of its own; another one has a long piece
        "long-piece-after-a-stop" | "long-piece-after-a-stop-by-join" => {
            start();
            let r = run_apart(&Session::new(), overflow);
            println!("the first session ended: {:?}", r.unwrap().is_err());
            let there = Barrier::new(2);
            let long = || {
                there.wait();
                sleep(16_000)
            };
            let short = || _ = there.wait();
            if case.ends_with("join") {
                each(2, |i| if i == 0 { long() } else { short() });
            } else {
                both(short, long);
            }
            println!("the long piece is done");
        }
        // a run of a few threads shares out tiny pieces, again and again: does it go on?
        "tiny-in-a-small-run" => {
            in_a_run(3);
            let (from, mut n) = (Instant::now(), 0_u64);
            while from.elapsed() < Duration::from_secs(5) {
                each(3, std::hint::black_box);
                n += 1;
            }
            println!("{n} rounds");
            assert!(n > 10_000);
        }
        // a session of one thread hands in something, and runs another session in the middle of itself that waits for it
        "a-run-inside-of-a-small-one" => {
            in_a_run(1);
            let outer = later(Kind::default(), || 7);
            let before = desks::in_run(Some(desks::Run::new(|| None)));
            println!("{:?}", outer.try_get());
            desks::in_run(before);
        }
        // the same by sessions
        "a-session-inside-of-a-small-one" => {
            start();
            let (a, b) = (Session::new(), Session::new());
            desks_run(&a).keep_to(1);
            let r = a.run(|| {
                let outer = later(Kind::default(), || 7);
                b.run(|| outer.try_get()).unwrap()
            });
            println!("{r:?}");
        }
        // the same steps in the middle of a piece that isn't urgent: a helper that's wanted elsewhere leaves the list, which lies on nobody's desk
        "steps-in-a-piece-without-a-desk" | "steps-in-a-piece" => {
            let no_desk = case.ends_with("desk");
            let all: Vec<_> = (0..if no_desk { 1100 } else { 0 })
                .map(|_| {
                    std::thread::spawn(|| {
                        both(|| (), || ());
                        std::thread::park();
                    })
                })
                .collect();
            sleep(if no_desk { 3000 } else { 0 });
            let urgent = std::thread::spawn(|| {
                let from = Instant::now();
                for _ in 0..8000 {
                    drop(later(Kind::ranked(1000), move || nap(from, 1)));
                    nap(from, 1);
                }
            });
            let done = Arc::new(AtomicUsize::new(0));
            for round in 0..40 {
                let d = done.clone();
                let one = later(Kind::ranked(1), move || {
                    let needs = |i: usize| (i >= 1).then(|| (i - 1) / 2);
                    let f = |_: &mut (), i: usize| {
                        sleep(if i % 2 == 0 { 3 } else { 1 });
                        d.fetch_add(1, SeqCst);
                    };
                    desks::steps(Kind::ranked(1), 100, needs, || (), f);
                });
                while !one.is_over() {
                    // (with one thread nobody else can begin it: `rests` says that this one waits)
                    rests(|| sleep(1));
                }
                println!("round {round}: {done:?}");
            }
            drop((all, urgent));
        }
        // one with a large stack is exempt from the gate, and waits for a piece that isn't, under a closed gate
        "exempt-deep-waiter" => {
            use slean_base::fsgate::{close, exempt, wait};
            let dir = std::env::temp_dir().join("desks-exempt-deep");
            std::fs::create_dir_all(&dir).unwrap();
            let gate = close(vec![dir.clone()]);
            let file = dir.join("M.olean");
            let x = later(Kind::default(), move || wait(&file));
            let seen = Arc::new(AtomicBool::new(false));
            let s2 = seen.clone();
            let wide = std::thread::Builder::new().stack_size(64 << 20);
            let t = wide.spawn(move || {
                exempt(|| x.get());
                s2.store(true, SeqCst);
            });
            sleep(1000);
            println!("read under a closed gate: {seen:?}");
            assert!(!seen.load(SeqCst));
            drop(gate);
            t.unwrap().join().unwrap();
        }
        // a long chain of things that come one after the other, behind one that nobody says; and the run is lost
        "chain-in-a-lost-run" => {
            start();
            let long: usize = std::env::var("DESKS_LONG").map_or(200_000, |n| n.parse().unwrap());
            let r = run_apart(&Session::new(), move || {
                let (says, first) = promised::<()>();
                let mut last = after(&[&first], Kind::default(), || ());
                for _ in 0..long {
                    last = after(&[&last], Kind::default(), || ());
                }
                std::mem::forget((says, first, last));
                overflow();
            });
            println!("the session ended: {:?}", r.unwrap().is_err());
            sleep(3000);
            println!("the process goes on");
        }
        // the same chain, where somebody drops the word that all wait for, in a run that goes on
        "chain-behind-a-dropped-word" => {
            let long: usize = std::env::var("DESKS_LONG").map_or(200_000, |n| n.parse().unwrap());
            let (says, first) = promised::<()>();
            let mut last = after(&[&first], Kind::default(), || ());
            for _ in 0..long {
                last = after(&[&last], Kind::default(), || ());
            }
            drop(says);
            println!("the last one ended well: {}", last.is_done());
        }
        // steps that need a deep stack, handed in again and again by one with a small one: does a round stay as fast, and the memory as it is?
        "deep-steps-again" => {
            let rss = || {
                let s = std::fs::read_to_string("/proc/self/statm").unwrap();
                s.split(' ').nth(1).unwrap().parse::<u64>().unwrap() * page() / (1 << 20)
            };
            let mut parts = Vec::new();
            for _ in 0..6 {
                // (by processor time: how long it takes by the clock is up to what else runs)
                let from = cpu();
                for _ in 0..4000 {
                    desks::steps(
                        Kind::deep(64 << 20),
                        3,
                        |_| None,
                        || (),
                        |(), i| _ = std::hint::black_box(i),
                    );
                }
                parts.push((cpu() - from, rss()));
            }
            println!("each 4000 rounds, in s, and what's held after them, MiB: {parts:.3?}");
            let (first, last) = (parts[1], parts[5]);
            assert!(last.0 < 10.0 * first.0 + 0.5);
            assert!(last.1 < first.1 + 64);
        }
        // a thread that waits for something outside of the process fetches something that was begun early
        "outside-fetches" => {
            let t = desks::outside("outside", "a trial", || later(Kind::default(), || 7).get())
                .unwrap();
            println!("{}", rests(|| t.join().unwrap()));
        }
        // pieces that need a deep stack and much memory, of which there's none, handed in by one with a small stack
        "deep-and-no-memory" => {
            let kind = Kind::until_the_purse_holds(1 << 60).with_stack(64 << 20);
            let r = each_of(kind, 3, || (), |(), i| i);
            println!("{r:?}");
        }
        // two sessions side by side: one hands in work while every free of a region waits for it, and whoever comes to help may have something of the other one's, which frees one as it goes,
        // and runs something of a third one's, which leaves something there as well
        "kept-of-another-session" => {
            start();
            thread_local! { static KEEPS: Cell<u32> = const { Cell::new(0) }; }
            static THIRD: std::sync::LazyLock<Arc<Session>> =
                std::sync::LazyLock::new(Session::new);
            slean_rt_core::session::on_session_switch(vec![|| {
                let kept = KEEPS.replace(0);
                if kept > 1 {
                    let _ = THIRD.run(|| KEEPS.set(kept - 1));
                }
                if kept > 0 {
                    slean_base::regions::count_freed();
                }
            }]);
            let item = |i: usize| (0..200).fold(i, |x, i| std::hint::black_box(x ^ i));
            let ends = Arc::new(AtomicBool::new(false));
            let over = ends.clone();
            let other = std::thread::spawn(move || {
                let _ = Session::new().run(|| {
                    while !over.load(SeqCst) {
                        each(64, |i| (item(i), KEEPS.set(2)));
                    }
                });
            });
            let mut last = 0;
            let _ = Session::new().run(|| {
                for round in rounds(3000) {
                    last = round;
                    slean_base::regions::reading(|| each(64, item));
                    // (its maker is through at once, and sleeps while the other one is still on his way into the session)
                    (0..10).for_each(|_| _ = slean_base::regions::reading(|| each(2, item)));
                }
            });
            ends.store(true, SeqCst);
            rests(|| other.join().unwrap());
            println!("{} rounds beside another session", last + 1);
        }
        // threads of the desks have ended whose stacks ended where one of Lean's does: the C library keeps those for later ones, which have all of them
        "stacks-of-those-that-ended" => {
            /// Goes down to `low`. (By addresses: how much a frame takes goes by how this is compiled.)
            fn goes_down_to(low: usize) -> usize {
                let frame = std::hint::black_box([1u8; 4096]);
                if slean_base::stack::here() < low {
                    return 0;
                }
                goes_down_to(low) + usize::from(std::hint::black_box(&frame)[7])
            }
            let used = std::fs::read_to_string("/proc/self/statm").unwrap();
            let used = used.split(' ').next().unwrap().parse::<u64>().unwrap() * page();
            // (so much for each of them)
            const SIZE: u64 = 16 << 20;
            let limit = libc::rlimit {
                rlim_cur: used + 2 * u64::from(threads()) * SIZE + (64 << 20),
                rlim_max: libc::RLIM_INFINITY,
            };
            // SAFETY: a limit of this process's own.
            unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) };
            slean_base::stack::leans_is((1 << 20) + slean_base::stack::MARGIN);
            let left = each(100, |_| {
                sleep(5);
                slean_base::stack::left()
            });
            // (this one has its own)
            assert!(
                left.iter().filter(|n| **n < 2 << 20).count() > 20,
                "{left:?}"
            );
            sleep(100);
            desks::all_that_sleep_end();
            for _ in 0..threads() {
                let thread = std::thread::Builder::new().stack_size(12 << 20);
                let uses = || goes_down_to(slean_base::stack::here() - (10 << 20));
                let its = thread.spawn(uses).unwrap();
                assert!(its.join().unwrap() > 0);
            }
            println!("a later one had all of its stack");
        }
        // the system refuses threads for a while, and gives them again: everybody who waits gets on, whoever comes and goes meanwhile
        "threads-refused-and-given" => {
            start();
            // (by how many of them its user may have: with a limit on addresses one that has just begun may find no memory for what the C library
            // notes of it, and that ends the process)
            let mut may_have = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            // SAFETY: writes to the variable.
            assert_eq!(
                unsafe { libc::getrlimit(libc::RLIMIT_NPROC, &mut may_have) },
                0
            );
            let limit = move |n: u64| {
                let limit = libc::rlimit {
                    rlim_cur: n,
                    ..may_have
                };
                // SAFETY: a limit of this process's own.
                unsafe { libc::setrlimit(libc::RLIMIT_NPROC, &limit) }
            };
            limit(1);
            let is_refused = std::thread::Builder::new().spawn(|| ()).is_err();
            limit(may_have.rlim_cur);
            assert!(is_refused, "no limit holds for this user (root?)");
            let stop = Arc::new(AtomicBool::new(false));
            let s = stop.clone();
            let changes = std::thread::spawn(move || {
                while !s.load(SeqCst) {
                    limit(1);
                    sleep(1);
                    limit(may_have.rlim_cur);
                    sleep(1);
                }
                limit(may_have.rlim_cur);
            });
            let (mut done, mut refused) = (0, 0);
            let from = Instant::now();
            while from.elapsed() < Duration::from_secs(20) {
                let l = later(Kind::default(), || 1);
                let k = each(4, |i| i)[3];
                assert_eq!((l.get(), k), (1, 3));
                match later(Kind::default().apart(), || 7).try_get() {
                    Some(7) => done += 1,
                    _ => refused += 1,
                }
            }
            stop.store(true, SeqCst);
            changes.join().unwrap();
            println!("{done} runs done, {refused} refused");
            let l = later(Kind::default().apart(), || 7);
            assert_eq!(l.try_get(), Some(7));
        }
        // the system refuses every thread as something is handed in that nobody waits for: it's done once there are threads again
        "refused-and-nobody-waits" => {
            start();
            let limit = |n: u64| {
                let limit = libc::rlimit {
                    rlim_cur: n,
                    rlim_max: libc::RLIM_INFINITY,
                };
                // SAFETY: a limit of this process's own.
                unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) }
            };
            let used = std::fs::read_to_string("/proc/self/statm").unwrap();
            let used = used.split(' ').next().unwrap().parse::<u64>().unwrap() * page();
            let done = Arc::new(AtomicUsize::new(0));
            let hands_in = || {
                let d = done.clone();
                drop(later(Kind::default().apart(), move || {
                    _ = d.fetch_add(1, SeqCst)
                }));
            };
            limit(used + (1 << 20));
            desks::rests(|| {
                hands_in();
                sleep(100);
            });
            // (one that's waited for is told so all the same)
            let told = later(Kind::default().apart(), || 7).try_get();
            println!("refused: {}, done meanwhile: {done:?}", told.is_none());
            limit(libc::RLIM_INFINITY);
            hands_in();
            desks::rests(|| sleep(300));
            println!("done of the two that nobody waited for: {done:?}");
            assert_eq!((told, done.load(SeqCst)), (None, 2));
        }
        // a thread is stopped as it comes, in a run and before it has begun an item: do others still get woken after that?
        "lost-as-it-comes" => {
            start();
            static STOPS: AtomicBool = AtomicBool::new(true);
            // (what a mark does runs in the piece's run, right before its first item)
            desks::carries(|| {
                Some(Arc::new(|f: &mut dyn FnMut()| {
                    if slean_rt_core::session::bound() && STOPS.swap(false, SeqCst) {
                        overflow();
                    }
                    f();
                }))
            });
            let r = run_apart(&Session::new(), || {
                let l = later(Kind::default(), || 1);
                desks::rests(|| sleep(300));
                l.get()
            });
            println!("the session ended: {:?}", r.unwrap().is_err());
            // (until somebody has looked after the one that's lost)
            sleep(2500);
            let all = threads() as usize;
            let there = AtomicUsize::new(0);
            let from = Instant::now();
            each(all, |_| {
                there.fetch_add(1, SeqCst);
                while there.load(SeqCst) < all {
                    assert!(
                        from.elapsed() < Duration::from_secs(100),
                        "{there:?} of {all}"
                    );
                    std::thread::yield_now();
                }
            });
            println!("{all} at once");
        }
        // a whole run, on threads that have what Lean was told to give its own
        "a-run-with-less-stack" => {
            start();
            let done = AtomicUsize::new(0);
            for _ in 0..20 {
                let l = later(Kind::default().apart(), || 7);
                match l.try_get() {
                    Some(7) => _ = done.fetch_add(1, SeqCst),
                    other => println!("no run: {other:?}"),
                }
            }
            println!("{done:?} of 20 runs were done");
            assert_eq!(done.load(SeqCst), 20);
        }
        // as many items as there are places, each of which waits until all have begun: that's so only if whoever is free is told of each
        "as-many-as-places" => {
            let all = threads() as usize;
            // (beside other work a round takes until each of these threads had its turn)
            let mut last = 0;
            for round in rounds(3000) {
                last = round;
                let there = AtomicUsize::new(0);
                let from = Instant::now();
                each(all, |_| {
                    there.fetch_add(1, SeqCst);
                    while there.load(SeqCst) < all {
                        assert!(
                            from.elapsed() < Duration::from_secs(60),
                            "round {round}: {there:?} of {all}"
                        );
                        std::thread::yield_now();
                    }
                });
            }
            println!("{} rounds, {all} at once in each", last + 1);
        }
        // the same where there are more threads than desks: a `later` that a thread without a desk is at as it's lost (an overflow of its own, or its run's
        // end while it waits for steps that others have)
        "lost-without-a-desk" | "lost-without-a-desk-with-a-list" => {
            start();
            let holds = Arc::new(AtomicBool::new(true));
            for _ in 0..threads() {
                let h = holds.clone();
                std::thread::spawn(move || {
                    desks::occupies(|| {
                        while h.load(SeqCst) {
                            sleep(5);
                        }
                    });
                });
            }
            sleep(300);
            // (all desks have an owner, and no thread of the desks was started so far)
            let there = Arc::new(AtomicUsize::new(0));
            for _ in 0..1100 {
                let t = there.clone();
                std::thread::spawn(move || {
                    both(|| (), || ());
                    t.fetch_add(1, SeqCst);
                    std::thread::park();
                });
            }
            while there.load(SeqCst) < 1100 {
                sleep(5);
            }
            holds.store(false, SeqCst);
            let is_list = case == "lost-without-a-desk-with-a-list";
            let of_a = Arc::new(Mutex::new(None));
            let to = of_a.clone();
            let done = Arc::new(AtomicUsize::new(0));
            let (d1, d2) = (done.clone(), done.clone());
            std::thread::spawn(move || {
                let _ = run_apart(&Session::new(), move || {
                    let l = later(Kind::ranked(5), move || {
                        let f = |_: &mut (), _: usize| {
                            d1.fetch_add(1, SeqCst);
                            sleep(1);
                        };
                        if is_list {
                            let needs = |i: usize| (i > 0).then(|| i - 1);
                            desks::steps(Kind::deep(4 << 30), 100_000, needs, || (), f);
                        } else {
                            d1.fetch_add(50, SeqCst);
                            sleep(100);
                            slean_base::panic::abort();
                        }
                    });
                    *to.lock().unwrap() = Some(l);
                    while d2.load(SeqCst) < 50 {
                        rests(|| sleep(1));
                    }
                    if is_list {
                        slean_base::panic::abort();
                    }
                    sleep(3000);
                });
            });
            let x = loop {
                if let Some(x) = of_a.lock().unwrap().take() {
                    break x;
                }
                rests(|| sleep(1));
            };
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let _ = tell.send(x.try_get().is_some());
            });
            let got = rests(|| told.recv_timeout(Duration::from_secs(20)));
            let n = done.load(SeqCst);
            println!("the other run got: {got:?}, after {n} steps");
            assert_eq!(got, Ok(false));
        }
        // a run is lost while the steps that one of its laters shares out are at others, since the one who made them has too little stack for them: who
        // waits for that later in another run is told
        "lost-with-a-list" | "lost-with-a-range" => {
            start();
            let is_list = case == "lost-with-a-list";
            let of_a = Arc::new(Mutex::new(None));
            let to = of_a.clone();
            // (how many steps were begun by then: the run is lost with most of them left)
            let done = Arc::new(AtomicUsize::new(0));
            let (d1, d2) = (done.clone(), done.clone());
            std::thread::spawn(move || {
                let _ = run_apart(&Session::new(), move || {
                    let l = later(Kind::ranked(5), move || {
                        // (all of a thread's stack: whoever is in the middle of something hasn't got that)
                        let kind = Kind::deep(4 << 30);
                        let f = |_: &mut (), _: usize| {
                            d1.fetch_add(1, SeqCst);
                            sleep(1);
                        };
                        if is_list {
                            let needs = |i: usize| (i > 0).then(|| i - 1);
                            desks::steps(kind, 100_000, needs, || (), f);
                        } else {
                            each_of(kind, 100_000, || (), f);
                        }
                    });
                    *to.lock().unwrap() = Some(l);
                    while d2.load(SeqCst) < 50 {
                        rests(|| sleep(1));
                    }
                    slean_base::panic::abort();
                });
            });
            let x = loop {
                if let Some(x) = of_a.lock().unwrap().take() {
                    break x;
                }
                rests(|| sleep(1));
            };
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let _ = tell.send(x.try_get().is_some());
            });
            let got = rests(|| told.recv_timeout(Duration::from_secs(20)));
            let n = done.load(SeqCst);
            println!("the other run got: {got:?}, after {n} steps");
            assert_eq!(got, Ok(false));
        }
        // steps made in a piece on a thread that has no desk: a helper that's wanted elsewhere leaves the list, which nobody has then
        "a-list-that-nobody-has" => {
            let holds = Arc::new(AtomicBool::new(true));
            for _ in 0..threads() {
                let h = holds.clone();
                std::thread::spawn(move || {
                    desks::occupies(|| {
                        while h.load(SeqCst) {
                            sleep(5);
                        }
                    });
                });
            }
            sleep(300);
            // (all desks have an owner, and no thread of the desks was started so far)
            let there = Arc::new(AtomicUsize::new(0));
            for _ in 0..1100 {
                let t = there.clone();
                std::thread::spawn(move || {
                    both(|| (), || ());
                    t.fetch_add(1, SeqCst);
                    std::thread::park();
                });
            }
            while there.load(SeqCst) < 1100 {
                sleep(5);
            }
            let urgent = std::thread::spawn(|| {
                let from = Instant::now();
                for _ in 0..8000 {
                    drop(later(Kind::ranked(1000), move || nap(from, 1)));
                    nap(from, 1);
                }
            });
            holds.store(false, SeqCst);
            let done = Arc::new(AtomicUsize::new(0));
            for round in 0..40 {
                let d = done.clone();
                let one = later(Kind::ranked(1), move || {
                    let needs = |i: usize| (i >= 1).then(|| (i - 1) / 2);
                    let f = |_: &mut (), i: usize| {
                        sleep(if i % 2 == 0 { 3 } else { 1 });
                        d.fetch_add(1, SeqCst);
                    };
                    desks::steps(Kind::ranked(1), 100, needs, || (), f);
                });
                while !one.is_over() {
                    // (with one thread nobody else can begin it: `rests` says that this one waits)
                    rests(|| sleep(1));
                }
                println!("round {round}: {done:?}");
            }
            drop(urgent);
        }
        // a run of one thread on a thread that isn't at work for the desks: it waits for something that it handed in
        "a-small-run-outside" => {
            let r = desks::outside("outside", "a trial", || {
                in_a_run(1);
                let said = Arc::new(AtomicBool::new(false));
                let says = said.clone();
                drop(later(Kind::default(), move || says.store(true, SeqCst)));
                rests(|| {
                    while !said.load(SeqCst) {
                        sleep(1)
                    }
                });
                "said"
            });
            println!("{}", rests(|| r.unwrap().join().unwrap()));
        }
        // the same in the middle of a wait
        "a-small-run-in-a-rest" => {
            let r = rests(|| {
                in_a_run(1);
                let said = Arc::new(AtomicBool::new(false));
                let says = said.clone();
                drop(later(Kind::default(), move || says.store(true, SeqCst)));
                rests(|| {
                    while !said.load(SeqCst) {
                        sleep(1)
                    }
                });
                "said"
            });
            println!("{r}");
        }
        // steps that need a deep stack, handed in where there's no desk, and something more urgent all the time
        "deep-steps-without-a-desk" => {
            let all: Vec<_> = (0..1100)
                .map(|_| {
                    std::thread::spawn(|| {
                        both(|| (), || ());
                        std::thread::park();
                    })
                })
                .collect();
            sleep(3000);
            let done = AtomicUsize::new(0);
            let urgent = std::thread::spawn(|| {
                for _ in 0..4000 {
                    drop(later(Kind::ranked(u64::MAX - 1), || sleep(1)));
                    sleep(1);
                }
            });
            for round in 0..40 {
                let needs = |i: usize| (i >= 4).then(|| i - 4);
                let f = |_: &mut (), _: usize| {
                    sleep(1);
                    done.fetch_add(1, SeqCst);
                };
                desks::steps(Kind::deep(64 << 20).with_rank(1), 100, needs, || (), f);
                println!("round {round}: {done:?}");
            }
            drop((all, urgent));
        }
        // steps that are handed in where there's no desk, and something more urgent all the time
        "steps-without-a-desk" => {
            let all: Vec<_> = (0..1100)
                .map(|_| {
                    std::thread::spawn(|| {
                        both(|| (), || ());
                        std::thread::park();
                    })
                })
                .collect();
            sleep(3000);
            let done = AtomicUsize::new(0);
            let urgent = std::thread::spawn(|| {
                for _ in 0..4000 {
                    drop(later(Kind::ranked(u64::MAX - 1), || sleep(1)));
                    sleep(1);
                }
            });
            for round in 0..40 {
                let needs = |i: usize| (i >= 4).then(|| i - 4);
                let f = |_: &mut (), _: usize| {
                    sleep(1);
                    done.fetch_add(1, SeqCst);
                };
                desks::steps(Kind::ranked(1), 100, needs, || (), f);
                println!("round {round}: {done:?}");
            }
            drop((all, urgent));
        }
        // one waits in the middle of run 200 for a thing of run 100 that others are at
        "another-run" => {
            let (on, items) = (Arc::new(Mutex::new(Vec::new())), 400);
            let begun = Arc::new(AtomicBool::new(false));
            let (on2, begun2) = (on.clone(), begun.clone());
            let of_100 = std::thread::spawn(move || {
                in_a_run(0);
                later(Kind::default(), move || {
                    begun2.store(true, SeqCst);
                    each(items, |_| {
                        on2.lock().unwrap().push((here(), 100));
                        sleep(5);
                    });
                })
            });
            let it: Later<()> = of_100.join().unwrap();
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let me = std::thread::spawn(move || {
                in_a_run(0);
                it.get();
                here()
            });
            let me = me.join().unwrap();
            let on = on.lock().unwrap();
            let by_it = on.iter().filter(|(t, _)| *t == me).count();
            println!(
                "of {} items of run 100, {by_it} were done by the thread that waits in the middle of run 200",
                on.len()
            );
            assert_eq!((on.len(), by_it), (items, 0));
        }
        // what do those do that have nothing to do, where there isn't room for more at it?
        "no-memory" | "enough-memory" => {
            let kind =
                Kind::until_the_purse_holds(if case == "no-memory" { u64::MAX / 2 } else { 0 });
            // (some threads of the desks are there)
            each(200, |_| sleep(5));
            sleep(200);
            let (c, t) = (cpu(), Instant::now());
            each_of(kind, 40, || (), |(), _| sleep(50));
            let (t, c) = (t.elapsed().as_secs_f64(), cpu() - c);
            println!("{t:.2} s by the clock, {c:.2} s of processor time");
            // (one thread alone, where there's no room for another. And nobody spins meanwhile)
            assert!(
                t >= if case == "no-memory" {
                    2.0
                } else {
                    2.0 / f64::from(threads())
                }
            );
            assert!(c < 0.5);
        }
        // a piece of high rank that can't begin, as its run has no room: what of the others?
        "no-room" | "room" => {
            each(200, |_| sleep(5));
            sleep(200);
            let holds = Arc::new(AtomicBool::new(case == "no-room"));
            let held = holds.clone();
            let run = std::thread::spawn(move || {
                in_a_run(1);
                each(2, |i| {
                    if i == 0 && held.load(SeqCst) {
                        drop(later(Kind::ranked(9), || ()));
                    }
                    while held.load(SeqCst) {
                        sleep(5);
                    }
                });
            });
            sleep(100);
            let (c, t) = (cpu(), Instant::now());
            let item = |_| {
                let from = Instant::now();
                sleep(10);
                (here(), from.elapsed().as_secs_f64())
            };
            let all = later(Kind::ranked(1), move || each(320, item)).get();
            let (t, c) = (t.elapsed().as_secs_f64(), cpu() - c);
            // (how long one takes is the system's: on a virtual Mac both cases took 1.1 s once, at the same time, and nothing said which of the two it was)
            let slept: f64 = all.iter().map(|(_, took)| took).sum();
            let at_them = all
                .iter()
                .map(|(who, _)| *who)
                .collect::<HashSet<_>>()
                .len();
            println!(
                "320 items of 10 ms of another run: {t:.2} s by the clock, {c:.2} s of processor time; {at_them} threads were at them, for {slept:.2} s"
            );
            holds.store(false, SeqCst);
            run.join().unwrap();
            // (all threads were at them, and nobody spun)
            assert!(t < 2.0 * slept / f64::from(threads()) + 0.5 && c < 0.5);
        }
        // a run of one thread: `later` in an item of `each`, that nobody fetches
        "one-thread" | "two-threads" => {
            in_a_run(if case == "one-thread" { 1 } else { 3 });
            let (says, said) = promised::<u32>();
            each(2, |i| {
                if i == 0 {
                    let says = says.clone();
                    drop(later(Kind::default(), move || says.is(5)));
                }
            });
            println!("waits for what it says");
            println!("said: {}", said.get());
        }
        // the system gives no more threads, and one with a small stack has pieces for a deep one
        "no-threads" => {
            let small = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
                let all = std::fs::read_to_string("/proc/self/statm").unwrap();
                let used = all.split(' ').next().unwrap().parse::<u64>().unwrap() * page();
                let limit = libc::rlimit {
                    rlim_cur: used + (1 << 20),
                    rlim_max: libc::RLIM_INFINITY,
                };
                // SAFETY: a limit of this process's own.
                unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) };
                let is_refused = std::thread::Builder::new().spawn(|| ()).is_err();
                println!("refused from now on: {is_refused}");
                let kind = Kind::deep(1 << 30);
                println!("done: {}", each_of(kind, 2, || (), |(), i| i).len());
            });
            small.unwrap().join().unwrap();
        }
        // errors that leave an evaluation, in pieces
        "leaves" => {
            let (yes, no) = (AtomicUsize::new(0), AtomicUsize::new(0));
            let says = |left: bool| {
                let of = if left { &yes } else { &no };
                of.fetch_add(1, SeqCst);
            };
            let r = evaluate(|| {
                each(64, |_| {
                    sleep(1);
                    says(leave())
                });
                both(|| says(leave()), || says(leave()));
                later(Kind::default(), || leave()).get()
            });
            println!(
                "in pieces of an evaluation: {yes:?} left it, {no:?} were told no; it gave {r:?}"
            );
            let inside = each(64, |_| {
                evaluate(|| {
                    assert!(leave());
                })
                .is_none()
            });
            println!(
                "evaluations begun in a piece: {} of 64 were left",
                inside.iter().filter(|x| **x).count()
            );
        }
        // the owner's stack runs over while others are at what it lent
        "owner-stops" => {
            start();
            static CALLS: AtomicU64 = AtomicU64::new(0);
            static WRONG: AtomicU64 = AtomicU64::new(0);
            static STOPPED: AtomicBool = AtomicBool::new(false);
            static AFTER: AtomicU64 = AtomicU64::new(0);
            #[inline(never)]
            fn far_down(left: u64, f: &mut dyn FnMut()) {
                let mut a = [left; 1 << 13];
                std::hint::black_box(&mut a);
                if left == 0 {
                    f()
                } else {
                    far_down(left - 1, f)
                }
                std::hint::black_box(&a);
            }
            let r = run_apart(&Session::new(), || {
                far_down(1024, &mut || {
                    let lent = [7u64; 4096];
                    let me = here();
                    each(100_000, |i| {
                        if here() == me {
                            while CALLS.load(SeqCst) < 100 {
                                std::thread::yield_now();
                            }
                            overflow();
                        }
                        let after = STOPPED.load(SeqCst);
                        WRONG.fetch_add(
                            u64::from(lent.iter().any(|x| std::hint::black_box(*x) != 7)),
                            SeqCst,
                        );
                        CALLS.fetch_add(1, SeqCst);
                        AFTER.fetch_add(u64::from(after), SeqCst);
                        i
                    });
                })
            });
            println!("the session ended: {:?}", r.unwrap().is_err());
            STOPPED.store(true, SeqCst);
            sleep(500);
            println!("{CALLS:?} calls, {AFTER:?} of them begun after the stop, {WRONG:?} wrong");
            alive(13);
        }
        // many that wait in the queue
        "queue" => {
            for n in [1000, 10_000, 40_000] {
                let t = Instant::now();
                let all: Vec<_> = (0..n)
                    .map(|i| later(Kind::ranked(i % 7), move || i))
                    .collect();
                let made = t.elapsed();
                let sum: u64 = all.into_iter().map(Later::get).sum();
                println!(
                    "{n} laters of nothing: made in {made:?}, fetched after {:?} ({sum})",
                    t.elapsed()
                );
            }
            let t = Instant::now();
            let done = Arc::new(AtomicU64::new(0));
            let mut last = later(Kind::default(), || ());
            for _ in 0..100_000 {
                let done = done.clone();
                last = after(&[&last], Kind::default(), move || {
                    done.fetch_add(1, SeqCst);
                });
            }
            last.get();
            println!("a chain of 100000: {done:?} after {:?}", t.elapsed());
        }
        // one of a high rank waits for one of a lower, whose helper leaves for what's in between
        "ranks" => {
            let from = Instant::now();
            let (begun, said) = (Arc::new(AtomicBool::new(false)), Arc::new(Barrier::new(2)));
            let b = begun.clone();
            let low = later(Kind::ranked(1), move || {
                each(40, |_| {
                    b.store(true, SeqCst);
                    sleep(20);
                })
                .len()
            });
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let _ = said;
            let most = std::env::var("LEAN_NUM_THREADS").map_or(160, |n| n.parse().unwrap());
            let middle: Vec<_> = (0..most * 20)
                .map(|_| later(Kind::ranked(5), || sleep(50)))
                .collect();
            let high = later(Kind::ranked(9), move || {
                low.get();
                from.elapsed()
            });
            let high = high.get();
            middle.into_iter().for_each(Later::get);
            let all = from.elapsed();
            println!(
                "the high one had what it waits for after {high:?}, and all in between are over after {all:?}"
            );
            assert!(high < all);
        }
        // `rests` around a wait whose end comes from a piece in the queue
        "rests" => {
            let (says, said) = promised::<()>();
            let gate = Arc::new((
                slean_base::sync::Mutex::new(false),
                slean_base::sync::Condvar::new(),
            ));
            let opens = gate.clone();
            let next = after(&[&said], Kind::default(), move || {
                *opens.0.lock().unwrap() = true;
                opens.1.notify_all();
            });
            drop(later(Kind::default(), move || says.is(())));
            rests(|| {
                let mut open = gate.0.lock().unwrap();
                while !*open {
                    open = gate.1.wait(open).unwrap();
                }
            });
            next.get();
            println!("it came");
        }
        // a session ends while a `later` that nobody fetches works for it, and reads the session's copy of a global cell
        "session-ends" => {
            let g = start_with_a_cell();
            let s = Session::new();
            let (saw, stop) = (
                Arc::new(Mutex::new(Vec::new())),
                Arc::new(AtomicBool::new(false)),
            );
            let (saw2, stop2) = (saw.clone(), stop.clone());
            let there = Arc::new(Barrier::new(2));
            let there2 = there.clone();
            let _ = s.run(move || {
                // SAFETY: a live cell, which holds a number.
                unsafe {
                    slean_rt_core::lean::lean_dec(slean_rt_core::lean::lean_st_ref_swap(
                        g as _,
                        slean_rt_core::lean::lean_box(5),
                    ))
                };
                drop(later(Kind::default(), move || {
                    let read = || unsafe {
                        slean_rt_core::lean::lean_unbox(slean_rt_core::lean::lean_st_ref_get(
                            g as _,
                        ))
                    };
                    saw2.lock().unwrap().push(read());
                    there2.wait();
                    while !stop2.load(SeqCst) {
                        sleep(1);
                    }
                    saw2.lock().unwrap().push(read());
                }));
                rests(|| there.wait());
            });
            s.end();
            stop.store(true, SeqCst);
            sleep(200);
            println!(
                "the session's cell holds 5; the piece read, before and after the session's end: {:?}",
                saw.lock().unwrap()
            );
            assert_eq!(*saw.lock().unwrap(), [5, 5]);
        }
        // run A's work overflows its stack on the thread that waits for it in the middle of run B
        "another-s-overflow" => {
            start();
            let begun = Arc::new(AtomicUsize::new(0));
            let of_a = Arc::new(Mutex::new(None));
            let (to, begun2) = (of_a.clone(), begun.clone());
            let a = std::thread::spawn(move || {
                run_apart(&Session::new(), move || {
                    let x = later(Kind::default(), move || {
                        let me = here();
                        let ids = Mutex::new(Vec::new());
                        ids.lock().unwrap().push(me);
                        let from = Instant::now();
                        each(4000, |i| {
                            begun2.fetch_add(1, SeqCst);
                            nap(from, 2);
                            if i > 100 && WAITS_IN_B.with(Cell::get) {
                                overflow();
                            }
                        });
                    });
                    *to.lock().unwrap() = Some(x);
                    sleep(3000);
                })
                .unwrap()
                .is_ok()
            });
            rests(|| {
                while begun.load(SeqCst) == 0 {
                    sleep(1)
                }
            });
            let x = from_there(&of_a);
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let r = run_apart(&Session::new(), move || {
                    WAITS_IN_B.with(|w| w.set(true));
                    x.try_get().is_some()
                });
                let _ = tell.send(match r.unwrap() {
                    Ok(x) => format!("came to its end, and got it: {x}"),
                    Err(_) => "was ended".into(),
                });
            });
            println!(
                "run B {}",
                rests(|| told.recv_timeout(Duration::from_secs(25)))
                    .unwrap_or("hangs, 25 s".into())
            );
            println!("run A came to its end: {}", a.join().unwrap());
        }
        // run B counts heartbeats, and waits in the middle for something of run A
        "another-s-heartbeats" => {
            start();
            let begun = Arc::new(AtomicBool::new(false));
            let b2 = begun.clone();
            let (a, b) = (Session::new(), Session::new());
            let x = a
                .run(move || {
                    later(Kind::default(), move || {
                        b2.store(true, SeqCst);
                        each(3000, |_| sleep(1));
                    })
                })
                .ok()
                .unwrap();
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let n = std::thread::spawn(move || {
                b.run(move || {
                    slean_rt_core::alloc::add_heartbeats(1000);
                    x.get();
                    slean_rt_core::alloc::get_num_heartbeats()
                })
                .ok()
                .unwrap()
            })
            .join()
            .unwrap();
            println!("run B had 1000 heartbeats before the wait, and has {n} after it");
        }
        "heartbeats-of-pieces" => {
            start();
            let mut all = Vec::new();
            for _ in 0..8 {
                let before = slean_rt_core::alloc::get_num_heartbeats();
                each(400, |_| {
                    slean_rt_core::alloc::add_heartbeats(100);
                    std::hint::black_box((0..20_000).fold(1u64, |x, i| x.wrapping_mul(3) ^ i));
                });
                all.push(slean_rt_core::alloc::get_num_heartbeats() - before);
            }
            println!("400 pieces of 100 heartbeats, counted by the caller: {all:?}");
            assert!(all.iter().all(|n| *n == 40_000));
        }
        // one that needs more memory than there is just now, and that nobody else is at
        "much-memory" => {
            let (says, said) = promised::<u32>();
            drop(later(
                Kind::until_the_purse_holds(u64::MAX / 2),
                move || says.is(5),
            ));
            println!("waits");
            println!("said: {}", said.get());
        }
        // small items, while something urgent lies in the queue that can't begin
        "tiny" | "tiny-beside-a-stuck-one" => {
            each(2000, |_| std::hint::black_box(1));
            let holds = Arc::new(AtomicBool::new(case.ends_with("one")));
            let held = holds.clone();
            let run = std::thread::spawn(move || {
                in_a_run(1);
                each(2, |i| {
                    if i == 0 && held.load(SeqCst) {
                        drop(later(Kind::ranked(9), || ()));
                    }
                    while held.load(SeqCst) {
                        sleep(5);
                    }
                });
            });
            sleep(100);
            let item = |i: usize| (0..200).fold(i, |x, i| std::hint::black_box(x ^ i));
            let c = cpu();
            (0..400_000).for_each(|i| _ = item(i));
            let alone = 5.0 * (cpu() - c);
            let (c, t) = (cpu(), Instant::now());
            for _ in 0..5 {
                later(Kind::ranked(1), move || each(400_000, item).len()).get();
            }
            let (t, c) = (t.elapsed().as_secs_f64(), cpu() - c);
            println!("{t:.3} s by the clock, {c:.2} s of processor time, {alone:.2} for the items");
            holds.store(false, SeqCst);
            run.join().unwrap();
            // (an item costs next to nothing besides itself, whatever lies in the queue)
            assert!(c < 2.0 * alone + 1.0);
        }
        // a thread that works for no run (Lake's main thread) waits for something of a run, whose stack runs over there
        "no-run-waits" => {
            start();
            let of_a = Arc::new(Mutex::new(None));
            let to = of_a.clone();
            let a = std::thread::spawn(move || {
                run_apart(&Session::new(), move || {
                    // (nobody else has begun it: all others are busy)
                    let busy: Vec<_> = (0..200)
                        .map(|_| later(Kind::ranked(9), || sleep(1500)))
                        .collect();
                    sleep(100);
                    *to.lock().unwrap() = Some(later(Kind::ranked(1), overflow));
                    sleep(2500);
                    drop(busy);
                })
                .unwrap()
                .is_ok()
            });
            while of_a.lock().unwrap().is_none() {
                sleep(1);
            }
            let x = of_a.lock().unwrap().take().unwrap();
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::Builder::new()
                .stack_size(8 << 20)
                .spawn(move || {
                    let _signals = slean_base::stack::started_with(8 << 20);
                    let x = x.try_get();
                    let _ = tell.send(x.is_some());
                })
                .unwrap();
            println!(
                "whoever waits, in no run, {}",
                told.recv_timeout(Duration::from_secs(20))
                    .map_or("is gone (20 s)".into(), |x| format!(
                        "goes on, and got it: {x}"
                    ))
            );
            println!("run A came to its end: {}", a.join().unwrap());
        }
        // a session that's run inside of a piece waits for something of another run
        "run-in-a-piece" => {
            start();
            let begun = Arc::new(AtomicBool::new(false));
            let b2 = begun.clone();
            let (a, b) = (Session::new(), Session::new());
            let x = Mutex::new(Some(
                a.run(move || {
                    later(Kind::default(), move || {
                        b2.store(true, SeqCst);
                        each(3000, |_| {
                            sleep(1);
                            IN_B.with(Cell::get)
                        })
                        .into_iter()
                        .filter(|x| *x)
                        .count()
                    })
                })
                .ok()
                .unwrap(),
            ));
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let got = each(2, |i| {
                (i == 0).then(|| {
                    b.run(|| {
                        IN_B.with(|x| x.set(true));
                        let n = x.lock().unwrap().take().unwrap().get();
                        IN_B.with(|x| x.set(false));
                        n
                    })
                    .ok()
                    .unwrap()
                })
            });
            println!(
                "run B, begun in a piece of no run, did {} of the 3000 items of run A",
                got[0].unwrap()
            );
            assert_eq!(got[0], Some(0));
        }
        // how many threads a run with `-j 4` has, all in all
        "threads-of-a-run" => {
            start();
            for (what, by_each) in [("each in each", true), ("later", false)] {
                let s = Session::new();
                let (now, most) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
                let (now2, most2) = (now.clone(), most.clone());
                let s2 = s.clone();
                let _ = s.run(move || {
                    desks_run(&s2).keep_to(4);
                    let work = move || {
                        most2.fetch_max(now2.fetch_add(1, SeqCst) + 1, SeqCst);
                        sleep(20);
                        now2.fetch_sub(1, SeqCst);
                    };
                    if by_each {
                        each(8, |_| drop(each(8, |_| work())));
                    } else {
                        let all: Vec<_> = (0..64)
                            .map(|_| {
                                let work = work.clone();
                                later(Kind::default(), work)
                            })
                            .collect();
                        all.into_iter().for_each(Later::get);
                    }
                });
                println!("{what}, in a run with 4 threads: at most {most:?} at once");
                assert!(most.load(SeqCst) <= 4);
            }
        }
        // a thread that's lost has its place back, and what it handed in with `later` is done
        "lost-places" => {
            start();
            let s = Session::new();
            for _ in 0..20 {
                let r = run_apart(&Session::new(), || {
                    each(64, |i| {
                        sleep(1);
                        if i == 20 {
                            overflow();
                        }
                    });
                });
                assert!(r.unwrap().is_err());
            }
            sleep(300);
            let (now, most) = (AtomicUsize::new(0), AtomicUsize::new(0));
            let _ = s.run(|| {
                each(200, |_| {
                    most.fetch_max(now.fetch_add(1, SeqCst) + 1, SeqCst);
                    sleep(20);
                    now.fetch_sub(1, SeqCst);
                })
            });
            println!("after 20 runs whose stack ran over: {most:?} threads at once");
            assert!(most.load(SeqCst) <= threads() as usize);
        }
        // a `later` of run A shares out its work, and one of its items is lost: run B waits for the `later`
        "lost-in-a-later" => {
            start();
            let of_a = Arc::new(Mutex::new(None));
            let to = of_a.clone();
            let begun = Arc::new(AtomicBool::new(false));
            let b2 = begun.clone();
            std::thread::spawn(move || {
                let r = run_apart(&Session::new(), move || {
                    *to.lock().unwrap() = Some(later(Kind::default(), move || {
                        let me = here();
                        b2.store(true, SeqCst);
                        let from = Instant::now();
                        each(4000, |_| {
                            nap(from, 1);
                            if here() != me {
                                sleep(300);
                                overflow();
                            }
                        });
                    }));
                    sleep(5000);
                });
                println!("run A came to its end: {}", r.unwrap().is_ok());
            });
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let x = from_there(&of_a);
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let r = run_apart(&Session::new(), move || x.try_get().is_some());
                let _ = tell.send(match r.unwrap() {
                    Ok(x) => format!("goes on, and got it: {x}"),
                    Err(_) => "was ended".into(),
                });
            });
            println!(
                "run B {}",
                told.recv_timeout(Duration::from_secs(20))
                    .unwrap_or("waits for ever (20 s)".into())
            );
        }
        // run A promised something, and its thread is lost
        "promise-of-a-lost-run" => {
            start();
            let (says, said) = promised::<u32>();
            let a = Session::new();
            says.is_up_to(a.as_a_run());
            let r = run_apart(&a, move || {
                let _says = says;
                overflow();
            });
            println!("run A came to its end: {}", r.unwrap().is_ok());
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::spawn(move || tell.send(said.try_get()));
            println!(
                "whoever waits for it {}",
                told.recv_timeout(Duration::from_secs(20))
                    .map_or("waits for ever (20 s)".into(), |x| format!(
                        "goes on, and got: {x:?}"
                    ))
            );
        }
        // more threads than desks, and one with a small stack that has pieces for a deep one
        "no-desk" => {
            let there = Arc::new(Barrier::new(1101));
            for _ in 0..1100 {
                let there = there.clone();
                std::thread::Builder::new()
                    .stack_size(256 << 10)
                    .spawn(move || {
                        each(2, |_| ());
                        there.wait();
                        sleep(60_000);
                    })
                    .unwrap();
            }
            there.wait();
            let (tell, told) = std::sync::mpsc::channel();
            std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn(move || tell.send(each_of(Kind::deep(1 << 30), 4, || (), |(), i| i).len()))
                .unwrap();
            println!(
                "{}",
                told.recv_timeout(Duration::from_secs(20))
                    .map_or("waits for ever (20 s)".into(), |n| format!("{n} done"))
            );
        }
        // two that wait for one another's `later`, in one run of `-j 1`, begun by one of each other's pieces
        "deep-stack-of-waits" => {
            // each item hands in a `later` and fetches the one before: a chain over many threads
            let n = 3000;
            let all: Vec<Mutex<Option<Later<usize>>>> = (0..n).map(|_| Mutex::new(None)).collect();
            let all = Arc::new(all);
            for i in 0..n {
                let of = all.clone();
                *all[i].lock().unwrap() =
                    Some(later(Kind::ranked((i % 5) as u64), move || match i {
                        0 => 0,
                        _ => {
                            let before = loop {
                                if let Some(b) = of[i - 1].lock().unwrap().take() {
                                    break b;
                                }
                                std::thread::yield_now();
                            };
                            before.get() + 1
                        }
                    }));
            }
            let last = all[n - 1].lock().unwrap().take().unwrap();
            println!("a chain of {n} that fetch one another: {}", last.get());
        }
        // whoever waits far down his stack for a piece that needs an ordinary one's doesn't begin it there
        "deep-waiter" => {
            #[inline(never)]
            fn uses(kib: usize) -> usize {
                let mut a = [1u8; 1 << 10];
                std::hint::black_box(&mut a);
                if kib == 0 {
                    return a.len();
                }
                uses(kib - 1) + usize::from(std::hint::black_box(&a)[7])
            }
            #[inline(never)]
            fn down(to: usize, f: &mut dyn FnMut()) {
                let mut a = [1u8; 1 << 10];
                std::hint::black_box(&mut a);
                if slean_base::stack::left() < to {
                    f()
                } else {
                    down(to, f)
                }
                std::hint::black_box(&a);
            }
            // (all others are busy, so that it's the one who waits)
            let t = std::thread::Builder::new().stack_size(4 << 20).spawn(|| {
                let _signals = slean_base::stack::started_with(4 << 20);
                down(300 << 10, &mut || {
                    let x = later(Kind::default(), || uses(700));
                    println!(
                        "a later that needs 700 KiB, fetched with 300 KiB left: {}",
                        x.get()
                    );
                });
            });
            t.unwrap().join().unwrap();
        }
        // a recursion that hands in work at each level runs over its stack: is a lock of the desks' held then?
        "overflow-in-desks" => {
            start();
            #[inline(never)]
            #[allow(unconditional_recursion)] // (it's what runs over the stack)
            fn deeper<const N: usize>(n: u64) -> u64 {
                let mut a = [n as u8; N];
                std::hint::black_box(&mut a);
                let k = each(2, |i| i as u64)[1] + u64::from(std::hint::black_box(&a)[3]);
                drop(later(Kind::default(), || ()));
                k + deeper::<N>(n + 1)
            }
            let mut n = 0;
            for _ in rounds(12) {
                for f in [
                    deeper::<64>,
                    deeper::<264>,
                    deeper::<520>,
                    deeper::<1032>,
                    deeper::<2056>,
                    deeper::<3080>,
                    deeper::<136>,
                    deeper::<728>,
                ] {
                    let r = run_apart(&Session::new(), move || std::hint::black_box(f(0)));
                    assert!(r.unwrap().is_err());
                    n += 1;
                    println!("{n} runs ended by their stacks, and the process goes on");
                }
            }
            alive(12);
        }
        // many that can't begin
        "queue-of-one-thread" => {
            for n in [1000u64, 4000, 16_000] {
                in_a_run(1);
                let t = Instant::now();
                let all: Vec<_> = (0..n)
                    .map(|i| later(Kind::ranked(i % 7), move || i))
                    .collect();
                let made = t.elapsed();
                let sum: u64 = all.into_iter().map(Later::get).sum();
                println!(
                    "{n} laters of nothing in a run of one thread: made in {made:?}, fetched after {:?} ({sum})",
                    t.elapsed()
                );
            }
        }
        // whoever waits is an install's own thread, and what he waits for isn't
        "exempt-waiter" => {
            use slean_base::fsgate::{close, exempt, wait};
            let dir = std::env::temp_dir().join("desks-exempt");
            std::fs::create_dir_all(&dir).unwrap();
            let gate = close(vec![dir.clone()]);
            let file = dir.join("M.olean");
            let x = later(Kind::default(), move || {
                // (some other thread is at it first, and waits at the gate; or the one who waits)
                wait(&file);
            });
            let seen = Arc::new(AtomicBool::new(false));
            let s2 = seen.clone();
            std::thread::spawn(move || {
                exempt(|| x.get());
                s2.store(true, SeqCst);
            });
            sleep(1000);
            println!("read under a closed gate: {seen:?}");
            assert!(!seen.load(SeqCst));
            drop(gate);
        }
        // a program's `main` returns, and its session waits for its tasks: something begun early that nobody fetched
        "wait-idle" => {
            start();
            for n in [4, 1] {
                let s = Session::new();
                let s2 = s.clone();
                let _ = s.run(move || {
                    desks_run(&s2).keep_to(n);
                    drop(later(Kind::default(), || ()));
                });
                let is_idle = s.wait_idle(Some(Duration::from_secs(3)));
                println!("with {n} threads: idle after at most 3 s: {is_idle}");
                assert!(is_idle);
            }
        }
        // a session that keeps a promise that nobody says
        "promise-in-a-session" => {
            start();
            use slean_base::session_cache::Fresh as _;
            slean_base::session_cache! { static NONE: Cell<u64> = Cell::new(0); }
            NONE.with_fresh(|n| n.set(1));
            static KEPT: slean_rt_core::session::SessionLocal<
                Mutex<Vec<(desks::Says<u32>, Later<u32>)>>,
            > = slean_rt_core::session::SessionLocal::new();
            let weak = |keeps: bool| {
                let s = Session::new();
                let _ = s.run(|| {
                    if keeps {
                        KEPT.with(|k| k.lock().unwrap().push(promised::<u32>()))
                    }
                });
                s.end();
                let weak = Arc::downgrade(&s);
                drop(s);
                sleep(300);
                weak.strong_count()
            };
            println!(
                "a session that's over is held {} times; one that kept a promise {} times",
                weak(false),
                weak(true)
            );
        }
        // what a piece finds as its heartbeats: Lean's code asks whether they're above a limit
        "heartbeats-seen" => {
            start();
            slean_rt_core::alloc::set_heartbeats(1_000_000);
            let me = here();
            let seen = each(400, |_| {
                std::hint::black_box((0..20_000).fold(1u64, |x, i| x.wrapping_mul(3) ^ i));
                (here() == me, slean_rt_core::alloc::get_num_heartbeats())
            });
            let of = |mine: bool| seen.iter().filter(|x| x.0 == mine).map(|x| x.1).max();
            println!(
                "1,000,000 heartbeats before; a piece finds at most {:?} on the thread that handed it in, {:?} on others",
                of(true),
                of(false)
            );
            let x = later(Kind::default(), slean_rt_core::alloc::get_num_heartbeats);
            println!("a later finds {}", x.get());
        }
        // a thread waits for what it needs while it has something of its own borrowed
        "borrowed" => {
            thread_local! { static MINE: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) }; }
            let mut wrong = 0;
            for _ in 0..200 {
                let x = later(Kind::default(), || {
                    MINE.with(|m| m.try_borrow_mut().is_ok())
                });
                let fine = MINE.with(|m| {
                    let _b = m.borrow_mut();
                    x.get()
                });
                wrong += usize::from(!fine);
            }
            println!(
                "a later found the thread's own cell borrowed by the one who waits: {wrong} of 200"
            );
        }
        // a `later` begun early in a run that isn't `run_apart`'s, of one thread
        "run-and-end" => {
            start();
            let done = Arc::new(AtomicUsize::new(0));
            for n in [4, 1] {
                let (s, d) = (Session::new(), done.clone());
                let s2 = s.clone();
                let _ = s.run(move || {
                    desks_run(&s2).keep_to(n);
                    drop(later(Kind::default(), move || _ = d.fetch_add(1, SeqCst)));
                });
                s.end();
                let weak = Arc::downgrade(&s);
                drop(s);
                rests(|| sleep(500));
                println!(
                    "with {n} threads: done {done:?}, the session is held {} times",
                    weak.strong_count()
                );
            }
        }
        // a recursion that shares out work at each level
        "deep-recursion" => {
            fn down(n: u64) -> u64 {
                if n == 0 {
                    return 0;
                }
                let (a, b) = both(|| down(n - 1), || n);
                a.max(b)
            }
            for n in [1000u64, 4000, 16_000] {
                let t = std::thread::Builder::new()
                    .stack_size(1 << 30)
                    .spawn(move || {
                        let _signals = slean_base::stack::started_with(1 << 30);
                        let t = Instant::now();
                        std::hint::black_box(down(n));
                        t.elapsed()
                    });
                println!(
                    "`both` in a recursion {n} deep: {:?}",
                    t.unwrap().join().unwrap()
                );
            }
        }
        // what a deep piece leaves of its stack
        "deep-piece-s-memory" | "deep-piece-s-memory-in-the-runtime" | "deep-evaluations" => {
            let has_the_runtime = case != "deep-piece-s-memory";
            if has_the_runtime {
                start();
            }
            let is_an_evaluation = case == "deep-evaluations";
            #[inline(never)]
            fn uses(mib: usize) -> usize {
                let mut a = [1u8; 1 << 20];
                std::hint::black_box(&mut a);
                if mib == 0 {
                    return a.len();
                }
                uses(mib - 1) + usize::from(std::hint::black_box(&a)[7])
            }
            let held = || {
                std::fs::read_to_string("/proc/self/status")
                    .unwrap()
                    .lines()
                    .find_map(|l| l.strip_prefix("RssAnon:")?.trim().strip_suffix(" kB"))
                    .map(|kib| kib.parse::<u64>().unwrap() / 1024)
                    .unwrap()
            };
            let before = held();
            let all: Vec<_> = (0..8)
                .map(|_| {
                    later(Kind::deep(1 << 30), move || match is_an_evaluation {
                        true => evaluate(|| uses(100)).expect("it returns"),
                        false => uses(100),
                    })
                })
                .collect();
            all.into_iter().for_each(|x| _ = x.get());
            sleep(2000);
            let after = held();
            println!(
                "{before} MiB; 2 s after eight pieces that used 100 MiB of stack each: {after} MiB"
            );
            // (it's the runtime that gives a stack back: without that each thread keeps what it used)
            assert!(!has_the_runtime || after < before + 64);
        }
        // run B fetches, by `get`, what a lost thread of run A was at
        "get-of-a-lost-run" => {
            start();
            let of_a = Arc::new(Mutex::new(None));
            let to = of_a.clone();
            let begun = Arc::new(AtomicBool::new(false));
            let b2 = begun.clone();
            std::thread::spawn(move || {
                let _ = run_apart(&Session::new(), move || {
                    *to.lock().unwrap() = Some(later(Kind::default(), move || {
                        b2.store(true, SeqCst);
                        sleep(500);
                        overflow();
                    }));
                    sleep(3000);
                });
            });
            rests(|| {
                while !begun.load(SeqCst) {
                    sleep(1)
                }
            });
            let x = from_there(&of_a);
            let r = run_apart(&Session::new(), move || x.get());
            println!("run B came to its end: {:?}", r.unwrap().is_ok());
        }
        // the process ends while pieces are at work
        "ends-at-work" => {
            start();
            for k in 0..400 {
                drop(later(Kind::default(), move || {
                    let mut all = Vec::new();
                    for i in 0..20_000u64 {
                        // SAFETY: new objects, freed below or left behind.
                        all.push(unsafe {
                            slean_rt_core::string::lean_mk_string(
                                c"some words that take some room".as_ptr(),
                            )
                        });
                        if i % 7 == k % 7 {
                            // SAFETY: made here, and nobody else has it.
                            unsafe { slean_rt_core::lean::lean_dec(all.pop().unwrap()) };
                        }
                    }
                }));
            }
            sleep(20);
            println!("the process ends");
            slean_rt_core::task::lean_finalize_task_manager();
            slean_rt_core::ending::process_exit(0)
        }
        // the one thread of a run rests, and what sets it free is a `later` of the same run
        "rests-in-a-run-of-one" | "rests-in-a-run-of-two" => {
            in_a_run(if case.ends_with("one") { 1 } else { 2 });
            let (tell, told) = std::sync::mpsc::channel();
            drop(later(Kind::default(), move || tell.send(5)));
            let got = rests(|| told.recv_timeout(Duration::from_secs(15)));
            println!("rests until a piece of its own run says so: {got:?}");
        }
        // pieces of a run whose thread is lost: is each begun in its session?
        "unbound" => {
            start();
            static UNBOUND: AtomicUsize = AtomicUsize::new(0);
            static ALL: AtomicUsize = AtomicUsize::new(0);
            let piece = |i: usize, bad: usize| {
                ALL.fetch_add(1, SeqCst);
                if !slean_rt_core::session::bound() {
                    UNBOUND.fetch_add(1, SeqCst);
                }
                if i == bad {
                    slean_base::panic::abort();
                }
                std::hint::black_box((0..2000).fold(1u64, |x, i| x.wrapping_mul(3) ^ i));
            };
            let mut last = 0;
            for round in rounds(LOST) {
                last = round;
                let r = run_apart(&Session::new(), move || {
                    each(8, |i| each(40, |k| piece(i * 40 + k, round % 320)));
                });
                assert!(r.unwrap().is_err());
            }
            println!(
                "of {ALL:?} pieces in {} runs that were lost {UNBOUND:?} were begun with no session bound",
                last + 1
            );
            assert_eq!(UNBOUND.load(SeqCst), 0);
        }
        // a stack that runs over in the middle of the desks' own code
        "overflow-with-a-lock" => {
            start();
            #[inline(never)]
            #[allow(unconditional_recursion)] // (it's what runs over the stack)
            fn deeper<const N: usize>(n: u64) -> u64 {
                let mut a = [n as u8; N];
                std::hint::black_box(&mut a);
                drop(later(Kind::default(), || ()));
                deeper::<N>(n + 1) + u64::from(std::hint::black_box(&a)[3])
            }
            let mut n = 0;
            for _ in rounds(40) {
                for f in [
                    deeper::<64>,
                    deeper::<264>,
                    deeper::<520>,
                    deeper::<1032>,
                    deeper::<2056>,
                    deeper::<3080>,
                    deeper::<136>,
                    deeper::<728>,
                ] {
                    let r = run_apart(&Session::new(), move || std::hint::black_box(f(0)));
                    assert!(r.unwrap().is_err());
                    n += 1;
                    println!("{n} runs ended by their stacks, and the process goes on");
                }
            }
            alive(12);
        }
        // two pieces of a run end it, one after the other: does the process go on?
        "two-bad-ones" => {
            start();
            for round in rounds(LOST) {
                let r = run_apart(&Session::new(), move || {
                    each(8, |i| {
                        each(40, |k| {
                            if (i * 40 + k) % 97 == round % 97 {
                                slean_base::panic::abort();
                            }
                            std::hint::black_box(
                                (0..2000).fold(1u64, |x, i| x.wrapping_mul(3) ^ i),
                            );
                        })
                    });
                });
                assert!(r.unwrap().is_err());
                if round % 500 == 499 {
                    println!("{} runs were lost, and the process goes on", round + 1);
                }
            }
        }
        // run B waits for what a lost thread of run A was at, while many others look at all desks
        "found-while-others-look" => {
            start();
            let ends = Arc::new(AtomicBool::new(false));
            for _ in 0..6 {
                let ends = ends.clone();
                std::thread::spawn(move || {
                    while !ends.load(SeqCst) {
                        each(400, |i| std::hint::black_box((0..30).fold(i, |x, i| x ^ i)));
                    }
                });
            }
            let mut hangs = 0;
            for round in rounds(LOST) {
                let of_a = Arc::new(Mutex::new(None));
                let to = of_a.clone();
                let begun = Arc::new(AtomicBool::new(false));
                let b2 = begun.clone();
                std::thread::spawn(move || {
                    let its = run_apart(&Session::new(), move || {
                        *to.lock().unwrap() = Some(later(Kind::ranked(99), move || {
                            b2.store(true, SeqCst);
                            slean_base::panic::abort();
                        }));
                        sleep(20);
                    });
                    if its.is_err() {
                        println!("a run was refused its thread");
                        std::process::exit(1);
                    }
                });
                rests(|| {
                    let from = Instant::now();
                    while !begun.load(SeqCst) || of_a.lock().unwrap().is_none() {
                        if from.elapsed() > Duration::from_secs(30) {
                            println!("round {round}: nobody comes for the run (30 s)");
                            std::process::exit(1);
                        }
                        std::thread::yield_now()
                    }
                });
                let x = of_a.lock().unwrap().take().unwrap();
                let (tell, told) = std::sync::mpsc::channel();
                std::thread::spawn(move || tell.send(x.try_get().is_some()));
                if rests(|| told.recv_timeout(Duration::from_secs(5))).is_err() {
                    hangs += 1;
                    println!("round {round}: whoever waits for it hears nothing (5 s)");
                    if hangs == 3 {
                        break;
                    }
                }
            }
            ends.store(true, SeqCst);
            println!("{hangs} hangs");
            assert_eq!(hangs, 0);
        }
        // a thread that carries the session of a run of one thread, and which that one waits for
        "a-carried-thread-in-a-small-run" => {
            start();
            let s = Session::new();
            desks_run(&s).keep_to(1);
            let r = s.run(|| {
                let its = slean_rt_core::session::carry(|| {
                    each_of(Kind::deep(64 << 20), 3, || (), |(), i| i)
                });
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn(its)
                    .unwrap()
                    .join()
                    .unwrap()
            });
            let got = r.unwrap();
            println!("{got:?}");
            assert_eq!(got, [0, 1, 2]);
        }
        // a thread that carries the session of a run of one thread, and which that one waits for
        "a-carried-thread-that-is-waited-for" => {
            start();
            let s = Session::new();
            desks_run(&s).keep_to(1);
            let r = s.run(|| {
                let its = slean_rt_core::session::carry(|| {
                    each_of(Kind::deep(64 << 20), 3, || (), |(), i| i)
                });
                rests(|| {
                    std::thread::Builder::new()
                        .stack_size(8 << 20)
                        .spawn(its)
                        .unwrap()
                        .join()
                        .unwrap()
                })
            });
            let got = r.unwrap();
            println!("{got:?}");
            assert_eq!(got, [0, 1, 2]);
        }
        // a thread that carries the session of a run of one thread, and which that one waits for
        "a-carried-thread-with-ordinary-pieces" => {
            start();
            let s = Session::new();
            desks_run(&s).keep_to(1);
            let r = s.run(|| {
                let its = slean_rt_core::session::carry(|| each(3, |i| i));
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn(its)
                    .unwrap()
                    .join()
                    .unwrap()
            });
            let got = r.unwrap();
            println!("{got:?}");
            assert_eq!(got, [0, 1, 2]);
        }
        other => panic!("{other}?"),
    }
    println!("{END}{case}");
    // (not by the end of Rust's test program: that takes the panic hook back, and a thread that a run's end has stopped in there has it for good)
    std::process::exit(0);
}
