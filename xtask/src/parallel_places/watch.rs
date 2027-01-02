//! What a run's threads do while it runs, by Linux's `/proc`: how many of the whole tree's are at work, a sample every few milliseconds.
//!
//! The state `R` is a thread's that runs, and one's that waits for a processor, too: beside threads that never rest the two can't be told
//! apart. `D` is a wait inside of the system that nothing interrupts: for a disk, or for the lock of the process's memory, which each page fault
//! and each `mmap` takes. That's no work, so it's counted by itself.

use std::collections::BTreeMap;
use std::io::Read as _;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// What was seen of a run.
#[derive(Clone, Debug)]
pub struct Seen {
    pub clock: f64,
    pub user: f64,
    pub sys: f64,
    /// `Pss_Anon` of the whole tree, in KiB.
    pub peak_kb: u64,
    /// How long how many threads were at work, in seconds.
    pub at_work: BTreeMap<usize, f64>,
    /// The threads that were at work while at most two were, by their names, in seconds.
    pub alone: BTreeMap<String, f64>,
    /// By the threads' names: how many there were, and how many of them at work, on average over the run.
    pub named: BTreeMap<String, (f64, f64)>,
    /// How many threads waited in `D`, on average.
    pub held: f64,
    /// The most threads that one process ever had, and the whole tree.
    pub most: [usize; 2],
    /// What a process that asks another one says of the answers ([`Of::asks`]).
    pub told: String,
    pub exit: Option<i32>,
}

impl Seen {
    pub const HEAD: &str = "place\tside\tthreads\tbeside\tclock s\tprocessor s\tof it system s\tpeak MiB\t1 at work %\t2-4 %\t5-16 %\t17- %\tidle s\texit\twho was at work alone\tthreads by name, of them at work\twaiting in D\tmost threads in a process\tin all\thow long it took to answer";

    /// The share of the time, in percent, that between `from` and `to` threads were at work (none counts as one: somebody waits).
    fn share(&self, from: usize, to: usize) -> f64 {
        let all: f64 = self.at_work.values().sum();
        let its = self.at_work.range(from..=to).map(|(_, t)| t).sum::<f64>();
        // (the sum of nothing is -0)
        100.0 * (its + 0.0) / all.max(f64::MIN_POSITIVE)
    }

    /// How long processors, of the `may` that the run was given, had nothing of it to do, in seconds.
    fn idle(&self, may: usize) -> f64 {
        let of = |(&n, t): (&usize, &f64)| may.saturating_sub(n) as f64 * t;
        self.at_work.iter().map(of).sum()
    }

    /// The columns of [`Seen::HEAD`] behind the first four.
    pub fn line(&self, may: usize) -> String {
        let mut alone: Vec<(&String, &f64)> = self.alone.iter().collect();
        // order: a thread's name
        alone.sort_by(|a, b| b.1.total_cmp(a.1).then(a.0.cmp(b.0)));
        let alone = alone.iter().take(4).map(|(n, t)| format!("{n} {t:.2}"));
        let alone = alone.collect::<Vec<_>>().join(", ");
        let mut named: Vec<_> = self.named.iter().collect();
        // order: a thread's name
        named.sort_by(|a, b| b.1.0.total_cmp(&a.1.0).then(a.0.cmp(b.0)));
        let named = named.iter().take(4);
        let named = named.map(|(n, (there, work))| format!("{n} {there:.1}: {work:.1}"));
        let named = named.collect::<Vec<_>>().join(", ");
        format!(
            "{:.2}\t{:.2}\t{:.2}\t{}\t{:.0}\t{:.0}\t{:.0}\t{:.0}\t{:.0}\t{}\t{alone}\t{named}\t{:.1}\t{}\t{}\t{}",
            self.clock,
            self.user + self.sys,
            self.sys,
            self.peak_kb / 1024,
            self.share(0, 1),
            self.share(2, 4),
            self.share(5, 16),
            self.share(17, usize::MAX),
            self.idle(may),
            self.exit
                .map_or("signal".to_string(), |code| code.to_string()),
            self.held,
            self.most[0],
            self.most[1],
            self.told,
        )
    }
}

fn text(path: &str, into: &mut String) -> bool {
    into.clear();
    let read = std::fs::File::open(path).and_then(|mut f| f.read_to_string(into));
    read.is_ok()
}

/// A thread's name and its state's letter, by its `/proc/<pid>/task/<tid>/stat`.
fn state(stat: &str) -> Option<(&str, char)> {
    let (head, rest) = stat.rsplit_once(')')?;
    let name = head.split_once('(')?.1;
    Some((name, rest.trim_start().chars().next()?))
}

/// What a run is, beside its command.
pub struct Of<'a> {
    pub within: Duration,
    /// The file for what it says.
    pub said: &'a Path,
    /// Its standard output goes nowhere (an export's is the work itself).
    pub silent: bool,
    /// The command only asks the program that's measured, which it starts: its own threads, memory and time are none of the run's. Its last line
    /// is [`tell`]'s.
    pub asks: bool,
}

/// The last line of a process that asks another one: its own processor time, and `text`, what it has to say of the answers.
#[cfg(unix)]
pub fn tell(text: &str) {
    use nix::sys::resource::{UsageWho, getrusage};
    let secs = |t: nix::sys::time::TimeVal| t.tv_sec() as f64 + t.tv_usec() as f64 / 1e6;
    let own = getrusage(UsageWho::RUSAGE_SELF);
    let (user, sys) = own.map_or((0.0, 0.0), |u| (secs(u.user_time()), secs(u.system_time())));
    println!("{user} {sys} {text}");
}

#[cfg(not(unix))]
pub fn tell(text: &str) {
    println!("0 0 {text}");
}

/// [`tell`]'s line at the end of `said`: the seconds, user's and system's, and the text.
fn told(said: &str) -> Option<(f64, f64, String)> {
    let mut parts = said.lines().next_back()?.splitn(3, ' ');
    let mut secs = || parts.next()?.parse::<f64>().ok();
    let (user, sys) = (secs()?, secs()?);
    Some((user, sys, parts.next()?.to_string()))
}

const UNSEEN: &str = "nobody saw how many threads there were";

/// Runs `command` to its end and says what was seen of it.
pub fn run(mut command: Command, of: &Of<'_>) -> Result<Seen, String> {
    let (within, said) = (of.within, of.said);
    let file = std::fs::File::create(said).map_err(|e| format!("{}: {e}", said.display()))?;
    let out = file.try_clone().map_err(|e| e.to_string())?;
    let out = match of.silent {
        true => Stdio::null(),
        false => Stdio::from(out),
    };
    command
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(Stdio::from(file));
    crate::util::own_process_group(&mut command);
    let began = Instant::now();
    let child = command.spawn().map_err(|e| format!("{command:?}: {e}"))?;
    let root = child.id() as i32;
    let over = AtomicBool::new(false);
    let mut seen = Seen {
        clock: 0.0,
        user: 0.0,
        sys: 0.0,
        peak_kb: 0,
        at_work: BTreeMap::new(),
        alone: BTreeMap::new(),
        named: BTreeMap::new(),
        held: 0.0,
        most: [0; 2],
        told: String::new(),
        exit: None,
    };
    let (ended, looked, peak, most) = std::thread::scope(|s| {
        let peak = s.spawn(|| peak_of((root, of.asks), &over));
        let looked = s.spawn(|| look((root, of.asks), &over));
        let most = s.spawn(|| most_threads((root, of.asks), &over));
        let ended = wait(child, within, began);
        over.store(true, Relaxed);
        (ended, looked.join(), peak.join(), most.join())
    });
    let (clock, exit, user, sys) = ended?;
    (seen.clock, seen.exit, seen.user, seen.sys) = (clock, exit, user, sys);
    (seen.at_work, seen.alone, seen.named, seen.held) =
        looked.map_err(|_| "the threads' watch panicked")?;
    // (none at all would be below any bound)
    seen.most = most.map_err(|_| "the watch of how many threads there are panicked")?;
    if seen.most[0] == 0 {
        return Err(UNSEEN.into());
    }
    let all: f64 = seen.at_work.values().sum();
    for (there, work) in seen.named.values_mut() {
        (*there, *work) = (*there / all, *work / all);
    }
    seen.held /= all;
    if of.asks
        && let Some((user, sys, text)) = told(&std::fs::read_to_string(said).unwrap_or_default())
    {
        (seen.user, seen.sys) = ((seen.user - user).max(0.0), (seen.sys - sys).max(0.0));
        seen.told = text;
    }
    seen.peak_kb = peak.map_err(|_| "the memory's watch panicked")?;
    Ok(seen)
}

type End = (f64, Option<i32>, f64, f64);

/// Waits for `child`, which began at `began`: how long it took, its exit code, and the seconds of processor time that it and its
/// own children took, the system's apart.
#[cfg(unix)]
fn wait(child: std::process::Child, within: Duration, began: Instant) -> Result<End, String> {
    use wait4::Wait4 as _;
    let over = AtomicBool::new(false);
    let group = child.id() as i32;
    let ended = std::thread::scope(|s| {
        s.spawn(|| {
            while !over.load(Relaxed) {
                if began.elapsed() > within {
                    let group = nix::unistd::Pid::from_raw(group);
                    let _ = nix::sys::signal::killpg(group, nix::sys::signal::Signal::SIGKILL);
                    return;
                }
                std::thread::sleep(Duration::from_millis(5));
            }
        });
        let ended = child.wait4().map_err(|e| format!("wait: {e}"));
        let clock = began.elapsed();
        over.store(true, Relaxed);
        ended.map(|e| (clock, e))
    });
    let (clock, ended) = ended?;
    if clock > within {
        return Err(format!("not over after {} s", within.as_secs()));
    }
    let taken = ended.rusage;
    Ok((
        clock.as_secs_f64(),
        ended.status.code(),
        taken.utime.as_secs_f64(),
        taken.stime.as_secs_f64(),
    ))
}

#[cfg(not(unix))]
fn wait(_: std::process::Child, _: Duration, _: Instant) -> Result<End, String> {
    Err("no processor time of a child is read here".into())
}

/// The processes of the tree of `root`; without `root` itself where that only `asks`.
fn tree(root: (i32, bool), groups: &mut std::collections::BTreeSet<i32>) -> Vec<i32> {
    let (root, asks) = root;
    let mut all = slean_oracle::tree::members(&slean_oracle::tree::scan(), root, groups);
    all.retain(|&p| !(asks && p == root));
    all
}

/// The most `Pss_Anon`, in KiB, that the tree of `root` holds until it's `over`.
fn peak_of(root: (i32, bool), over: &AtomicBool) -> u64 {
    let (mut peak, mut groups) = (0, Default::default());
    while !over.load(Relaxed) {
        let looked = Instant::now();
        let sum = tree(root, &mut groups).into_iter();
        let sum = sum.filter_map(slean_oracle::tree::pss_anon_kb);
        peak = peak.max(sum.sum());
        // (to ask takes the processes' own locks: no more than a sixth of the time)
        std::thread::sleep(Duration::from_millis(50).max(looked.elapsed() * 5));
    }
    peak
}

/// The most threads that a process of the tree of `root` is seen with until it's `over`, and all of them together. (Asked apart from the rest: a look at each of ten
/// thousand threads takes too long to see how many there are.) It looks every 20 ms, and less often where a look takes long: threads that wait stay for long and are
/// seen, but a shorter crowd may not be. So a number just below a bound doesn't say that there never were more.
fn most_threads(root: (i32, bool), over: &AtomicBool) -> [usize; 2] {
    let (mut most, mut groups) = ([0; 2], Default::default());
    while !over.load(Relaxed) {
        let looked = Instant::now();
        let of = |p| std::fs::read_to_string(format!("/proc/{p}/stat")).ok();
        let threads = tree(root, &mut groups)
            .into_iter()
            .filter_map(|p| threads(&of(p)?));
        let (one, all) = threads.fold((0, 0), |(one, all), n| (n.max(one), all + n));
        most = [most[0].max(one), most[1].max(all)];
        std::thread::sleep(Duration::from_millis(20).max(looked.elapsed() * 5));
    }
    most
}

/// How many threads a process has, by its `/proc/<pid>/stat`.
fn threads(stat: &str) -> Option<usize> {
    let (_, rest) = stat.rsplit_once(')')?;
    rest.split_whitespace().nth(17)?.parse().ok()
}

type Looked = (
    BTreeMap<usize, f64>,
    BTreeMap<String, f64>,
    BTreeMap<String, (f64, f64)>,
    f64,
);

/// How long how many threads of the tree of `root` were at work until it's `over`, who was while there were two at most, for each name how
/// many threads there were and how many at work, and how many waited in `D`, times the seconds.
fn look(root: (i32, bool), over: &AtomicBool) -> Looked {
    let (mut by, mut alone, mut groups) = (BTreeMap::new(), BTreeMap::new(), Default::default());
    let mut named: BTreeMap<String, (f64, f64)> = BTreeMap::new();
    let (mut stat, mut last) = (String::new(), Instant::now());
    let (mut all, mut listed, mut held) = (vec![], None::<Instant>, 0.0);
    while !over.load(Relaxed) {
        let looked = Instant::now();
        if listed.is_none_or(|at| at.elapsed() > Duration::from_millis(100)) {
            all = tree(root, &mut groups);
            listed = Some(looked);
        }
        let (mut names, mut there, mut waits) = (vec![], BTreeMap::new(), 0);
        for p in &all {
            let tasks = std::fs::read_dir(format!("/proc/{p}/task"));
            for t in tasks.into_iter().flatten().flatten() {
                let of = format!("/proc/{p}/task/{}/stat", t.file_name().to_string_lossy());
                if text(&of, &mut stat)
                    && let Some((name, state)) = state(&stat)
                {
                    let works = state == 'R';
                    waits += usize::from(state == 'D');
                    let number = |c: char| c.is_ascii_digit() || c == '-';
                    let name = name.trim_end_matches(number).to_string();
                    let of: &mut (usize, usize) = there.entry(name.clone()).or_default();
                    (of.0, of.1) = (of.0 + 1, of.1 + usize::from(works));
                    if works {
                        names.push(name);
                    }
                }
            }
        }
        let since = last.elapsed().as_secs_f64();
        last = Instant::now();
        *by.entry(names.len()).or_insert(0.0) += since;
        held += waits as f64 * since;
        for (name, (n, works)) in there {
            let of = named.entry(name).or_default();
            (of.0, of.1) = (of.0 + n as f64 * since, of.1 + works as f64 * since);
        }
        if names.len() <= 2 {
            for n in names {
                *alone.entry(n).or_insert(0.0) += since;
            }
        }
        // (no more than a fifth of the time)
        std::thread::sleep(Duration::from_millis(5).max(looked.elapsed() * 4));
    }
    (by, alone, named, held)
}

/// Threads that never rest, until this drops: a machine that's full of others' work.
pub struct Restless {
    over: std::sync::Arc<AtomicBool>,
    threads: Vec<slean_base::thread::JoinHandle<()>>,
}

impl Restless {
    pub fn start(n: usize) -> Restless {
        let over = std::sync::Arc::new(AtomicBool::new(false));
        let work = |over: std::sync::Arc<AtomicBool>| {
            move || {
                let mut x = 1u64;
                while !over.load(Relaxed) {
                    for _ in 0..100_000 {
                        x = std::hint::black_box(x.wrapping_mul(31).wrapping_add(7));
                    }
                }
            }
        };
        let threads = (0..n).map(|_| slean_base::thread::spawn(work(over.clone())));
        let threads = threads.collect();
        Restless { over, threads }
    }
}

impl Drop for Restless {
    fn drop(&mut self) {
        self.over.store(true, Relaxed);
        for t in self.threads.drain(..) {
            let _ = t.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR105: a thread's name and state are read whatever its name has in it.
    #[test]
    fn a_threads_state_is_read() {
        assert_eq!(state("7 (lean-worker) R 1 1"), Some(("lean-worker", 'R')));
        assert_eq!(state("7 (a (b) c) S 1 1"), Some(("a (b) c", 'S')));
        assert_eq!(state("7 (x) D 1"), Some(("x", 'D')));
        assert_eq!(state("7 x"), None);
        // (the 20th field of all)
        let stat = "7 (a (b) 1) S 1 7 7 0 -1 4 9 0 0 0 1 2 0 0 20 0 31 0 5";
        assert_eq!((threads(stat), threads("7 (x) S 1")), (Some(31), None));
    }

    /// spec 010 FR105: who asks says its own time and how long the answers took, behind whatever it said before.
    #[test]
    fn who_asks_tells_its_own_time() {
        let said = "a line\n0.5 0.25 half within 3 us, 99% within 9 us\n";
        let text = "half within 3 us, 99% within 9 us".to_string();
        assert_eq!(told(said), Some((0.5, 0.25, text)));
        assert_eq!(told("error: no answer"), None);
        assert_eq!(told(""), None);
    }

    /// spec 010 FR105: how long processors were idle goes by how many the run was given, and shares add up.
    #[test]
    fn a_runs_shares_add_up() {
        let seen = Seen {
            clock: 10.0,
            user: 20.0,
            sys: 1.0,
            peak_kb: 2048,
            at_work: BTreeMap::from([(0, 1.0), (1, 3.0), (4, 2.0), (40, 4.0)]),
            alone: BTreeMap::from([("lean".into(), 3.0), ("lean-worker".into(), 1.0)]),
            named: BTreeMap::from([
                ("lean".into(), (1.0, 0.3)),
                ("session".into(), (90.0, 40.0)),
            ]),
            held: 2.5,
            most: [90, 96],
            told: "half within 3 us".into(),
            exit: Some(0),
        };
        let shares = [(0, 1), (2, 4), (5, 16), (17, usize::MAX)].map(|(a, b)| seen.share(a, b));
        assert_eq!(shares, [40.0, 20.0, 0.0, 40.0]);
        assert_eq!(seen.idle(16), 16.0 + 45.0 + 24.0, "of ten seconds");
        let line = seen.line(16);
        assert_eq!(line.split('\t').count() + 4, Seen::HEAD.split('\t').count());
        assert!(line.starts_with(
            "10.00\t21.00\t1.00\t2\t40\t20\t0\t40\t85\t0\tlean 3.00, lean-worker 1.00\tsession 90.0: 40.0, lean 1.0: 0.3\t2.5\t90\t96\thalf within 3 us"
        ));
    }

    /// spec 010 FR105: of a program that works on one thread, one is seen at work, and its time and memory.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_is_watched_to_its_end() {
        let said = std::env::temp_dir().join(format!("parallel-places-{}", std::process::id()));
        let of = Of {
            within: Duration::from_secs(60),
            said: &said,
            silent: false,
            asks: false,
        };
        let of_turns = |turns: u32| {
            let mut c = Command::new("sh");
            c.args([
                "-c",
                "i=0; while [ $i -lt $0 ]; do i=$((i+1)); done; echo no; echo more >&2; exit 3",
            ]);
            c.arg(turns.to_string());
            run(c, &of)
        };
        // (a look goes over all of the machine's processes, which takes longer on a busy one than the program's half a second)
        let mut turns = 300_000;
        let seen = loop {
            match of_turns(turns) {
                Err(e) if e == UNSEEN && turns < 5_000_000 => turns *= 5,
                seen => break seen.unwrap(),
            }
        };
        assert_eq!(std::fs::read_to_string(&said).unwrap(), "no\nmore\n");
        let _ = std::fs::remove_file(&said);
        assert_eq!(seen.exit, Some(3));
        assert!(seen.clock > 0.0 && seen.user + seen.sys > 0.0 && seen.user < 10.0 + seen.clock);
        assert!(seen.at_work.keys().max() <= Some(&2), "{seen:?}");
        let (there, work) = seen
            .named
            .values()
            .fold((0.0, 0.0), |a, b| (a.0 + b.0, a.1 + b.1));
        assert!(work <= there && there <= 2.0, "{seen:?}");
        assert!(seen.most == [1, 1] || seen.most == [1, 2], "{seen:?}");
    }
}
