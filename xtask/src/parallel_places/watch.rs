//! What a run's threads do while it runs, by Linux's `/proc`: how many of the whole tree's are at work, a sample every few milliseconds.

use std::collections::BTreeMap;
use std::io::Read as _;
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
    pub exit: Option<i32>,
}

impl Seen {
    pub const HEAD: &str = "place\tside\tthreads\tbeside\tclock s\tprocessor s\tof it system s\tpeak MiB\t1 at work %\t2-4 %\t5-16 %\t17- %\tidle s\texit\twho was at work alone";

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
        format!(
            "{:.2}\t{:.2}\t{:.2}\t{}\t{:.0}\t{:.0}\t{:.0}\t{:.0}\t{:.0}\t{}\t{alone}",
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
        )
    }
}

fn text(path: &str, into: &mut String) -> bool {
    into.clear();
    let read = std::fs::File::open(path).and_then(|mut f| f.read_to_string(into));
    read.is_ok()
}

/// A thread's name and whether it is at work, or waits for a disk, by its `/proc/<pid>/task/<tid>/stat`.
fn at_work(stat: &str) -> Option<(&str, bool)> {
    let (head, rest) = stat.rsplit_once(')')?;
    let name = head.split_once('(')?.1;
    let state = rest.trim_start().chars().next()?;
    Some((name, matches!(state, 'R' | 'D')))
}

/// Runs `command` to its end, `within` this time, and says what was seen of it. Its output goes nowhere.
pub fn run(mut command: Command, within: Duration) -> Result<Seen, String> {
    command
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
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
        exit: None,
    };
    let (ended, looked, peak) = std::thread::scope(|s| {
        let peak = s.spawn(|| peak_of(root, &over));
        let looked = s.spawn(|| look(root, &over));
        let ended = wait(child, within, began);
        over.store(true, Relaxed);
        (ended, looked.join(), peak.join())
    });
    let (clock, exit, user, sys) = ended?;
    (seen.clock, seen.exit, seen.user, seen.sys) = (clock, exit, user, sys);
    (seen.at_work, seen.alone) = looked.map_err(|_| "the threads' watch panicked")?;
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

/// The most `Pss_Anon`, in KiB, that the tree of `root` holds until it's `over`.
fn peak_of(root: i32, over: &AtomicBool) -> u64 {
    let (mut peak, mut groups) = (0, Default::default());
    while !over.load(Relaxed) {
        let looked = Instant::now();
        let all = slean_oracle::tree::members(&slean_oracle::tree::scan(), root, &mut groups);
        let sum = all.into_iter().filter_map(slean_oracle::tree::pss_anon_kb);
        peak = peak.max(sum.sum());
        // (to ask takes the processes' own locks: no more than a sixth of the time)
        std::thread::sleep(Duration::from_millis(50).max(looked.elapsed() * 5));
    }
    peak
}

/// How long how many threads of the tree of `root` were at work until it's `over`, and who was while there were two at most.
fn look(root: i32, over: &AtomicBool) -> (BTreeMap<usize, f64>, BTreeMap<String, f64>) {
    let (mut by, mut alone, mut groups) = (BTreeMap::new(), BTreeMap::new(), Default::default());
    let (mut stat, mut last) = (String::new(), Instant::now());
    let (mut tree, mut listed) = (vec![root], None::<Instant>);
    while !over.load(Relaxed) {
        let looked = Instant::now();
        if listed.is_none_or(|at| at.elapsed() > Duration::from_millis(100)) {
            tree = slean_oracle::tree::members(&slean_oracle::tree::scan(), root, &mut groups);
            listed = Some(looked);
        }
        let mut names = vec![];
        for p in &tree {
            let tasks = std::fs::read_dir(format!("/proc/{p}/task"));
            for t in tasks.into_iter().flatten().flatten() {
                let of = format!("/proc/{p}/task/{}/stat", t.file_name().to_string_lossy());
                if text(&of, &mut stat)
                    && let Some((name, true)) = at_work(&stat)
                {
                    let number = |c: char| c.is_ascii_digit() || c == '-';
                    names.push(name.trim_end_matches(number).to_string());
                }
            }
        }
        let since = last.elapsed().as_secs_f64();
        last = Instant::now();
        *by.entry(names.len()).or_insert(0.0) += since;
        if names.len() <= 2 {
            for n in names {
                *alone.entry(n).or_insert(0.0) += since;
            }
        }
        // (no more than a fifth of the time)
        std::thread::sleep(Duration::from_millis(5).max(looked.elapsed() * 4));
    }
    (by, alone)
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
        assert_eq!(
            at_work("7 (lean-worker) R 1 1"),
            Some(("lean-worker", true))
        );
        assert_eq!(at_work("7 (a (b) c) S 1 1"), Some(("a (b) c", false)));
        assert_eq!(at_work("7 (x) D 1"), Some(("x", true)));
        assert_eq!(at_work("7 x"), None);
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
            exit: Some(0),
        };
        let shares = [(0, 1), (2, 4), (5, 16), (17, usize::MAX)].map(|(a, b)| seen.share(a, b));
        assert_eq!(shares, [40.0, 20.0, 0.0, 40.0]);
        assert_eq!(seen.idle(16), 16.0 + 45.0 + 24.0, "of ten seconds");
        let line = seen.line(16);
        assert_eq!(line.split('\t').count() + 4, Seen::HEAD.split('\t').count());
        assert!(line.starts_with(
            "10.00\t21.00\t1.00\t2\t40\t20\t0\t40\t85\t0\tlean 3.00, lean-worker 1.00"
        ));
    }

    /// spec 010 FR105: of a program that works on one thread, one is seen at work, and its time and memory.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_is_watched_to_its_end() {
        let mut c = Command::new("sh");
        c.args([
            "-c",
            "i=0; while [ $i -lt 300000 ]; do i=$((i+1)); done; exit 3",
        ]);
        let seen = run(c, Duration::from_secs(60)).unwrap();
        assert_eq!(seen.exit, Some(3));
        assert!(seen.clock > 0.0 && seen.user + seen.sys > 0.0 && seen.user < 10.0 + seen.clock);
        assert!(seen.at_work.keys().max() <= Some(&2), "{seen:?}");
    }
}
