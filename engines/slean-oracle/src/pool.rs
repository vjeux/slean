//! Running jobs on all cores: the most expensive first, serial jobs after the parallel ones,
//! with a progress line on stderr.

use crate::room::{self, AtOnce, GIB};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

pub struct Job<T> {
    pub item: T,
    /// Expected cost (seconds) for ordering; the most expensive jobs start first.
    pub cost: f64,
    /// Runs alone, after every parallel job.
    pub serial: bool,
    /// Takes minutes, in which it mostly waits for processes of its own, and holds memory all the while: as many of
    /// these run beside the others as the memory has room for ([`LONG`]).
    pub long: bool,
}

/// What one [`Job::long`] holds: a language server, a worker for each file open in it, and the commands that run beside them
/// ([`crate::rebuilds`]). (Measured: the largest up to 7 GiB, eight of the largest together 51, all 53 together 105 to 150.)
const LONG: u64 = 6 * GIB;

/// The jobs that haven't begun, by their places in the input, and how many long ones run.
struct Waiting {
    long: VecDeque<usize>,
    short: VecDeque<usize>,
    long_running: usize,
}

/// The place of a long job that runs, given up at its end (one that panics gives it up too: a thread may wait for it).
struct Place<'a>(&'a Mutex<Waiting>, &'a Condvar);

impl Drop for Place<'_> {
    fn drop(&mut self) {
        self.0.lock().unwrap().long_running -= 1;
        self.1.notify_all();
    }
}

/// Runs `f` on every job, `at_once` of them side by side, the long ones beside these, and returns the results in the
/// order of the input. `label` names the work in the progress lines.
pub fn run<T: Sync, R: Send>(
    label: &str,
    jobs_in: Vec<Job<T>>,
    at_once: AtOnce,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let n = jobs_in.len();
    let mut order: Vec<usize> = (0..n).filter(|&i| !jobs_in[i].serial).collect();
    order.sort_by(|&a, &b| {
        jobs_in[b]
            .cost
            .partial_cmp(&jobs_in[a].cost)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let serial: Vec<usize> = (0..n).filter(|&i| jobs_in[i].serial).collect();
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..n).map(|_| None).collect());
    let done = AtomicUsize::new(0);
    let start = Instant::now();
    let last_report = Mutex::new(Instant::now());
    let report = |force: bool| {
        let mut last = last_report.lock().unwrap();
        if force || last.elapsed() > Duration::from_secs(15) {
            *last = Instant::now();
            eprintln!(
                "  {label}: {}/{n} done ({:.0} s)",
                done.load(Ordering::SeqCst),
                start.elapsed().as_secs_f64()
            );
        }
    };
    let (long, short): (VecDeque<usize>, VecDeque<usize>) =
        order.iter().partition(|&&i| jobs_in[i].long);
    // (the long ones first: the short ones get the rest)
    let long_room = (!long.is_empty()).then(|| room::take(LONG, long.len()));
    let most = long_room.as_ref().map_or(0, |r| r.at_once);
    let short_room = at_once.now(short.len());
    let threads = short_room.at_once.min(short.len()) + most;
    let waiting = Mutex::new(Waiting {
        long,
        short,
        long_running: 0,
    });
    let ended = Condvar::new();
    let next = || {
        let mut w = waiting.lock().unwrap();
        loop {
            if w.long_running < most
                && let Some(i) = w.long.pop_front()
            {
                w.long_running += 1;
                return Some(i);
            }
            if let Some(i) = w.short.pop_front() {
                return Some(i);
            }
            if w.long.is_empty() {
                return None;
            }
            w = ended.wait(w).unwrap();
        }
    };
    slean_base::sync::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                while let Some(i) = next() {
                    let _place = jobs_in[i].long.then(|| Place(&waiting, &ended));
                    let r = f(&jobs_in[i].item);
                    results.lock().unwrap()[i] = Some(r);
                    done.fetch_add(1, Ordering::SeqCst);
                    report(false);
                }
            });
        }
    });
    for i in serial {
        let r = f(&jobs_in[i].item);
        results.lock().unwrap()[i] = Some(r);
        done.fetch_add(1, Ordering::SeqCst);
        report(false);
    }
    if n > 0 {
        report(true);
    }
    results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|r| r.expect("every job ran"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_keep_the_input_order() {
        let jobs: Vec<Job<u64>> = (0..100)
            .map(|i| Job {
                item: i,
                cost: (i % 7) as f64,
                serial: i % 10 == 0,
                long: i % 9 == 0,
            })
            .collect();
        let r = run("test", jobs, AtOnce::Asked(8), |&i| i * 2);
        assert_eq!(r, (0..100).map(|i| i * 2).collect::<Vec<_>>());
    }
}
