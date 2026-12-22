//! Running jobs on all cores: the most expensive first, serial jobs after the parallel ones,
//! with a progress line on stderr.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub struct Job<T> {
    pub item: T,
    /// Expected cost (seconds) for ordering; the most expensive jobs start first.
    pub cost: f64,
    /// Runs alone, after every parallel job.
    pub serial: bool,
}

/// Runs `f` on every job with `jobs` threads and returns the results in the order of the
/// input. `label` names the work in the progress lines.
pub fn run<T: Sync, R: Send>(
    label: &str,
    jobs_in: Vec<Job<T>>,
    threads: usize,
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
    let next = AtomicUsize::new(0);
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
    let threads = threads.max(1).min(order.len().max(1));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Ordering::SeqCst);
                    if k >= order.len() {
                        break;
                    }
                    let i = order[k];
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
            })
            .collect();
        let r = run("test", jobs, 8, |&i| i * 2);
        assert_eq!(r, (0..100).map(|i| i * 2).collect::<Vec<_>>());
    }
}
