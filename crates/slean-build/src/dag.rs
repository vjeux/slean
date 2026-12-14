//! A dependency-ordered parallel executor: each node runs once all its dependencies have run,
//! and among ready nodes the one with the longest remaining path to a sink goes first.

use std::collections::BinaryHeap;
use std::sync::{Condvar, Mutex};

/// For each node, the length of the longest path from it to any node that depends on it
/// transitively, counting `cost` of every node on the path (itself included).
pub fn critical_path(deps: &[Vec<usize>], cost: &[u64]) -> Vec<u64> {
    let n = deps.len();
    let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, ds) in deps.iter().enumerate() {
        for &d in ds {
            rdeps[d].push(i);
        }
    }
    // Reverse topological order: process nodes whose dependents are all done.
    let mut remaining: Vec<usize> = rdeps.iter().map(Vec::len).collect();
    let mut stack: Vec<usize> = (0..n).filter(|&i| remaining[i] == 0).collect();
    let mut len = vec![0u64; n];
    while let Some(i) = stack.pop() {
        len[i] = cost[i] + rdeps[i].iter().map(|&r| len[r]).max().unwrap_or(0);
        for &d in &deps[i] {
            remaining[d] -= 1;
            if remaining[d] == 0 {
                stack.push(d);
            }
        }
    }
    len
}

struct State {
    ready: BinaryHeap<(u64, usize)>,
    pending: Vec<usize>,
    running: usize,
    left: usize,
}

/// Runs `job` on every node with `jobs` worker threads, respecting `deps` (node `i` runs after
/// every node in `deps[i]`). Nodes in a cycle never run.
pub fn run(deps: &[Vec<usize>], priority: &[u64], jobs: usize, job: impl Fn(usize) + Sync) {
    let n = deps.len();
    let mut rdeps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, ds) in deps.iter().enumerate() {
        for &d in ds {
            rdeps[d].push(i);
        }
    }
    let pending: Vec<usize> = deps.iter().map(Vec::len).collect();
    let ready: BinaryHeap<(u64, usize)> = (0..n)
        .filter(|&i| pending[i] == 0)
        .map(|i| (priority[i], i))
        .collect();
    let state = Mutex::new(State {
        ready,
        pending,
        running: 0,
        left: n,
    });
    let cv = Condvar::new();
    // The workers are rayon's threads, which outlive the build: a warm daemon's builds reuse them
    // instead of starting `jobs` threads each (spec 030 FR17: every exiting thread leaves its
    // allocator heap behind, and with `available_parallelism` threads per build the daemon grew
    // by megabytes a request). No job uses rayon itself, so workers waiting on `cv` never hold
    // up work they wait for.
    rayon::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|_| {
                loop {
                    let i = {
                        let mut st = state.lock().unwrap();
                        loop {
                            if let Some((_, i)) = st.ready.pop() {
                                st.running += 1;
                                break i;
                            }
                            if st.left == 0 || st.running == 0 {
                                // Done, or nothing running and nothing ready (a cycle).
                                cv.notify_all();
                                return;
                            }
                            st = cv.wait(st).unwrap();
                        }
                    };
                    job(i);
                    let mut st = state.lock().unwrap();
                    st.running -= 1;
                    st.left -= 1;
                    for &r in &rdeps[i] {
                        st.pending[r] -= 1;
                        if st.pending[r] == 0 {
                            st.ready.push((priority[r], r));
                        }
                    }
                    cv.notify_all();
                }
            });
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    #[test]
    fn runs_in_dependency_order() {
        // 0 <- 1 <- 3, 0 <- 2 <- 3
        let deps = vec![vec![], vec![0], vec![0], vec![1, 2]];
        let prio = critical_path(&deps, &[1, 1, 5, 1]);
        assert_eq!(prio, vec![7, 2, 6, 1]);
        let order = Mutex::new(Vec::new());
        run(&deps, &prio, 4, |i| order.lock().unwrap().push(i));
        let order = order.into_inner().unwrap();
        let pos = |x| order.iter().position(|&y| y == x).unwrap();
        assert_eq!(order.len(), 4);
        assert!(pos(0) < pos(1) && pos(0) < pos(2) && pos(1) < pos(3) && pos(2) < pos(3));
    }

    /// spec 030 FR17: a build's jobs run on rayon's threads, which outlive it (none started per
    /// build, so a warm daemon's memory does not grow with its builds' threads). The threads two
    /// builds use may differ (a pool of many idle threads hands a build's workers to any of them),
    /// but every one is a thread of rayon's global pool.
    #[test]
    fn builds_reuse_their_worker_threads() {
        let deps: Vec<Vec<usize>> = vec![vec![]; 64];
        let prio = vec![0; 64];
        let pool = rayon::current_num_threads();
        for _ in 0..2 {
            let outside = Mutex::new(0usize);
            run(&deps, &prio, 4, |_| {
                if rayon::current_thread_index().is_none() {
                    *outside.lock().unwrap() += 1;
                }
                std::thread::sleep(std::time::Duration::from_millis(1));
            });
            assert_eq!(
                outside.into_inner().unwrap(),
                0,
                "a job ran on a thread outside rayon's pool"
            );
        }
        assert_eq!(rayon::current_num_threads(), pool, "the pool grew");
    }

    #[test]
    fn cycle_terminates() {
        let deps = vec![vec![1], vec![0], vec![]];
        let ran = Mutex::new(Vec::new());
        run(&deps, &[0, 0, 0], 2, |i| ran.lock().unwrap().push(i));
        assert_eq!(ran.into_inner().unwrap(), vec![2]);
    }
}
