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
    /// Worker threads started, and those waiting for a node.
    workers: usize,
    idle: usize,
}

/// Runs `job` on every node with at most `jobs` worker threads, respecting `deps` (node `i` runs
/// after every node in `deps[i]`). Nodes in a cycle never run.
///
/// A worker starts only when a node is ready and every worker is busy, as Lean's task manager
/// grows Lake's pool: a thread costs its allocator heaps (~2 MB once it has run anything), and a
/// pool of `available_parallelism` threads started up front cost 330 MB on a 192-core machine for
/// a no-op (kernel-perf, Dec 14: `lake` at 318-336 MB against stock's 176 on lean-bench's
/// 40-module `ModulePkg`). Workers end with the run; the heaps of exited threads are adopted by
/// the next ones (slean-rt-core's allocator), so a warm daemon's repeated builds do not grow
/// (spec 030 FR17).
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
    let jobs = jobs.max(1);
    let first = ready.len().clamp(1, jobs);
    let state = Mutex::new(State {
        ready,
        pending,
        running: 0,
        left: n,
        workers: first,
        idle: 0,
    });
    let cv = Condvar::new();
    let shared = Shared {
        state: &state,
        cv: &cv,
        rdeps: &rdeps,
        priority,
        jobs,
        job: &job,
    };
    std::thread::scope(|s| {
        for _ in 0..first {
            s.spawn(move || shared.work(s));
        }
    });
}

/// What [`run`]'s workers share.
#[derive(Clone, Copy)]
struct Shared<'a> {
    state: &'a Mutex<State>,
    cv: &'a Condvar,
    rdeps: &'a [Vec<usize>],
    priority: &'a [u64],
    jobs: usize,
    job: &'a (dyn Fn(usize) + Sync),
}

impl<'a> Shared<'a> {
    /// A worker: runs ready nodes until none is left (or the rest wait on a cycle), starting
    /// workers for the nodes its own finished one made ready when every worker is busy.
    fn work<'scope>(self, s: &'scope std::thread::Scope<'scope, 'a>) {
        loop {
            let i = {
                let mut st = self.state.lock().unwrap();
                loop {
                    if let Some((_, i)) = st.ready.pop() {
                        st.running += 1;
                        break i;
                    }
                    if st.left == 0 || st.running == 0 {
                        // Done, or nothing running and nothing ready (a cycle).
                        self.cv.notify_all();
                        return;
                    }
                    st.idle += 1;
                    st = self.cv.wait(st).unwrap();
                    st.idle -= 1;
                }
            };
            (self.job)(i);
            let more = {
                let mut st = self.state.lock().unwrap();
                st.running -= 1;
                st.left -= 1;
                for &r in &self.rdeps[i] {
                    st.pending[r] -= 1;
                    if st.pending[r] == 0 {
                        st.ready.push((self.priority[r], r));
                    }
                }
                // This worker takes one ready node and each idle one another: start workers for
                // the rest, up to `jobs`.
                let wanted = st.ready.len().saturating_sub(1 + st.idle);
                let more = wanted.min(self.jobs - st.workers);
                st.workers += more;
                self.cv.notify_all();
                more
            };
            for _ in 0..more {
                s.spawn(move || self.work(s));
            }
        }
    }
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

    /// A worker starts only when a node is ready and every worker is busy, up to `jobs`: a chain
    /// runs on one thread, independent nodes on at most `jobs`, a fan-out after a chain on the
    /// workers it needs then (a 192-core machine's no-op started 192 threads before: 330 MB of
    /// `lake`'s memory).
    #[test]
    fn workers_start_as_nodes_become_ready() {
        let threads = |deps: &[Vec<usize>], jobs: usize| {
            let seen = Mutex::new(std::collections::HashSet::new());
            let prio = vec![0; deps.len()];
            run(deps, &prio, jobs, |_| {
                seen.lock().unwrap().insert(std::thread::current().id());
                std::thread::sleep(std::time::Duration::from_millis(2));
            });
            seen.into_inner().unwrap().len()
        };
        let chain: Vec<Vec<usize>> = (0..16)
            .map(|i| if i == 0 { vec![] } else { vec![i - 1] })
            .collect();
        assert_eq!(threads(&chain, 8), 1, "a chain needs one worker");
        let wide: Vec<Vec<usize>> = vec![vec![]; 64];
        let w = threads(&wide, 4);
        assert!(
            (1..=4).contains(&w),
            "64 independent nodes, 4 jobs: {w} workers"
        );
        let mut fan: Vec<Vec<usize>> = (0..4)
            .map(|i| if i == 0 { vec![] } else { vec![i - 1] })
            .collect();
        fan.extend((0..12).map(|_| vec![3]));
        let f = threads(&fan, 6);
        assert!(
            (2..=6).contains(&f),
            "a fan-out of 12 after a chain, 6 jobs: {f} workers"
        );
    }

    #[test]
    fn cycle_terminates() {
        let deps = vec![vec![1], vec![0], vec![]];
        let ran = Mutex::new(Vec::new());
        run(&deps, &[0, 0, 0], 2, |i| ran.lock().unwrap().push(i));
        assert_eq!(ran.into_inner().unwrap(), vec![2]);
    }
}
