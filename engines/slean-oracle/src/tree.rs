//! spec 004 FR49: a run's whole process tree, as `/proc` shows it (Linux): its descendants and
//! the process groups they lead. The session server a `lean` starts (spec 044 FR23) leads a group
//! of its own and outlives the `lean` that started it, so the work it serves (its sessions) is
//! found by its group, not by its parent.

use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

/// A process: its pid, its parent's and its process group's (`/proc/<pid>/stat` fields 1, 4, 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub pid: i32,
    pub ppid: i32,
    pub pgid: i32,
}

/// The [`Row`] of a `/proc/<pid>/stat` text.
pub fn row_of(stat: &str) -> Option<Row> {
    let (head, rest) = stat.rsplit_once(')')?;
    let pid = head.split_whitespace().next()?.parse().ok()?;
    // After the command name's closing parenthesis: state, the parent's pid, the group's.
    let mut f = rest.split_whitespace().skip(1);
    let ppid = f.next()?.parse().ok()?;
    let pgid = f.next()?.parse().ok()?;
    Some(Row { pid, ppid, pgid })
}

/// Every process's [`Row`], from one pass over `/proc`.
pub fn scan() -> Vec<Row> {
    let mut out = vec![];
    for e in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(pid) = e.file_name().to_str().and_then(|s| s.parse::<i32>().ok()) else {
            continue;
        };
        if let Some(row) = std::fs::read_to_string(format!("/proc/{pid}/stat"))
            .ok()
            .as_deref()
            .and_then(row_of)
        {
            out.push(row);
        }
    }
    out
}

/// Every process's children, by parent pid.
pub fn children_by_parent() -> HashMap<i32, Vec<i32>> {
    let mut m: HashMap<i32, Vec<i32>> = HashMap::new();
    for r in scan() {
        m.entry(r.ppid).or_default().push(r.pid);
    }
    m
}

/// The processes of `root`'s tree among `rows`: `root`, its descendants, and every member of a
/// group one of them leads apart from `root`'s own (`groups`, which keeps the groups seen in
/// earlier scans, so a server whose starter exited is still followed).
pub fn members(rows: &[Row], root: i32, groups: &mut BTreeSet<i32>) -> Vec<i32> {
    let mut children: HashMap<i32, Vec<&Row>> = HashMap::new();
    for r in rows {
        children.entry(r.ppid).or_default().push(r);
    }
    let root_group = rows.iter().find(|r| r.pid == root).map(|r| r.pgid);
    let mut out: BTreeSet<i32> = BTreeSet::new();
    let mut todo = vec![root];
    while let Some(p) = todo.pop() {
        if !out.insert(p) {
            continue;
        }
        for c in children.get(&p).into_iter().flatten() {
            if c.pgid == c.pid && Some(c.pgid) != root_group {
                groups.insert(c.pgid);
            }
            todo.push(c.pid);
        }
    }
    for r in rows {
        if groups.contains(&r.pgid) && out.insert(r.pid) {
            // A group member's own descendants (a run the server forked) are in its group too,
            // unless they lead one: follow them.
            todo.push(r.pid);
        }
    }
    while let Some(p) = todo.pop() {
        for c in children.get(&p).into_iter().flatten() {
            if c.pgid == c.pid {
                groups.insert(c.pgid);
            }
            if out.insert(c.pid) {
                todo.push(c.pid);
            }
        }
    }
    out.into_iter().collect()
}

/// A process's CPU time (user and system, its waited-for children's included) and major faults,
/// from `/proc/<pid>/stat` (fields 14-17 in clock ticks, 12-13).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Times {
    pub user_ticks: u64,
    pub sys_ticks: u64,
    pub major_faults: u64,
}

/// [`Times`] from a `/proc/<pid>/stat` text.
pub fn times_of(stat: &str) -> Option<Times> {
    // The command name (field 2) is parenthesized and may hold spaces: count after it.
    let (_, rest) = stat.rsplit_once(')')?;
    let f: Vec<u64> = rest
        .split_whitespace()
        .map(|x| x.parse::<u64>().unwrap_or(0))
        .collect();
    // `rest` starts at field 3.
    let at = |n: usize| f.get(n - 3).copied();
    Some(Times {
        user_ticks: at(14)? + at(16)?,
        sys_ticks: at(15)? + at(17)?,
        major_faults: at(12)? + at(13)?,
    })
}

/// A process's [`Times`] (zero once it is gone).
pub fn times(pid: i32) -> Times {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .ok()
        .as_deref()
        .and_then(times_of)
        .unwrap_or_default()
}

/// The `Pss_Anon:` of a `/proc/<pid>/smaps_rollup` text, in KiB: the process's share of the
/// anonymous memory it maps (a page shared by n processes counts 1/n in each, so a tree's sum is
/// the memory it holds, the pages a fork shares counted once).
pub fn pss_anon_of(rollup: &str) -> Option<u64> {
    rollup
        .lines()
        .find_map(|l| l.strip_prefix("Pss_Anon:"))
        .and_then(|v| v.split_whitespace().next())
        .and_then(|n| n.parse().ok())
}

/// A process's `Pss_Anon` (KiB), when it is still there.
pub fn pss_anon_kb(pid: i32) -> Option<u64> {
    std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup"))
        .ok()
        .as_deref()
        .and_then(pss_anon_of)
}

/// What a watched tree used: its peak summed `Pss_Anon` (KiB) and the CPU time of the groups it
/// started (seconds), which its root's own resource usage does not hold: they were never its
/// children to wait for.
#[derive(Clone, Debug, Default)]
pub struct Used {
    pub pss_anon_kb: u64,
    pub groups_user_s: f64,
    pub groups_sys_s: f64,
    pub groups: BTreeSet<i32>,
}

/// How often a watch samples the tree.
pub const SAMPLE: Duration = Duration::from_millis(100);

/// A thread sampling a run's tree every [`SAMPLE`] until [`Watch::finish`].
pub struct Watch {
    stop: Arc<AtomicBool>,
    handle: std::thread::JoinHandle<(u64, BTreeSet<i32>)>,
    root: i32,
}

impl Watch {
    pub fn start(root: i32) -> Watch {
        let stop = Arc::new(AtomicBool::new(false));
        let flag = stop.clone();
        let handle = std::thread::spawn(move || {
            let (mut peak, mut groups) = (0u64, BTreeSet::new());
            loop {
                let sum: u64 = members(&scan(), root, &mut groups)
                    .into_iter()
                    .filter_map(pss_anon_kb)
                    .sum();
                peak = peak.max(sum);
                if flag.load(Ordering::Relaxed) {
                    return (peak, groups);
                }
                std::thread::sleep(SAMPLE);
            }
        });
        Watch { stop, handle, root }
    }

    /// The tree's use once its root exited (before it is reaped, so that its last sample still
    /// sees the groups it started): the peak, and the CPU time of the groups' members.
    pub fn finish(self) -> Used {
        self.stop.store(true, Ordering::Relaxed);
        let (peak, mut groups) = self.handle.join().unwrap_or_default();
        let rows = scan();
        members(&rows, self.root, &mut groups);
        let tick = ticks_per_second();
        let (mut user, mut sys) = (0u64, 0u64);
        for r in rows.iter().filter(|r| groups.contains(&r.pgid)) {
            let t = times(r.pid);
            user += t.user_ticks;
            sys += t.sys_ticks;
        }
        Used {
            pss_anon_kb: peak,
            groups_user_s: user as f64 / tick,
            groups_sys_s: sys as f64 / tick,
            groups,
        }
    }
}

/// `/proc`'s clock ticks per second: USER_HZ, which Linux fixes at 100 for user space.
pub fn ticks_per_second() -> f64 {
    100.0
}

/// Ends what a watched run started and left running: every session server whose socket is in
/// `runtime` (the run's own `XDG_RUNTIME_DIR/slean`) is asked to shut down, then each of
/// `groups` gets SIGTERM and, after 5 s, SIGKILL. Linux's, as the watched runs are (session
/// servers and process groups being Unix's).
#[cfg(target_os = "linux")]
pub fn end(runtime: &Path, groups: &BTreeSet<i32>) {
    use std::io::{BufRead, BufReader, Write};
    for e in std::fs::read_dir(runtime).into_iter().flatten().flatten() {
        let p = e.path();
        if p.extension().is_some_and(|x| x == "sock")
            && let Ok(mut c) = std::os::unix::net::UnixStream::connect(&p)
        {
            let _ = c.set_read_timeout(Some(Duration::from_secs(5)));
            let _ = writeln!(c, "{{\"shutdown\": true}}");
            let _ = BufReader::new(c).read_line(&mut String::new());
        }
    }
    use nix::sys::signal::{Signal, killpg};
    use nix::unistd::Pid;
    for &g in groups {
        let _ = killpg(Pid::from_raw(g), Signal::SIGTERM);
    }
    let alive = |g: i32| killpg(Pid::from_raw(g), None).is_ok();
    let until = std::time::Instant::now() + Duration::from_secs(5);
    while groups.iter().any(|&g| alive(g)) && std::time::Instant::now() < until {
        std::thread::sleep(Duration::from_millis(50));
    }
    for &g in groups {
        let _ = killpg(Pid::from_raw(g), Signal::SIGKILL);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR49: a process's parent and group come from its stat line, whatever its name.
    #[test]
    fn rows_read_the_parent_and_the_group() {
        assert_eq!(
            row_of("4242 (lean (fork) x) S 17 4200 4200 0 -1"),
            Some(Row {
                pid: 4242,
                ppid: 17,
                pgid: 4200
            })
        );
        assert_eq!(row_of("4242 (lean) S"), None);
    }

    /// spec 004 FR49: a run's tree holds its descendants and the groups they lead, also once
    /// their leader's parent is gone (the session server outlives the `lean` that started it, its
    /// parent then the system's), and the processes those groups start. Positive control: a process of
    /// another group that is no descendant is not in it.
    #[test]
    fn a_runs_tree_follows_the_groups_it_started() {
        let row = |pid, ppid, pgid| Row { pid, ppid, pgid };
        // 10 the run (its own group), 11 its `lean`, 12 the server 11 started (group 12), 13 a
        // run the server forked, 99 a stranger.
        let while_starting = [
            row(10, 1, 10),
            row(11, 10, 10),
            row(12, 11, 12),
            row(99, 1, 99),
        ];
        let mut groups = BTreeSet::new();
        assert_eq!(members(&while_starting, 10, &mut groups), vec![10, 11, 12]);
        assert_eq!(groups, BTreeSet::from([12]));
        let after = [
            row(10, 1, 10),
            row(12, 1, 12),
            row(13, 12, 12),
            row(14, 13, 12),
            row(99, 1, 99),
        ];
        assert_eq!(members(&after, 10, &mut groups), vec![10, 12, 13, 14]);
    }

    /// spec 004 FR49: `Pss_Anon` is read from a smaps_rollup text, in KiB.
    #[test]
    fn pss_anon_is_read_from_smaps_rollup() {
        let text = "Rss:              1000 kB\nPss:               800 kB\nPss_Anon:          512 kB\nPss_File:          288 kB\n";
        assert_eq!(pss_anon_of(text), Some(512));
        assert_eq!(pss_anon_of("Rss: 1 kB\n"), None);
        // This process maps anonymous memory of its own.
        assert!(pss_anon_kb(std::process::id() as i32).is_some_and(|k| k > 0));
    }
}
