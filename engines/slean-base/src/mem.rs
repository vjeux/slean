//! The machine's memory as a process may use it: its total and what is available, under the
//! limits of the process's cgroup (v2) and its ancestors. Std only.

/// The bytes the machine has available (`MemAvailable`) or, when less, the room under the
/// memory limits of the process's cgroup and its ancestors (cgroup v2: `memory.max` less
/// `memory.current`); `None` when neither is known.
pub fn available() -> Option<u64> {
    let machine = meminfo("MemAvailable:");
    let cgroup = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| cgroup_room(&s, &|p| std::fs::read_to_string(p).ok()));
    match (machine, cgroup) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// spec 044 FR35: a process's anonymous memory, resident or swapped out, in KiB: `RssAnon` plus
/// `VmSwap` of its `/proc/<pid>/status` text `status`; `None` without `RssAnon`. Swapped pages
/// are still the process's: a budget reading `RssAnon` alone let a Lake process whose cold pages
/// the kernel had swapped out take sessions on, past twice its budget.
pub fn anon_kib(status: &str) -> Option<u64> {
    let field = |name: &str| {
        status
            .lines()
            .find_map(|l| l.strip_prefix(name)?.strip_prefix(':'))
            .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())
    };
    Some(field("RssAnon")? + field("VmSwap").unwrap_or(0))
}

/// [`anon_kib`] of the process `pid` (`None`: this one), in MiB.
pub fn process_anon_mib(pid: Option<u32>) -> Option<u64> {
    let path = pid.map_or_else(
        || "/proc/self/status".to_string(),
        |p| format!("/proc/{p}/status"),
    );
    anon_kib(&std::fs::read_to_string(path).ok()?).map(|k| k >> 10)
}

/// The machine's memory in bytes (`MemTotal`), or, when less, the tightest `memory.max` of the
/// process's cgroup and its ancestors; `None` when neither is known.
pub fn total() -> Option<u64> {
    let machine = meminfo("MemTotal:");
    let cgroup = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| cgroup_limit(&s, &|p| std::fs::read_to_string(p).ok()));
    match (machine, cgroup) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// A /proc/meminfo field in bytes.
fn meminfo(field: &str) -> Option<u64> {
    let s = std::fs::read_to_string("/proc/meminfo").ok()?;
    let line = s.lines().find(|l| l.starts_with(field))?;
    let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kb.saturating_mul(1024))
}

/// The cgroup v2 path in `proc_cgroup` (the contents of `/proc/self/cgroup`) and each of its
/// ancestors, as directories under /sys/fs/cgroup, the deepest first.
fn cgroup_dirs(proc_cgroup: &str) -> Option<Vec<String>> {
    let path = proc_cgroup
        .lines()
        .find_map(|l| l.strip_prefix("0::"))?
        .trim_end_matches('/');
    let mut dirs = Vec::new();
    let mut p = path;
    loop {
        dirs.push(format!("/sys/fs/cgroup{p}"));
        match p.rfind('/') {
            Some(i) if !p.is_empty() => p = &p[..i],
            _ => break,
        }
    }
    Some(dirs)
}

/// The room under the memory limits of the cgroup v2 path in `proc_cgroup` and its ancestors,
/// their files read with `read`.
pub fn cgroup_room(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    let num = |p: String| read(&p).and_then(|s| s.trim().parse::<u64>().ok());
    cgroup_dirs(proc_cgroup)?
        .into_iter()
        .filter_map(|dir| {
            let max = num(format!("{dir}/memory.max"))?;
            let current = num(format!("{dir}/memory.current"))?;
            Some(max.saturating_sub(current))
        })
        .min()
}

/// The tightest memory limit (`memory.max`) of the cgroup v2 path in `proc_cgroup` and its
/// ancestors, their files read with `read`.
pub fn cgroup_limit(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    cgroup_dirs(proc_cgroup)?
        .into_iter()
        .filter_map(|dir| read(&format!("{dir}/memory.max")).and_then(|s| s.trim().parse().ok()))
        .min()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn files(p: &str) -> Option<String> {
        Some(
            match p {
                "/sys/fs/cgroup/a/memory.max" => "1000",
                "/sys/fs/cgroup/a/memory.current" => "400",
                "/sys/fs/cgroup/a/b/memory.max" => "max",
                "/sys/fs/cgroup/a/b/memory.current" => "300",
                "/sys/fs/cgroup/memory.max" => "10000",
                "/sys/fs/cgroup/memory.current" => "1000",
                _ => return None,
            }
            .to_string(),
        )
    }

    /// spec 014 FR28: the room under a cgroup's limits is the least over it and its ancestors
    /// that have one.
    #[test]
    fn the_room_of_a_cgroup_is_its_tightest_ancestors() {
        assert_eq!(cgroup_room("0::/a/b\n", &files), Some(600));
        assert_eq!(cgroup_room("0::/\n", &files), Some(9000));
        assert_eq!(cgroup_room("1:memory:/x\n", &files), None);
    }

    /// spec 044 FR35: a process's anonymous memory counts its swapped-out pages.
    #[test]
    fn a_processs_anonymous_memory_counts_what_is_swapped_out() {
        let status = "Name:\tlake\nVmRSS:\t 9000 kB\nRssAnon:\t 5000 kB\nVmSwap:\t 3000 kB\n";
        assert_eq!(anon_kib(status), Some(8000));
        assert_eq!(anon_kib("RssAnon:\t 5000 kB\n"), Some(5000));
        assert_eq!(anon_kib("VmSwap:\t 3000 kB\n"), None);
        assert!(process_anon_mib(None).is_some());
    }

    /// spec 031 FR104: a cgroup's limit is the least `memory.max` over it and its ancestors.
    #[test]
    fn the_limit_of_a_cgroup_is_its_tightest_ancestors() {
        assert_eq!(cgroup_limit("0::/a/b\n", &files), Some(1000));
        assert_eq!(cgroup_limit("0::/\n", &files), Some(10000));
        assert_eq!(cgroup_limit("1:memory:/x\n", &files), None);
    }
}

/// A process-wide structure's own memory: its name and how many bytes it holds now.
pub type Footprint = (&'static str, fn() -> usize);

fn footprints_registry() -> &'static std::sync::Mutex<Vec<Footprint>> {
    static R: std::sync::Mutex<Vec<Footprint>> = std::sync::Mutex::new(Vec::new());
    &R
}

/// Registers a process-wide structure's footprint (once per name), reported by
/// `SLEAN_LOG=import-census` with slean's other maps: for crates the census cannot name.
pub fn register_footprint(name: &'static str, bytes: fn() -> usize) {
    let mut r = footprints_registry()
        .lock()
        .unwrap_or_else(|p| p.into_inner());
    if !r.iter().any(|(n, _)| *n == name) {
        r.push((name, bytes));
    }
}

/// The registered structures and the bytes each holds now, in the order they were registered.
pub fn footprints() -> Vec<(&'static str, usize)> {
    let r: Vec<Footprint> = footprints_registry()
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .clone();
    r.into_iter().map(|(n, f)| (n, f())).collect()
}
