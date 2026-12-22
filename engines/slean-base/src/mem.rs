//! The machine's memory as a process may use it: its total and what is available, under the
//! limits of the process's cgroup (v2, or v1's memory hierarchy) and its ancestors. Std only:
//! Linux's files (elsewhere, unknown).

/// The bytes the machine has available (`MemAvailable`) or, when less, the room under the
/// memory limits of the process's cgroup and its ancestors ([`cgroup_room`]); `None` when neither is
/// known.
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

/// The process's resident memory in bytes (`VmRSS` of `/proc/self/status`), where it is known.
pub fn resident() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmRSS:"))?;
    let kib: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kib.saturating_mul(1024))
}

/// Of the process `pid`: the anonymous memory it has resident, in bytes, and the processor time it took so
/// far. (Swapped out memory isn't counted, which [`process_anon_mib`] reads the longer `status` for.)
pub fn process_use(pid: u32) -> Option<(u64, std::time::Duration)> {
    let statm = std::fs::read_to_string(format!("/proc/{pid}/statm")).ok()?;
    let mut pages = statm.split(' ').skip(1).map(|n| n.trim().parse::<u64>());
    let (resident, of_files) = (pages.next()?.ok()?, pages.next()?.ok()?);
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // (its name, in parentheses, may hold anything)
    let mut fields = stat.rsplit_once(')')?.1.split_ascii_whitespace().skip(11);
    let mut ticks = || fields.next()?.parse::<u64>().ok();
    let ticks = ticks()? + ticks()?;
    // (what Linux tells programs is in 4 KiB pages and hundredths of a second on the machines slean has builds for)
    Some((
        resident.saturating_sub(of_files) * 4096,
        std::time::Duration::from_millis(ticks * 10),
    ))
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

/// The bytes the system can still swap out for this process (`SwapFree`, or less under the limits of its cgroup
/// and its ancestors): 0 when that isn't known.
pub fn swap_free() -> u64 {
    let cgroup = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| cgroup_swap(&s, &|p| std::fs::read_to_string(p).ok()));
    let machine = meminfo("SwapFree:").unwrap_or(0);
    cgroup.map_or(machine, |c| c.min(machine))
}

/// A /proc/meminfo field in bytes.
fn meminfo(field: &str) -> Option<u64> {
    let s = std::fs::read_to_string("/proc/meminfo").ok()?;
    let line = s.lines().find(|l| l.starts_with(field))?;
    let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kb.saturating_mul(1024))
}

/// The process's cgroups in `proc_cgroup` (the contents of `/proc/self/cgroup`) that may hold a
/// memory controller, each with its ancestors as directories, the deepest first, and the names of
/// the files holding their limit and their use: cgroup v2's (`0::/path` under /sys/fs/cgroup:
/// `memory.max`, `memory.current`) and cgroup v1's memory hierarchy (`N:memory:/path` under
/// /sys/fs/cgroup/memory: `memory.limit_in_bytes`, `memory.usage_in_bytes`), both on a hybrid host,
/// whose v2 hierarchy may have no memory controller while v1's holds the limit.
fn cgroup_dirs(proc_cgroup: &str) -> Vec<(Vec<String>, &'static str, &'static str)> {
    let v2 = proc_cgroup
        .lines()
        .find_map(|l| l.strip_prefix("0::"))
        .map(|p| ("/sys/fs/cgroup", p, "memory.max", "memory.current"));
    let v1 = proc_cgroup
        .lines()
        .find_map(|l| {
            let mut f = l.splitn(3, ':');
            let (_, controllers, path) = (f.next()?, f.next()?, f.next()?);
            controllers
                .split(',')
                .any(|c| c == "memory")
                .then_some(path)
        })
        .map(|p| {
            (
                "/sys/fs/cgroup/memory",
                p,
                "memory.limit_in_bytes",
                "memory.usage_in_bytes",
            )
        });
    [v2, v1]
        .into_iter()
        .flatten()
        .map(|(root, path, limit, usage)| {
            let mut dirs = Vec::new();
            let mut p = path.trim_end_matches('/');
            loop {
                dirs.push(format!("{root}{p}"));
                match p.rfind('/') {
                    Some(i) if !p.is_empty() => p = &p[..i],
                    _ => break,
                }
            }
            (dirs, limit, usage)
        })
        .collect()
}

/// The room under the memory limits of the process's cgroups in `proc_cgroup` and their
/// ancestors ([`cgroup_dirs`]), their files read with `read`: the least of those that have one. The
/// pages of files count in a cgroup's use, but the system takes them back when it needs memory: they are
/// room, as in `MemAvailable`.
pub fn cgroup_room(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    let num = |p: String| read(&p).and_then(|s| s.trim().parse::<u64>().ok());
    let of_files = |dir: &str| {
        let stat = read(&format!("{dir}/memory.stat")).unwrap_or_default();
        let field = |name: &str| {
            let mut fields = stat.lines().filter_map(|l| l.split_once(' '));
            fields.find(|f| f.0 == name)?.1.trim().parse::<u64>().ok()
        };
        // (v1's fields of these names leave out the cgroups below, its `total_` ones don't)
        let of = |name: &str| field(&format!("total_{name}")).or_else(|| field(name));
        of("active_file").unwrap_or(0) + of("inactive_file").unwrap_or(0)
    };
    cgroup_dirs(proc_cgroup)
        .into_iter()
        .flat_map(|(dirs, limit, usage)| {
            dirs.into_iter()
                .filter_map(|dir| {
                    let max = num(format!("{dir}/{limit}"))?;
                    let current = num(format!("{dir}/{usage}"))?;
                    let current = current.saturating_sub(of_files(&dir));
                    Some(max.saturating_sub(current))
                })
                .collect::<Vec<_>>()
        })
        .min()
}

/// What the limits on swap of the process's cgroups in `proc_cgroup` and their ancestors leave (cgroup v2's
/// `memory.swap.max` less `memory.swap.current`), their files read with `read`: the least of those that
/// have one.
fn cgroup_swap(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    let num = |p: String| read(&p).and_then(|s| s.trim().parse::<u64>().ok());
    let dirs = cgroup_dirs(proc_cgroup).into_iter().flat_map(|c| c.0);
    dirs.filter_map(|dir| {
        let max = num(format!("{dir}/memory.swap.max"))?;
        Some(max.saturating_sub(num(format!("{dir}/memory.swap.current"))?))
    })
    .min()
}

/// The tightest memory limit of the process's cgroups in `proc_cgroup` and their ancestors
/// ([`cgroup_dirs`]), their files read with `read`.
pub fn cgroup_limit(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    cgroup_dirs(proc_cgroup)
        .into_iter()
        .flat_map(|(dirs, limit, _)| {
            dirs.into_iter()
                .filter_map(|dir| {
                    read(&format!("{dir}/{limit}")).and_then(|s| s.trim().parse().ok())
                })
                .collect::<Vec<_>>()
        })
        .min()
}

/// What reads the process's memory in the interpreter's calls, under the limit `lean -M` sets
/// (spec 014 FR31): the runtime's, which the interpreter does not depend on.
static INTERPRETER_CHECK: crate::sync::OnceLock<fn()> = crate::sync::OnceLock::new();

/// Sets [`interpreter_check`].
pub fn set_interpreter_check(check: fn()) {
    INTERPRETER_CHECK.get_or_init(|| check);
}

/// What an interpreted call runs under a limit on the process's memory; `None` without one.
#[inline]
pub fn interpreter_check() -> Option<fn()> {
    INTERPRETER_CHECK.get().copied()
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
                "/sys/fs/cgroup/memory/v1/memory.limit_in_bytes" => "2000",
                "/sys/fs/cgroup/memory/v1/memory.usage_in_bytes" => "500",
                "/sys/fs/cgroup/memory/memory.limit_in_bytes" => "9223372036854771712",
                "/sys/fs/cgroup/memory/memory.usage_in_bytes" => "7000",
                "/sys/fs/cgroup/f/memory.max" => "1000",
                "/sys/fs/cgroup/f/memory.current" => "900",
                "/sys/fs/cgroup/f/memory.stat" => {
                    "anon 200\nfile 650\nshmem 50\ninactive_file 400\nactive_file 200\n"
                }
                "/sys/fs/cgroup/f/memory.swap.max" => "80",
                "/sys/fs/cgroup/f/memory.swap.current" => "30",
                "/sys/fs/cgroup/memory/f/memory.limit_in_bytes" => "2000",
                "/sys/fs/cgroup/memory/f/memory.usage_in_bytes" => "1900",
                "/sys/fs/cgroup/memory/f/memory.stat" => {
                    "inactive_file 10\nactive_file 10\ntotal_inactive_file 300\ntotal_active_file 500\n"
                }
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
        assert_eq!(cgroup_room("1:cpuset:/x\n", &files), None);
    }

    /// spec 010 FR58: cgroup v1's memory hierarchy counts too (its root's limit, unset, the
    /// largest number), also on a hybrid host whose v2 hierarchy holds no memory controller.
    #[test]
    fn cgroup_v1_memory_limits_count_too() {
        assert_eq!(cgroup_room("0::/none\n4:memory:/v1\n", &files), Some(1500));
        assert_eq!(cgroup_limit("0::/none\n4:memory:/v1\n", &files), Some(2000));
        assert_eq!(cgroup_room("4:cpu,memory:/v1\n", &files), Some(1500));
        assert_eq!(
            cgroup_limit("4:memory:/v1\n1:cpuset:/\n", &files),
            Some(2000)
        );
    }

    /// spec 044 FR52: the pages of files a cgroup holds are room in it, which the system takes back;
    /// what may still be swapped out is what its limit leaves.
    #[test]
    fn the_pages_of_files_are_room_in_a_cgroup() {
        assert_eq!(cgroup_room("0::/f\n", &files), Some(700));
        assert_eq!(cgroup_room("4:memory:/f\n", &files), Some(900));
        assert_eq!(cgroup_swap("0::/f\n", &files), Some(50));
        assert_eq!(cgroup_swap("0::/a/b\n", &files), None);
    }

    /// spec 044 FR35: a process's anonymous memory counts its swapped-out pages.
    #[test]
    fn a_processs_anonymous_memory_counts_what_is_swapped_out() {
        let status = "Name:\tlake\nVmRSS:\t 9000 kB\nRssAnon:\t 5000 kB\nVmSwap:\t 3000 kB\n";
        assert_eq!(anon_kib(status), Some(8000));
        assert_eq!(anon_kib("RssAnon:\t 5000 kB\n"), Some(5000));
        assert_eq!(anon_kib("VmSwap:\t 3000 kB\n"), None);
        assert!(process_anon_mib(None).is_some());
        let (held, _) = process_use(std::process::id()).unwrap();
        assert!(held > 0 && held >> 20 <= process_anon_mib(None).unwrap() + 1);
    }

    /// spec 031 FR104: a cgroup's limit is the least `memory.max` over it and its ancestors.
    #[test]
    fn the_limit_of_a_cgroup_is_its_tightest_ancestors() {
        assert_eq!(cgroup_limit("0::/a/b\n", &files), Some(1000));
        assert_eq!(cgroup_limit("0::/\n", &files), Some(10000));
        assert_eq!(cgroup_limit("1:cpuset:/x\n", &files), None);
    }
}

/// A process-wide structure's own memory: its name and how many bytes it holds now.
pub type Footprint = (&'static str, fn() -> usize);

fn footprints_registry() -> &'static crate::sync::Mutex<Vec<Footprint>> {
    static R: crate::sync::Mutex<Vec<Footprint>> = crate::sync::Mutex::new(Vec::new());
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
