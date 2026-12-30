//! spec 010 FR78: how much memory there is, for whoever sizes work by it, and how much a process holds. One answer each,
//! from slean-os on every system, under the limits of the process's cgroup (Linux: v2, or v1's memory hierarchy) and
//! its ancestors.

use crate::sync::Mutex;
use std::time::{Duration, Instant};

/// The bytes that this process and those beside it can still have: what the machine has available or, where that is less,
/// the room under the memory limits of the process's cgroup and its ancestors (`memory.max` less `memory.current`).
pub fn available() -> u64 {
    let room = cgroup().and_then(|c| cgroup_room(&c, &read));
    slean_os::memory().available.min(room.unwrap_or(u64::MAX))
}

/// The machine's memory in bytes, or, where that is less, the tightest limit of the process's cgroup and its ancestors.
pub fn total() -> u64 {
    let limit = cgroup().and_then(|c| cgroup_limit(&c, &read));
    slean_os::memory().total.min(limit.unwrap_or(u64::MAX))
}

/// What this process holds.
pub fn held() -> slean_os::Held {
    // (a system that doesn't say: nothing that a limit could be compared with)
    let unknown = slean_os::Held {
        resident: 0,
        most: 0,
        own: 0,
    };
    slean_os::held(None).unwrap_or(unknown)
}

/// spec 010 FR93: whether this process has so many of the mappings that the system allows it that the next module had better be another process's. Its threads
/// have half of them (a thread has two and about one more in its heap), or all that it has are 15 of 16, whatever they are.
pub fn few_mappings_left() -> bool {
    // When they were last counted, and what came out: 60,000 take 12 ms, and there are 4,000 left where it says so.
    static LAST: Mutex<Option<(Instant, bool)>> = Mutex::new(None);
    let Some((threads, _)) = slean_os::threads_and_most_mappings() else {
        return false;
    };
    let most = most_mappings();
    if threads.saturating_mul(3) > most / 2 {
        return true;
    }
    let mut last = LAST.lock().unwrap_or_else(|e| e.into_inner());
    match *last {
        Some((at, few)) if at.elapsed() < Duration::from_secs(1) => few,
        _ => {
            let few = has_nearly_all(most);
            *last = Some((Instant::now(), few));
            few
        }
    }
}

/// Whether the process has 15 of 16 mappings, of `most` that it may have.
fn has_nearly_all(most: usize) -> bool {
    slean_os::mappings().is_some_and(|n| n > most / 16 * 15)
}

/// What to say where the system refused a mapping with `e`: it has the same error for a process that has as many as it may and for one that it has no
/// memory for.
pub fn why_not_mapped(e: &std::io::Error) -> String {
    let most = most_mappings();
    match e.kind() == std::io::ErrorKind::OutOfMemory && has_nearly_all(most) {
        true => format!(
            "this system allows a process {most} mappings of memory and files (`vm.max_map_count`), and this one has them all"
        ),
        false => e.to_string(),
    }
}

/// How many mappings the system allows a process (`vm.max_map_count` on Linux, 65,530 where it doesn't say; elsewhere as many as there may be), or
/// `SLEAN_TUNE=mappings-allowed`, for tests.
pub fn most_mappings() -> usize {
    let most = || match slean_os::threads_and_most_mappings() {
        Some((_, most)) => most,
        None if cfg!(target_os = "linux") => 65_530,
        None => usize::MAX,
    };
    crate::tune("mappings-allowed").unwrap_or_else(most)
}

/// What the process `pid` holds, `None` once it is gone.
pub fn held_by(pid: u32) -> Option<slean_os::Held> {
    slean_os::held(Some(pid))
}

/// The cgroups of this process, as Linux lists them.
fn cgroup() -> Option<String> {
    read("/proc/self/cgroup")
}

fn read(path: &str) -> Option<String> {
    std::fs::read_to_string(path).ok()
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
/// ancestors ([`cgroup_dirs`]), their files read with `read`: the least of those that have one. The pages of files that the
/// system keeps for whoever reads them again are room, as they are in what it calls available of the machine's memory.
fn cgroup_room(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    let num = |p: String| read(&p).and_then(|s| s.trim().parse::<u64>().ok());
    cgroup_dirs(proc_cgroup)
        .into_iter()
        .flat_map(|(dirs, limit, usage)| {
            dirs.into_iter()
                .filter_map(|dir| {
                    let max = num(format!("{dir}/{limit}"))?;
                    let current = num(format!("{dir}/{usage}"))?;
                    let files =
                        kept_files(&read(&format!("{dir}/memory.stat")).unwrap_or_default());
                    Some(max.saturating_sub(current.saturating_sub(files)))
                })
                .collect::<Vec<_>>()
        })
        .min()
}

/// How many bytes of files a cgroup keeps, as its `memory.stat` says it. (Version 1 has a number for the cgroup alone, and one with those below it, as its use is
/// counted.)
fn kept_files(stat: &str) -> u64 {
    let of = |name: &str| {
        let line = stat
            .lines()
            .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '));
        line.and_then(|n| n.trim().parse::<u64>().ok())
    };
    let both = |kind: &str| {
        of(&format!("total_{kind}"))
            .or_else(|| of(kind))
            .unwrap_or(0)
    };
    both("inactive_file") + both("active_file")
}

/// The tightest memory limit of the process's cgroups in `proc_cgroup` and their ancestors
/// ([`cgroup_dirs`]), their files read with `read`.
fn cgroup_limit(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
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

/// The same questions as Lean's `Std.Internal.UV.System` has them answered, which asks libuv (its `linux.c`, 1.48): there
/// only the process's own cgroup counts and not those around it, `memory.high` does as well, and 0 is "not known".
pub mod as_libuv {
    use std::io::Read as _;

    pub fn free() -> u64 {
        slean_os::memory().free
    }

    pub fn total() -> u64 {
        slean_os::memory().total
    }

    /// `uv_get_constrained_memory`: elsewhere than on Linux 0, which stands for "unknown".
    pub fn constrained() -> u64 {
        match cfg!(target_os = "linux") {
            true => constrained_by(&start_of),
            false => 0,
        }
    }

    /// `uv_get_available_memory`.
    pub fn available() -> u64 {
        match cfg!(target_os = "linux") {
            true => available_by(&start_of, total(), free()),
            false => free(),
        }
    }

    /// The first bytes of a file, at most as many as asked for: what libuv reads of these files.
    type Start<'a> = &'a dyn Fn(&str, u64) -> Option<String>;

    fn start_of(path: &str, most: u64) -> Option<String> {
        let mut text = Vec::new();
        let file = std::fs::File::open(path).ok()?;
        file.take(most).read_to_end(&mut text).ok()?;
        Some(String::from_utf8_lossy(&text).into_owned())
    }

    fn available_by(start: Start<'_>, total: u64, free: u64) -> u64 {
        let Some(cgroup) = start(CGROUP, 1023) else {
            return 0;
        };
        let constrained = constrained_by(start);
        if constrained == 0 || constrained > total {
            return free;
        }
        let of = |path: &str| number(start, path);
        let current = match cgroup.strip_prefix("0::/") {
            Some(path) => of(&format!("/sys/fs/cgroup/{}/memory.current", line(path))),
            None => {
                let own = memory_controller(&cgroup);
                let own = own.map_or(0, |p| {
                    of(&format!("/sys/fs/cgroup/memory/{p}/memory.usage_in_bytes"))
                });
                match own {
                    0 => of("/sys/fs/cgroup/memory/memory.usage_in_bytes"),
                    n => n,
                }
            }
        };
        constrained.saturating_sub(current)
    }

    const CGROUP: &str = "/proc/self/cgroup";

    /// `uv__get_cgroup_constrained_memory`.
    fn constrained_by(start: Start<'_>) -> u64 {
        let limits = start(CGROUP, 1023).map(|cgroup| limits(&cgroup, start));
        match limits.unwrap_or((0, 0)) {
            (0, _) | (_, 0) => 0,
            (high, max) => high.min(max),
        }
    }

    /// `uv__get_cgroup_memory_limits`: high and max, `u64::MAX` for no limit.
    fn limits(cgroup: &str, start: Start<'_>) -> (u64, u64) {
        if let Some(path) = cgroup.strip_prefix("0::/") {
            let of = |name| {
                number(
                    start,
                    &format!("/sys/fs/cgroup/{}/memory.{name}", line(path)),
                )
            };
            return (of("high"), of("max"));
        }
        let of = |dir: &str| {
            let of = |name| {
                let file = format!("/sys/fs/cgroup/memory/{dir}memory.{name}limit_in_bytes");
                number(start, &file)
            };
            (of("soft_"), of(""))
        };
        let own = memory_controller(cgroup).map(|path| of(&format!("{path}/")));
        let own = own.filter(|&(high, max)| high != 0 && max != 0);
        let (high, max) = own.unwrap_or_else(|| of(""));
        // (what version 1 says where nobody set a limit)
        let none = (i64::MAX as u64) & !(slean_os::page_size() as u64 - 1);
        let limit = |n| if n == none { u64::MAX } else { n };
        (limit(high), limit(max))
    }

    /// `uv__cgroup1_find_memory_controller`: the path after `:memory:/`, looked for from each line's first colon.
    fn memory_controller(cgroup: &str) -> Option<&str> {
        let mut at = cgroup.find(':')?;
        while !cgroup[at..].starts_with(":memory:") {
            let next = at + cgroup[at..].find('\n')?;
            at = next + cgroup[next..].find(':')?;
        }
        Some(line(cgroup.get(at + ":memory:/".len()..).unwrap_or("")))
    }

    fn line(text: &str) -> &str {
        text.split('\n').next().unwrap_or("")
    }

    /// `uv__read_uint64`: the number that the file at `path` begins with, `u64::MAX` for "max", 0 where there is none.
    fn number(start: Start<'_>, path: &str) -> u64 {
        let text = start(path, 31).unwrap_or_default();
        let digits = text.trim_start();
        let end = digits.find(|c: char| !c.is_ascii_digit());
        match digits[..end.unwrap_or(digits.len())].parse() {
            Ok(n) => n,
            Err(_) if text == "max\n" => u64::MAX,
            Err(_) => 0,
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        /// The files under `/sys/fs/cgroup`, and `/proc/self/cgroup`.
        fn machine<'a>(
            cgroup: &'a str,
            files: &'a [(&'a str, &'a str)],
        ) -> impl Fn(&str, u64) -> Option<String> + 'a {
            move |path: &str, most: u64| {
                let named = |&&(name, _): &&(&str, &str)| {
                    path.strip_prefix("/sys/fs/cgroup/") == Some(name)
                };
                let text = match path {
                    CGROUP => cgroup,
                    _ => files.iter().find(named)?.1,
                };
                // fits: the first bytes of a short text
                Some(text[..text.len().min(most as usize)].to_owned())
            }
        }

        /// spec 010 FR78: what libuv says, worked out by hand from its source: the process's own cgroup alone, the least
        /// of `memory.high` and `memory.max`, and the machine's free memory where one of them is missing or neither
        /// limits it. (The room that slean's own work goes by is another one: that of the cgroups around it too.)
        #[test]
        fn libuv_looks_at_the_processs_own_cgroup() {
            let said = |cgroup: &str, files: &[(&str, &str)]| {
                let start = machine(cgroup, files);
                (constrained_by(&start), available_by(&start, 10_000, 7_000))
            };
            let around = ("a/memory.max", "1000\n");
            let own = |high, max| {
                [
                    around,
                    ("a/b/memory.high", high),
                    ("a/b/memory.max", max),
                    ("a/b/memory.current", "200\n"),
                ]
            };
            let v2 = "0::/a/b\n";
            assert_eq!(said(v2, &own("3000\n", "max\n")), (3000, 2800));
            assert_eq!(said(v2, &own("max\n", "2000\n")), (2000, 1800));
            assert_eq!(said(v2, &own("100\n", "2000\n")), (100, 0));
            assert_eq!(said(v2, &own("max\n", "max\n")), (u64::MAX, 7_000));
            assert_eq!(said(v2, &[around]), (0, 7_000));
            assert_eq!(said("0::/\n", &[]), (0, 7_000));
            let v1 = "5:cpu:/x\n4:memory:/v1\n";
            let none = ((i64::MAX as u64) & !(slean_os::page_size() as u64 - 1)).to_string();
            let files = [
                ("memory/v1/memory.soft_limit_in_bytes", none.as_str()),
                ("memory/v1/memory.limit_in_bytes", "4000\n"),
                ("memory/v1/memory.usage_in_bytes", "1500\n"),
            ];
            assert_eq!(said(v1, &files), (4000, 2500));
            let root = [
                ("memory/memory.soft_limit_in_bytes", none.as_str()),
                ("memory/memory.limit_in_bytes", "9000\n"),
                ("memory/memory.usage_in_bytes", "8000\n"),
            ];
            assert_eq!(said(v1, &root), (9000, 1000));
            assert_eq!(available_by(&|_, _| None, 10_000, 7_000), 0);
        }
    }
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
                "/sys/fs/cgroup/files/memory.max" => "1000",
                "/sys/fs/cgroup/files/memory.current" => "900",
                "/sys/fs/cgroup/files/memory.stat" => {
                    "anon 200\nfile 650\nactive_anon 200\ninactive_file 500\nactive_file 100\n"
                }
                "/sys/fs/cgroup/memory/files/memory.limit_in_bytes" => "1000",
                "/sys/fs/cgroup/memory/files/memory.usage_in_bytes" => "900",
                "/sys/fs/cgroup/memory/files/memory.stat" => {
                    "inactive_file 1\nactive_file 2\ntotal_inactive_file 300\ntotal_active_file 200\n"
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

    /// spec 031 FR147: a cgroup whose limit is nearly all taken by files that somebody has read has room for what's no file.
    #[test]
    fn files_that_were_read_leave_a_cgroup_its_room() {
        assert_eq!(cgroup_room("0::/files\n", &files), Some(700));
        assert_eq!(cgroup_room("4:memory:/files\n", &files), Some(600));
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

/// Says whether what the calling thread makes from now on is [`for_the_process`], or only asks; and whether it was until now.
pub type ForTheProcess = fn(Option<bool>) -> bool;

/// A runtime's, which has two heaps for each thread. Said once, as a process starts that runs one module after another. In any other all blocks lie among each other: they all go
/// with it.
static RUNTIMES: crate::sync::OnceLock<ForTheProcess> = crate::sync::OnceLock::new();

/// The runtime says how that's done, before the process has other threads.
pub fn for_the_process_by(by: ForTheProcess) {
    let _ = RUNTIMES.set(by);
    crate::desks::carries(|| {
        let under =
            || std::sync::Arc::new(|f: &mut dyn FnMut()| for_the_process(f)) as crate::desks::Under;
        is_for_the_process().then(under)
    });
}

/// Runs `f` with the blocks that the calling thread makes coming from memory that has only what stays as long as the process: for what one file is the
/// first to ask for and others use, too. So it holds no page on which that file's own blocks lay. (What `f` hands to other threads does so, too.)
pub fn for_the_process<R>(f: impl FnOnce() -> R) -> R {
    let Some(by) = RUNTIMES.get() else {
        return f();
    };
    let was = by(Some(true));
    let _back = crate::desks::AtTheEnd(|| _ = by(Some(was)));
    f()
}

/// Whether what the calling thread makes lies among what stays as long as the process: in [`for_the_process`], in a run that lasts as long, and wherever that has no place of its own
/// ([`is_apart`]).
pub fn is_for_the_process() -> bool {
    RUNTIMES.get().is_none_or(|by| by(None))
}

/// Whether what stays as long as the process lies apart from all else.
pub fn is_apart() -> bool {
    RUNTIMES.get().is_some()
}

/// That, for an evaluation that's left for good (spec 015 FR90).
pub(crate) fn note() -> crate::scoped::PutBack {
    let was = RUNTIMES.get().map(|by| (by, by(None)));
    crate::scoped::PutBack::always(move || {
        was.map(|(by, was)| by(Some(was)));
    })
}

/// A table that grows as it's filled, one entry after the other.
pub trait Grows {
    /// Whether the next entry takes new memory.
    fn is_full(&self) -> bool;
    /// Takes that, for some more.
    fn grows(&mut self);
}

impl<T> Grows for Vec<T> {
    fn is_full(&self) -> bool {
        self.len() == self.capacity()
    }
    fn grows(&mut self) {
        self.reserve(1);
    }
}

impl<K: Eq + std::hash::Hash, V> Grows for crate::hash::table::FxHashMap<K, V> {
    fn is_full(&self) -> bool {
        self.len() == self.capacity()
    }
    fn grows(&mut self) {
        self.reserve(1);
    }
}

impl<K: Eq + std::hash::Hash> Grows for crate::hash::table::FxHashSet<K> {
    fn is_full(&self) -> bool {
        self.len() == self.capacity()
    }
    fn grows(&mut self) {
        self.reserve(1);
    }
}

/// `table`, with room for one more entry, which it takes from the process's memory ([`for_the_process`]): for one that outlives whatever file's work it grows in, an
/// emptied one that a thread keeps for the next, or one of the process's own.
#[inline(always)]
pub fn with_room<T: Grows>(table: &mut T) -> &mut T {
    #[cold]
    #[inline(never)]
    fn grows<T: Grows>(table: &mut T) {
        for_the_process(|| table.grows());
    }
    if table.is_full() {
        grows(table);
    }
    table
}
