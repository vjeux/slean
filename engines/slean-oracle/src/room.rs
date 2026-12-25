//! spec 040 FR118: how many processes a command runs at once: as many as the machine's memory has room for beside what runs there
//! already, and not one for each processor. A container sees its host's processors and its host's memory. What it may have of that is
//! less, and one that takes more is ended with all that runs in it. (Dec 24 2026: twice in a night, by `oracle depths` with 150 files at
//! once and by two links of slean beside each other.)
//!
//! A command says what one of its processes holds and gets how many it may run ([`take`]). Two on one machine know of each other: each has
//! a file locked, for as long as the work lasts, that says how much it may come to hold, since the first one's processes haven't grown to
//! that when the second one looks. The full check does so for each of its checks ([`hold`]), and tells the check what it was given.

use std::fs::File;
use std::io::{Read as _, Seek as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

pub const MIB: u64 = 1 << 20;
pub const GIB: u64 = 1 << 30;

/// What a command that has taken memory gives to one that it starts, in GiB ([`give`]): that goes by it and leaves no word of its own.
const GIVEN: &str = "SLEAN_ORACLE_ROOM_GB";

/// Tells `command`, one of xtask's that this one starts, that it may hold `gib` GiB of what this one has taken.
pub fn give(command: &mut std::process::Command, gib: u64) {
    command.env(GIVEN, gib.max(1).to_string());
}

/// The memory that this machine, or this container, may have, in bytes: what the system says ([`slean_base::mem::total`], under the
/// limits of the process's cgroup), or less where the container's environment says so ([`told`]).
pub fn limit() -> u64 {
    let text = |t: std::ffi::OsString| t.to_string_lossy().into_owned();
    let told = told(std::env::vars_os().map(|(k, v)| (text(k), text(v))));
    slean_base::mem::total().min(told.unwrap_or(u64::MAX))
}

/// What a container's environment says that it may have, the least of all: a platform that watches its containers itself, and gives them no
/// limit in their cgroup, tells them in a variable, `…MEM_SOFT_LIMIT`, `…MEM_LIMIT` or `…MEMORY_LIMIT`, a number of bytes. (A smaller
/// number is of another unit, or of something else.)
fn told(vars: impl Iterator<Item = (String, String)>) -> Option<u64> {
    const ENDS: [&str; 3] = ["MEM_SOFT_LIMIT", "MEM_LIMIT", "MEMORY_LIMIT"];
    let is = |name: &str| ENDS.iter().any(|end| name.ends_with(end));
    vars.filter(|(name, _)| is(name))
        .filter_map(|(_, value)| value.parse().ok())
        .filter(|bytes| *bytes >= GIB)
        .min()
}

/// The bytes that this process and those beside it can still have, under [`limit`].
fn available() -> u64 {
    let limit = limit();
    let room = match limit < slean_base::mem::total() {
        // (the system knows of no limit: what's held here is what the processes hold that are seen from here)
        true => limit.saturating_sub(crate::tree::scan().iter().map(|p| own(p.pid)).sum()),
        false => u64::MAX,
    };
    slean_base::mem::available().min(room)
}

/// What the process `pid` holds that's its own.
fn own(pid: i32) -> u64 {
    let held = u32::try_from(pid).ok().and_then(slean_base::mem::held_by);
    held.map_or(0, |h| h.own)
}

/// What the process `pid` and all that it started hold now, each what's its own.
pub fn held_by_all_of(pid: u32) -> u64 {
    let children = crate::tree::children_by_parent();
    let mut all = Vec::from_iter(i32::try_from(pid));
    let mut bytes = 0;
    while let Some(pid) = all.pop() {
        bytes += own(pid);
        all.extend(children.get(&pid).into_iter().flatten());
    }
    bytes
}

/// What commands take of the `bytes` that there are: a tenth stays, for what nobody counted.
fn share(bytes: u64) -> u64 {
    bytes / 10 * 9
}

/// What this process has taken now, in bytes, for all its work.
static TAKEN: AtomicU64 = AtomicU64::new(0);

fn given() -> Option<u64> {
    let gib: u64 = std::env::var(GIVEN).ok()?.parse().ok()?;
    Some(gib * GIB)
}

/// What this command may hold for all its work together, in bytes: what it was given, else what's free now, with what it has taken already.
pub fn all() -> u64 {
    given().unwrap_or_else(|| Words::here().free(limit(), available(), TAKEN.load(SeqCst)))
}

/// How many of a command's processes run at once.
#[derive(Clone, Copy, Debug)]
pub enum AtOnce {
    /// As many as who started the command asked for (`--jobs`), who knows the machine.
    Asked(usize),
    /// Up to `most`, each of which holds about `each` bytes, as the memory has room for.
    Room { each: u64, most: usize },
}

impl AtOnce {
    /// `asked`, else as many of `each` bytes as there's room for, one for each processor at most.
    pub fn of(asked: Option<usize>, each: u64) -> AtOnce {
        let most = crate::machine::cpus();
        asked.map_or(AtOnce::Room { each, most }, AtOnce::Asked)
    }

    /// The same, `n` at most where nobody asked for a number: the work isn't worth more.
    pub fn at_most(self, n: usize) -> AtOnce {
        match self {
            AtOnce::Room { each, most } => AtOnce::Room {
                each,
                most: most.min(n),
            },
            asked => asked,
        }
    }

    /// How many it may be at most.
    pub fn most(self) -> usize {
        match self {
            AtOnce::Asked(most) | AtOnce::Room { most, .. } => most,
        }
    }

    /// The room for `n` pieces of work that begin now.
    pub fn now(self, n: usize) -> Room {
        match self {
            AtOnce::Asked(asked) => Room::of(asked.clamp(1, n.max(1)), 0, None),
            AtOnce::Room { each, most } => take(each, most.min(n)),
        }
    }
}

/// How many processes a command may run at once for some work, until this is dropped: until then the machine's other commands are told.
pub struct Room {
    pub at_once: usize,
    bytes: u64,
    _word: Option<Word>,
}

impl Room {
    fn of(at_once: usize, bytes: u64, word: Option<Word>) -> Room {
        TAKEN.fetch_add(bytes, SeqCst);
        Room {
            at_once,
            bytes,
            _word: word,
        }
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        TAKEN.fetch_sub(self.bytes, SeqCst);
    }
}

/// Room for processes that hold about `each` bytes: for `most` of them at most (never more than there are processors), for one at least.
pub fn take(each: u64, most: usize) -> Room {
    let most = most.min(crate::machine::cpus());
    if let Some(given) = given() {
        let n = fits(given.saturating_sub(TAKEN.load(SeqCst)), each, most);
        return Room::of(n, each.saturating_mul(n as u64), None);
    }
    let words = Words::here();
    // (one after the other: two that begin together would each take all)
    let _turn = words.turn();
    let n = fits(words.free(limit(), available(), 0), each, most);
    let bytes = each.saturating_mul(n as u64);
    Room::of(n, bytes, words.leave(bytes))
}

/// [`take`], for work that lasts as long as this process.
pub fn at_once(each: u64, most: usize) -> usize {
    let room = take(each, most);
    let n = room.at_once;
    std::mem::forget(room);
    n
}

fn fits(bytes: u64, each: u64, most: usize) -> usize {
    let n = usize::try_from(bytes / each.max(1)).unwrap_or(usize::MAX);
    n.clamp(1, most.max(1))
}

/// The room that a check of the full check's was given: the others are told until this is dropped.
pub struct Held {
    /// In GiB, for [`give`].
    pub gib: u64,
    _word: Option<Word>,
}

/// Room for a check that comes to hold `gib` GiB: that where it's free, else what is, once that's half of it or nobody else holds any.
/// `waits` is called once if it waits, with how much is free.
pub fn hold(gib: u64, waits: impl FnOnce(u64)) -> Held {
    let mut waits = Some(waits);
    loop {
        let words = Words::here();
        let (limit, available) = (limit(), available());
        if let Some(held) = words.hold(gib, limit, available) {
            return held;
        }
        if let Some(waits) = waits.take() {
            waits(words.free(limit, available, 0) / GIB);
        }
        std::thread::sleep(std::time::Duration::from_secs(2));
    }
}

/// The directory where the commands that run on this machine leave their word: a file for each, which it has locked, and in it how many
/// bytes it may come to hold. (One that ended left its file, and not its lock.)
struct Words(PathBuf);

/// A file that's locked until this is dropped. The lock is let go of by itself then: closed alone, the file stays locked for as long as a process has
/// it that another thread is just starting, which has all files of this one until it runs its own program.
struct Word(File);

impl Drop for Word {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

impl Words {
    /// How many words there are at once; one more is left out.
    const MOST: usize = 64;

    fn here() -> Words {
        let user = std::env::var("USER").unwrap_or_default();
        Words(std::env::temp_dir().join(format!("slean-room-{user}")))
    }

    /// The lock of whoever reads and writes the words, held until it's dropped.
    fn turn(&self) -> Option<Word> {
        std::fs::create_dir_all(&self.0).ok()?;
        let turn = open(&self.0.join("turn"))?;
        turn.lock().ok()?;
        Some(Word(turn))
    }

    /// The files, each with its lock if nobody has it.
    fn all(&self) -> impl Iterator<Item = (PathBuf, Option<Word>)> {
        let paths = (0..Self::MOST).map(|k| self.0.join(format!("run-{k}")));
        paths.filter_map(|path| {
            let file = open(&path)?;
            let free = file.try_lock().is_ok();
            Some((path, free.then(|| Word(file))))
        })
    }

    /// How many bytes are said to be taken, by this process, too.
    fn taken(&self) -> u64 {
        let says = |path: PathBuf| {
            let mut text = String::new();
            File::open(path).ok()?.read_to_string(&mut text).ok()?;
            text.trim().parse::<u64>().ok()
        };
        let taken = self.all().filter(|(_, free)| free.is_none());
        taken.filter_map(|(path, _)| says(path)).sum()
    }

    /// What's free where the machine may have `limit` bytes and has `available` left now, with the `mine` of who asks.
    fn free(&self, limit: u64, available: u64, mine: u64) -> u64 {
        let others = self.taken().saturating_sub(mine);
        share(limit).saturating_sub(others).min(share(available))
    }

    /// Leaves the word that `bytes` are taken, in a file that nobody has.
    fn leave(&self, bytes: u64) -> Option<Word> {
        let mut word = self.all().find_map(|(_, free)| free)?;
        word.0.set_len(0).ok()?;
        word.0.rewind().ok()?;
        write!(word.0, "{bytes}").ok()?;
        Some(word)
    }

    /// [`hold`], where that's possible now.
    fn hold(&self, gib: u64, limit: u64, available: u64) -> Option<Held> {
        let _turn = self.turn();
        let free = self.free(limit, available, 0) / GIB;
        if free < gib.div_ceil(2) && self.taken() > 0 {
            return None;
        }
        let gib = gib.min(free).max(1);
        let _word = self.leave(gib * GIB);
        Some(Held { gib, _word })
    }
}

fn open(path: &Path) -> Option<File> {
    let mut how = File::options();
    how.create(true).truncate(false).read(true).write(true);
    how.open(path).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR118: what a container's environment says of its memory counts, the least of it, in bytes.
    #[test]
    fn a_containers_share_is_read_from_its_environment() {
        let of =
            |vars: &[(&str, &str)]| told(vars.iter().map(|(k, v)| (k.to_string(), v.to_string())));
        let soft = ("X_CONTAINER_MEM_SOFT_LIMIT", "34359738368");
        let hard = ("X_CONTAINER_MEM_HARD_LIMIT", "85899345920");
        assert_eq!(of(&[soft, hard]), Some(32 * GIB));
        assert_eq!(of(&[("MEMORY_LIMIT", "2147483648"), soft]), Some(2 * GIB));
        // another unit, and what is no limit of memory
        for other in [
            ("MEMORY_LIMIT", "512"),
            ("MEM_LIMIT", "max"),
            ("PATH", "/bin"),
            hard,
        ] {
            assert_eq!(of(&[other]), None, "{other:?}");
        }
        assert!(limit() > 0 && available() <= limit());
    }

    fn words(name: &str) -> Words {
        let dir = format!("slean-room-{name}-{}", std::process::id());
        let words = Words(std::env::temp_dir().join(dir));
        let _ = std::fs::remove_dir_all(&words.0);
        std::fs::create_dir_all(&words.0).unwrap();
        words
    }

    /// spec 040 FR118: a command runs as many processes as the memory has room for, never more than it asked for and never none. A second one
    /// gets what the first one left, though that one's processes hold little yet, and all of it when the first has ended.
    #[test]
    fn two_commands_share_a_machines_memory() {
        let words = words("two");
        let (all, now) = (100 * GIB, 100 * GIB);
        let free = || words.free(all, now, 0);
        assert_eq!(fits(free(), 2 * GIB, 176), 45);
        assert_eq!(fits(free(), 2 * GIB, 20), 20);
        let first = words.leave(60 * GIB).unwrap();
        assert_eq!(fits(free(), 2 * GIB, 176), 15);
        let second = words.leave(30 * GIB).unwrap();
        assert_eq!(fits(free(), 2 * GIB, 176), 1);
        // (what the second may hold in all: what it has, and nothing more)
        assert_eq!(words.free(all, now, 30 * GIB), 30 * GIB);
        drop(first);
        assert_eq!(free(), 60 * GIB);
        drop(second);
        assert_eq!(free(), 90 * GIB);
        // what others hold who leave no word: 40 GiB are left now
        assert_eq!(words.free(all, 40 * GIB, 0), 36 * GIB);
        assert_eq!(fits(free(), 200 * GIB, 176), 1);
        std::fs::remove_dir_all(&words.0).unwrap();
    }

    /// spec 040 FR118: the memory that a command took is free as soon as it has let go of it, whatever processes other threads start then: each has
    /// this process's files, and their locks, until it runs its own program.
    #[test]
    fn what_a_command_took_is_free_at_once() {
        use std::sync::atomic::AtomicBool;
        let words = words("at-once");
        let ended = AtomicBool::new(false);
        let start = || {
            while !ended.load(SeqCst) {
                let lean = std::process::Command::new(std::env::current_exe().unwrap())
                    .arg("--list")
                    .output();
                assert!(lean.unwrap().status.success());
            }
        };
        slean_base::sync::scope(|s| {
            let starting: Vec<_> = (0..8).map(|_| s.spawn(start)).collect();
            // (counted, and said once the threads are done: they'd never end after a panic here)
            let still = (0..2000).filter(|_| {
                drop(words.leave(60 * GIB));
                words.taken() > 0
            });
            let still = still.count();
            ended.store(true, SeqCst);
            starting.into_iter().for_each(|t| t.join().unwrap());
            assert_eq!(still, 0, "of 2000 times");
        });
        std::fs::remove_dir_all(&words.0).unwrap();
    }

    /// spec 040 FR118: a check that finds less than half of what it takes waits for as long as another one runs; it goes with what there is
    /// when that's more, or when nobody holds any.
    #[test]
    fn a_check_waits_for_its_room() {
        let words = words("waits");
        let hold = |gib: u64| words.hold(gib, 100 * GIB, 100 * GIB);
        let first = hold(50).unwrap();
        assert_eq!(first.gib, 50);
        assert!(hold(100).is_none());
        let second = hold(60).unwrap();
        assert_eq!(second.gib, 40);
        assert!(hold(4).is_none());
        drop((first, second));
        let large = hold(200).unwrap();
        assert_eq!(large.gib, 90, "alone, it takes what there is");
        std::fs::remove_dir_all(&words.0).unwrap();
    }

    /// spec 040 FR118: what's held by a process and by all that it started, one after another down. (Of processes that wait: what this one
    /// holds is another number at each look, by the tests beside.)
    #[cfg(target_os = "linux")]
    #[test]
    fn what_a_family_holds_is_counted() {
        use std::process::{Command, Stdio};
        // a shell that waits for a shell that waits for `cat`, which ends with its input
        let mut first = Command::new("sh")
            .args(["-c", "sh -c 'cat; :'; :"])
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let only_child = |pid: i32| {
            loop {
                if let Some([one]) = crate::tree::children_by_parent().get(&pid).map(|c| &c[..]) {
                    return *one;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        };
        let pid = first.id() as i32;
        let second = only_child(pid);
        let family = [pid, second, only_child(second)];
        let each = || family.map(own);
        // (they take memory while they start: what's counted between two looks that say the same is counted at rest)
        let (held, all) = loop {
            let before = each();
            let all = held_by_all_of(first.id());
            if before == each() {
                break (before, all);
            }
        };
        assert!(held.iter().all(|held| *held > 0), "{held:?}");
        assert_eq!(all, held.iter().sum::<u64>(), "{held:?}");
        drop(first.stdin.take());
        first.wait().unwrap();
        assert_eq!(held_by_all_of(u32::MAX), 0);
    }
}
