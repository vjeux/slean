//! spec 031 FR104: the machine's lanes, shared by the slean `lake build`s running on it at once.
//!
//! A build registers by holding one `build-<k>` lock file of the directory
//! (`$XDG_CACHE_HOME/slean/lake-lanes`) for as long as it runs. Its first module `lean` at a time
//! runs in a lane of its own; each other one runs holding one of the machine's `lane-<i>` lock
//! files, and takes one only while the build holds less than its share of them (the machine's
//! lanes divided among the builds registered) and while the memory left, less what the
//! build's lanes that started in the last [`RAMP`] will still take, holds what a module is expected
//! to need and a margin ([`Memory`]). One build alone takes every lane; two builds in two
//! worktrees take half each, rather than each sizing itself to the whole machine. The operating
//! system releases a build's locks when it ends, however it ends. Std only.

use slean_base::sync::Mutex;
use std::fs::{File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// The builds that register at once; one more runs unregistered, counted as one.
pub const MAX_BUILDS: usize = 64;
/// How long what a module is expected to need stays set aside once it started, less and less as it takes it
/// and that shows in the memory used.
pub const RAMP: Duration = Duration::from_secs(10);
/// What is left free beyond the memory that counts as short (spec 044 FR52).
pub const SPARE: u64 = 512 << 20;
/// How long a build's count of the registered builds stays fresh.
const BUILDS_FRESH: Duration = Duration::from_millis(500);
/// How long a lane that cannot start waits before it tries again: a lane another build holds
/// frees without telling this one.
const POLL: Duration = Duration::from_millis(20);

/// What a lane needs of the machine's memory, in bytes, asked anew each time.
#[derive(Clone, Copy)]
pub struct Memory {
    /// What is left (`None`, unknown: there is enough).
    pub left: fn() -> Option<u64>,
    /// What the next module is expected to need.
    pub expected: fn() -> u64,
    /// What stays free beyond that.
    pub margin: fn() -> u64,
}

/// The machine's lanes, as one build sees them.
pub struct MachineLanes {
    dir: PathBuf,
    lanes: usize,
    memory: Memory,
    /// This build's registration: `build-<k>`, locked while the build runs.
    registration: Option<(usize, File)>,
    state: Mutex<State>,
}

struct State {
    /// Whether the build's own lane runs a module.
    own: bool,
    /// How many machine lanes (`lane-<i>`) the build holds.
    held: usize,
    /// When the build's running machine lanes started, for the reserve of those still starting.
    started: Vec<Instant>,
    /// The builds registered, and when they were counted.
    builds: Option<(usize, Instant)>,
}

/// A lane a module's `lean` runs in, until dropped.
pub enum Lane<'a> {
    /// The build's own lane.
    Own(&'a MachineLanes),
    /// A machine lane: its lock file, locked, and when it started.
    Machine(&'a MachineLanes, File, Instant),
}

impl Drop for Lane<'_> {
    fn drop(&mut self) {
        match self {
            Lane::Own(m) => m.state().own = false,
            Lane::Machine(m, _, at) => {
                let mut s = m.state();
                s.held -= 1;
                if let Some(i) = s.started.iter().position(|t| t == at) {
                    s.started.swap_remove(i);
                }
            }
        }
    }
}

impl MachineLanes {
    /// The `lanes` lanes of the machine whose builds register in `dir`, this build registered
    /// among them, within its `memory`; `None` when `dir` cannot be made.
    pub fn open(dir: &Path, lanes: usize, memory: Memory) -> Option<MachineLanes> {
        std::fs::create_dir_all(dir).ok()?;
        let registration = (0..MAX_BUILDS).find_map(|k| {
            let f = lock_file(&dir.join(format!("build-{k}")))?;
            f.try_lock().is_ok().then_some((k, f))
        });
        Some(MachineLanes {
            dir: dir.to_path_buf(),
            lanes: lanes.max(1),
            memory,
            registration,
            state: Mutex::new(State {
                own: false,
                held: 0,
                started: Vec::new(),
                builds: None,
            }),
        })
    }

    fn state(&self) -> std::sync::MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// A lane for one module's `lean`, once one is free: the build's own, else a machine lane
    /// within its share and the memory available.
    pub fn acquire(&self) -> Lane<'_> {
        loop {
            if let Some(lane) = self.try_acquire() {
                return lane;
            }
            std::thread::sleep(POLL);
        }
    }

    /// [`acquire`](Self::acquire) without waiting.
    pub fn try_acquire(&self) -> Option<Lane<'_>> {
        let mut s = self.state();
        if !s.own {
            s.own = true;
            return Some(Lane::Own(self));
        }
        let now = Instant::now();
        let builds = match s.builds {
            Some((n, at)) if now.duration_since(at) < BUILDS_FRESH => n,
            _ => {
                let n = self.count_builds();
                s.builds = Some((n, now));
                n
            }
        };
        if s.held >= self.lanes.div_ceil(builds) || !self.admits(&s.started, now) {
            return None;
        }
        let file = (0..self.lanes).find_map(|i| {
            let f = lock_file(&self.dir.join(format!("lane-{i}")))?;
            f.try_lock().is_ok().then_some(f)
        })?;
        s.held += 1;
        s.started.push(now);
        Some(Lane::Machine(self, file, now))
    }

    /// Whether another lane fits the memory left at `now`: what a module is expected to need, and the margin,
    /// beyond what the lanes `started` in the last [`RAMP`] will still take. Unknown
    /// memory admits.
    fn admits(&self, started: &[Instant], now: Instant) -> bool {
        let Some(left) = (self.memory.left)() else {
            return true;
        };
        let expected = (self.memory.expected)();
        let pending: u64 = started
            .iter()
            .filter_map(|t| RAMP.checked_sub(now.duration_since(*t)))
            // fits: at most what one is expected to need
            .map(|left| (expected as f64 * left.as_secs_f64() / RAMP.as_secs_f64()) as u64)
            .sum();
        left.saturating_sub(pending) >= expected + (self.memory.margin)()
    }

    /// The builds registered now, this one included (as one when it could not register).
    pub fn count_builds(&self) -> usize {
        let own = self.registration.as_ref().map(|(k, _)| *k);
        let others = (0..MAX_BUILDS)
            .filter(|k| Some(*k) != own)
            .filter(|k| {
                // A file that is missing or opens with an error belongs to no build.
                OpenOptions::new()
                    .read(true)
                    .open(self.dir.join(format!("build-{k}")))
                    .is_ok_and(|f| matches!(f.try_lock(), Err(TryLockError::WouldBlock)))
            })
            .count();
        others + 1
    }

    /// How many machine lanes this build holds.
    pub fn held(&self) -> usize {
        self.state().held
    }
}

/// `path`, opened to be locked (made when missing).
fn lock_file(path: &Path) -> Option<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
        .ok()
}
