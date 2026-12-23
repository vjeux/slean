//! spec 044 FR40, FR41: the runs of a build's modules, and what they change outside.
//!
//! A run's **effects** are what it changes outside: files, other processes, the network. The runs
//! are noted in a table in shared memory, which the processes a build starts read and write too:
//! each run by its name, and whether it had effects ([`effect`], called before every system call
//! that has one). When the process a run was in is gone (a worker's), a run without effects is run
//! again; one that had some is not.
//!
//! A process that runs many modules as sessions (`lake build`) ends when one of them corrupts its
//! memory: a fatal signal, an abort of the C library's, a machine out of memory, a stopped session
//! (FR10) that holds what the others need. [`set_up`] starts a thread that waits for the day and
//! [`fatal`] wakes it from a signal handler: it ends the processes of the build's other modules
//! and the programs the build waits for, and says whose run it was.

use std::path::{Path, PathBuf};

#[cfg(target_os = "linux")]
#[path = "runs_linux.rs"]
mod imp;

/// Elsewhere every module's run is a process of its own: there is nothing to note.
#[cfg(not(target_os = "linux"))]
mod imp {
    pub struct Run;

    impl Run {
        pub fn had_effects(&self) -> bool {
            false
        }
        pub fn variable(&self) -> (&'static str, String) {
            unreachable!("no run is noted here")
        }
        pub fn index(&self) -> usize {
            0
        }
        pub fn is_unknown(&self) {}
        pub fn notes(&self, _: &crate::session::Session) {}
    }

    pub fn read_environment() {}
    pub fn run(_: &str) -> Option<Run> {
        None
    }
    pub fn worker_variable() -> Option<(&'static str, String)> {
        None
    }
    pub fn note_served(_: &crate::session::Session, _: usize) {}
    pub fn effect() {}
    pub fn set_up(_: fn()) {}
    pub(crate) fn fatal(_: i32, _: bool) {}
    #[cfg(unix)]
    pub(crate) fn needs(_: i32) {}
    #[cfg(unix)]
    pub(crate) fn before_reaping(_: i32, _: bool) {}
}

pub(crate) use imp::fatal;
pub use imp::{Run, effect, note_served, read_environment, run, set_up, worker_variable};
#[cfg(unix)]
pub(crate) use imp::{before_reaping, needs};

/// The files a run may change without an effect: those it is there to write, and its temporary
/// ones, which it makes again under other names.
pub(crate) struct OwnFiles {
    /// How their paths start.
    starts: slean_base::sync::Mutex<Vec<Vec<u8>>>,
    /// Where a module's run notes that the module needs a process of its own ([`own_process_note`]).
    note: slean_base::sync::OnceLock<PathBuf>,
}

impl OwnFiles {
    pub(crate) const fn new() -> OwnFiles {
        OwnFiles {
            starts: slean_base::sync::Mutex::new(Vec::new()),
            note: slean_base::sync::OnceLock::new(),
        }
    }

    fn starts(&self) -> slean_base::sync::MutexGuard<'_, Vec<Vec<u8>>> {
        self.starts.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn add(&self, start: Vec<u8>) {
        self.starts().push(start);
    }

    /// Whether `path` is one of them: one of the paths added, or under or beside one, as
    /// `Foo.olean.private` is beside `Foo`.
    fn has(&self, path: &[u8]) -> bool {
        self.starts().iter().any(|p| {
            path.strip_prefix(p.as_slice())
                .is_some_and(|rest| matches!(rest.first(), None | Some(b'.' | b'/')))
        })
    }
}

/// The process's own, when it is a run itself.
static OWN_FILES: OwnFiles = OwnFiles::new();

fn own_files<R>(f: impl FnOnce(&OwnFiles) -> R) -> R {
    match crate::stop::session_here() {
        Some(s) => f(s.own_files()),
        None => f(&OWN_FILES),
    }
}

/// The bound session, or the process, is `lean` run with `args`: the files it is there to write are
/// what its options `-o`, `-i`, `-c` and `-b` name, and the module's other files beside them.
pub fn writes_outputs_of(args: &[String]) {
    let directory = crate::session::current_dir().or_else(|| std::env::current_dir().ok());
    let directory = directory.unwrap_or_default();
    for (option, value) in args.iter().zip(args.iter().skip(1)) {
        if matches!(option.as_str(), "-o" | "-i" | "-c" | "-b") {
            let path = directory.join(value).with_extension("");
            own_files(|own| own.add(path.into_os_string().into_encoded_bytes()));
        }
    }
    if let Some(note) = own_process_note(args) {
        own_files(|own| _ = own.note.set(directory.join(note)));
    }
}

/// The file, beside the one the module's run `lean args` writes, that is there when the module needs a
/// process of its own from the start.
fn own_process_note(args: &[String]) -> Option<PathBuf> {
    let o = args.iter().position(|a| a == "-o")?;
    Some(Path::new(args.get(o + 1)?).with_extension("own-process"))
}

/// spec 044 FR48: the module's run was refused what it would have in a process of its own, for which it
/// can't leave this one any more: it says so for the module's next run. `false` when it can't.
fn note_needs_own_process() -> bool {
    own_files(|own| {
        own.note
            .get()
            .is_some_and(|n| std::fs::write(n, "").is_ok())
    })
}

/// spec 044 FR48: the error of a run that `does` what needs a process of its own (`loads a library`), and
/// can't leave the one it shares: its next run has one ([`note_needs_own_process`]).
pub fn too_late(does: &str) -> String {
    match note_needs_own_process() {
        true => format!(
            "a module that {does} runs in a process of its own, and this one has already written a \
             file or started a program. Run `lake build` again: it then runs in one from the start"
        ),
        false => format!(
            "a file that {does} needs a process of its own, and this one runs in one process with \
             others. `lean` runs it by itself"
        ),
    }
}

/// spec 044 FR48: whether an earlier run of the module that `lean args` runs said so
/// ([`note_needs_own_process`]).
pub fn needs_own_process(args: &[String]) -> bool {
    own_process_note(args).is_some_and(|note| note.exists())
}

/// The run made the temporary file or directory `path`. It isn't an effect, but it is there: a run that
/// starts over elsewhere (FR48) would leave it behind.
pub(crate) fn made_temporary(path: &[u8]) {
    if let Some(s) = crate::stop::session_here() {
        s.stays();
    }
    own_files(|own| own.add(path.to_vec()));
}

/// spec 044 FR41: the calling thread is about to change the file or directory `path`: an [`effect`],
/// unless it is one of the run's own.
pub(crate) fn effect_on(path: &str) {
    if !own_files(|own| own.has(path.as_bytes())) {
        effect()
    }
}
