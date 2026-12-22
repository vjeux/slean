//! spec 044 FR40, FR41: a build whose process one module's run broke starts over, once, without
//! losing what it had built, and runs no module twice that had changed something outside.
//!
//! A process that runs many modules as sessions (`lake build`) ends when one of them corrupts its
//! memory: a fatal signal, an abort of the C library's, a machine out of memory, a stopped session
//! (FR10) that holds what the others need. Stock Lean loses one module then. Here the process
//! replaces itself: [`set_up`] starts a thread that waits for the day, [`fatal`] wakes it from a
//! signal handler, it ends what the build has going, then `execve`s the same command. The new
//! process ([`replaced`]) runs each module left in a process of its own, as stock Lean's Lake does,
//! so that nothing can end it that way again.
//!
//! A run's **effects** are what it changes outside: files, other processes, the network. The runs
//! are noted in a table in shared memory, which the processes a build starts and the one that
//! replaces it read and write too: each run by its name, whether it had effects ([`effect`],
//! called before every system call that has one), and the signal it raised. A run without effects
//! is run again; one that had some is not. Neither is a command that one of the build's targets
//! started ([`command`]).

#[cfg(target_os = "linux")]
#[path = "restart_linux.rs"]
mod imp;

/// Elsewhere every module's run is a process of its own: there is nothing to note.
#[cfg(not(target_os = "linux"))]
mod imp {
    use super::Left;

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
    pub fn replaced() -> Option<i32> {
        None
    }
    pub fn left(_: &str) -> Option<Left> {
        None
    }
    pub fn run(_: &str) -> Option<Run> {
        None
    }
    pub fn worker_variable() -> Option<(&'static str, String)> {
        None
    }
    pub fn note_served(_: &crate::session::Session, _: usize) {}
    pub fn effect() {}
    pub fn targets_run() {}
    pub struct Repeatable;
    pub fn repeatable() -> Repeatable {
        Repeatable
    }
    pub fn until_traced<R, E>(f: impl FnOnce() -> Result<R, E>) -> Result<R, E> {
        f()
    }
    pub(crate) struct Starting(());
    impl Starting {
        pub(crate) fn runs(self, _: i32, _: [i32; 2]) {}
    }
    pub(crate) fn command(
        _: impl std::hash::Hash,
        _: &[(Vec<u8>, Option<Vec<u8>>)],
    ) -> Result<Option<Starting>, &'static str> {
        Ok(None)
    }
    pub(crate) fn command_ended(_: i32) {}
    pub fn set_up(_: fn()) {}
    pub(crate) fn fatal(_: i32, _: bool) {}
}

pub use imp::{
    Run, effect, left, note_served, read_environment, repeatable, replaced, run, set_up,
    targets_run, until_traced, worker_variable,
};
pub(crate) use imp::{Starting, command, command_ended, fatal};

/// How a run of the process this one replaces ended, when it may not be run again: it had effects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Left {
    /// It raised this fatal signal.
    Crashed(i32),
    /// It was going on, or had ended and was not written down, when another broke the process.
    Broken,
}

/// The files a run may change without an effect: those it is there to write, and its temporary
/// ones, which it makes again under other names.
pub(crate) struct OwnFiles(slean_base::sync::Mutex<Vec<Vec<u8>>>);

impl OwnFiles {
    pub(crate) const fn new() -> OwnFiles {
        OwnFiles(slean_base::sync::Mutex::new(Vec::new()))
    }

    fn add(&self, start: Vec<u8>) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).push(start);
    }

    /// Whether `path` is one of them: one of the paths added, or under or beside one, as
    /// `Foo.olean.private` is beside `Foo`.
    fn has(&self, path: &[u8]) -> bool {
        let own = self.0.lock().unwrap_or_else(|e| e.into_inner());
        own.iter().any(|p| {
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
}

/// The run made the temporary file or directory `path`.
pub(crate) fn made_temporary(path: &[u8]) {
    own_files(|own| own.add(path.to_vec()));
}

/// spec 044 FR41: the calling thread is about to change the file or directory `path`: an [`effect`],
/// unless it is one of the run's own.
pub(crate) fn effect_on(path: &str) {
    if !own_files(|own| own.has(path.as_bytes())) {
        effect()
    }
}
