//! spec 044 FR40, FR41: the runs of a build's modules, and what they change outside.
//!
//! A run's **effects** are what it changes outside: files, other processes, the network. The runs
//! are noted in a table in shared memory, which the processes a build starts read and write too:
//! each run by its name, and whether it had effects ([`effect`], called before every system call
//! that has one). When the process a run was in is gone (a worker's), a run without effects is run
//! again; one that had some is not.
//!
//! A process that runs many modules as sessions (`lake build`) can't go on when one of them corrupts its
//! memory: a fatal signal, an abort of the C library's, a machine out of memory, a stopped session
//! (FR10) that holds what the others need. [`set_up`] starts a thread that waits for the day and
//! [`fatal`] wakes it from a signal handler. It notes the modules that were running, ends the processes of the
//! build's other ones, says whose run it was, and has the same command take the process's place: the build goes on in
//! a new one (FR51), where the modules noted have a process each. Where a target of the build is half done, it ends
//! the programs the build waits for, and the build.

use slean_base::imported::{GoesBy, Says};
use std::path::{Component, Path, PathBuf};

mod end;
pub(crate) mod noted;

#[cfg(windows)]
pub(crate) use end::is_let_go;
pub use end::set_up;
pub(crate) use end::{before_reaping, fatal, needs, starting, stopped};
pub use noted::{
    OfLakes, Run, before, before_an_effect, effect, goes_along, goes_along_with_a_worker,
    goes_to_its_end, note_served, repeatable, run, targets_run, to_its_end, until_traced,
};
pub(crate) use noted::{of_a_task, reads_input};

/// Reads what the build that started this process wants to know of its run, or says of its runs: first thing in `main`, before another thread starts, for it takes the variables that say
/// so out of the environment, which the programs this process starts inherit.
pub fn read_environment() {
    let all = slean_base::env::INTERNAL_VARS.iter();
    let told = all.filter(|v| v.of == slean_base::env::Of::Told);
    slean_base::env::is_told(told.filter_map(|v| Some((*v, taken(*v)?))).collect());
    let asked = take(slean_base::env::SLEAN_INTERNAL_IMPORTED);
    if let Some(says) = asked.and_then(|at| Says::new(at.into())) {
        let _ = OWN.says.set(says);
    }
    noted::read_environment();
}

/// spec 031 FR147: the imports of this process's run are there, so many `modules`: it says what they hold where the build that has started it asks.
pub fn imports_are_there(modules: usize) {
    if let Some(says) = OWN.says.get() {
        says.are_there(modules);
    }
}

/// spec 043 FR39: this process's run says how far it has come with what its module's commands had left: whether whoever has started it can know that.
pub fn goes_by(how: GoesBy) -> bool {
    OWN.says.get().is_some_and(|says| says.goes_by(how))
}

/// What the build said in the variable `v`, which is gone after that.
fn take(v: slean_base::env::Var) -> Option<String> {
    taken(v)?.into_string().ok()
}

fn taken(v: slean_base::env::Var) -> Option<std::ffi::OsString> {
    let value = v.in_the_process()?;
    let _ = std::ffi::CString::new(v.name).map(|n| crate::uv::sys::unsetenv(&n));
    Some(value)
}

/// What became of a run in the process whose build this one goes on with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Before {
    /// It broke the process, after it had changed something outside: it isn't run again. By itself it would have ended with this exit code.
    Crashed(i32),
    /// It had changed something outside, and was going on, or had ended and wasn't written down, when another broke the
    /// process: it isn't run again.
    Changed,
    /// It had changed nothing, and may be the one that broke the process: it has one of its own.
    Suspect,
}

/// The files a run may change without an effect: those it is there to write, and its temporary
/// ones, which it makes again under other names.
pub(crate) struct OwnFiles {
    /// Their paths, as far as its options say them, without what follows the module's name.
    outputs: slean_base::sync::Mutex<Vec<Vec<u8>>>,
    /// The temporary files and directories that it has made.
    temporary: slean_base::sync::Mutex<Vec<PathBuf>>,
    /// The temporary ones that slean's own code made and tells nobody of (`observe::for_nobody`), as long as they're there.
    nobodys: slean_base::sync::Mutex<std::collections::BTreeSet<Vec<u8>>>,
    /// Where a module's run notes that the module needs a process of its own ([`own_process_note`]).
    note: slean_base::sync::OnceLock<PathBuf>,
}

impl OwnFiles {
    pub(crate) const fn new() -> OwnFiles {
        OwnFiles {
            outputs: slean_base::sync::Mutex::new(Vec::new()),
            temporary: slean_base::sync::Mutex::new(Vec::new()),
            nobodys: slean_base::sync::Mutex::new(std::collections::BTreeSet::new()),
            note: slean_base::sync::OnceLock::new(),
        }
    }

    fn outputs(&self) -> slean_base::sync::MutexGuard<'_, Vec<Vec<u8>>> {
        self.outputs.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn temporary(&self) -> slean_base::sync::MutexGuard<'_, Vec<PathBuf>> {
        self.temporary.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn nobodys(&self) -> slean_base::sync::MutexGuard<'_, std::collections::BTreeSet<Vec<u8>>> {
        self.nobodys.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Whether `path` is one of them.
    fn has(&self, path: &Path) -> bool {
        // (`Foo.olean.private` is the module's, beside `Foo.olean`; what lies in a directory `Foo` is another one's)
        let is_the_module_s = |its: &Vec<u8>| {
            let path = path.as_os_str().as_encoded_bytes();
            path.strip_prefix(its.as_slice()).is_some_and(|rest| {
                let is_below = |c: &u8| std::path::is_separator(char::from(*c));
                rest.first().is_none_or(|c| *c == b'.') && !rest.iter().any(is_below)
            })
        };
        // (one with all that's below it; what `..` leads to is anybody's)
        let is_temporary = |its: &PathBuf| {
            path.strip_prefix(its)
                .is_ok_and(|rest| !rest.components().any(|part| part == Component::ParentDir))
        };
        self.outputs().iter().any(is_the_module_s) || self.temporary().iter().any(is_temporary)
    }
}

/// What the process has, when it is a run itself.
struct Own {
    files: OwnFiles,
    /// Where it says to the build that has started it what its imports hold ([`read_environment`]).
    says: slean_base::sync::OnceLock<Says>,
}

static OWN: Own = Own {
    files: OwnFiles::new(),
    says: slean_base::sync::OnceLock::new(),
};

fn own_files<R>(f: impl FnOnce(&OwnFiles) -> R) -> R {
    match crate::stop::session_here() {
        Some(s) => f(s.own_files()),
        None => f(&OWN.files),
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
            own_files(|own| {
                own.outputs()
                    .push(path.into_os_string().into_encoded_bytes())
            });
        }
    }
    if let Some(note) = own_process_note(args) {
        own_files(|own| _ = own.note.set(directory.join(note)));
    }
}

/// The file, beside the one the module's run `lean args` writes, that is there when the module needs a
/// process of its own from the start: empty, or with [`BROKE`] in it.
pub fn own_process_note(args: &[String]) -> Option<PathBuf> {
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

/// What a run is told that would change something outside, or needs a process of its own, once it's over or has left.
pub(crate) const IS_OVER: &str = "the run of this file is over";

/// spec 044 FR48: for code that `does` what needs `what` of a process of its own: the error where its run shares one. The run leaves then, to
/// start over in such a process ([`crate::session::leave`]), or it can't any more ([`too_late`]).
pub fn own_process(what: &'static str, does: &str) -> Result<(), String> {
    if !crate::session::shares_process() {
        return Ok(());
    }
    Err(match crate::session::leave(what) {
        true => IS_OVER.into(),
        false => too_late(does),
    })
}

/// spec 044 FR48: whether an earlier run of the module that `lean args` runs said so
/// ([`note_needs_own_process`]), or was going on when the process it shared broke ([`BROKE`]).
pub fn needs_own_process(args: &[String]) -> bool {
    own_process_note(args).is_some_and(|note| note.exists())
}

/// What the note of a module says whose run was going on when the process it shared broke (FR51): one of those runs did it,
/// and nobody knows which.
pub(crate) const BROKE: &[u8] = b"a run of this module was going on when its process broke\n";

/// spec 044 FR51: the module that `lean args` runs ran in a process of its own and ended well: it isn't the one that broke
/// the process it had shared, or isn't any more, and may share one again.
pub fn ended_well_alone(args: &[String]) {
    if let Some(note) = own_process_note(args)
        && std::fs::read(&note).is_ok_and(|said| said == BROKE)
    {
        let _ = std::fs::remove_file(note);
    }
}

/// The run made the temporary file or directory `path`. It isn't an effect, but it is there: a run that
/// starts over elsewhere (FR48) would leave it behind.
pub(crate) fn made_temporary(path: &Path) {
    if let Some(s) = crate::stop::session_here() {
        s.stays();
    }
    own_files(|own| own.temporary().push(path.to_path_buf()));
    if crate::observe::is_for_nobody() {
        own_files(|own| {
            _ = own
                .nobodys()
                .insert(path.as_os_str().as_encoded_bytes().to_vec())
        });
    }
}

/// Whether the run made the temporary file `path` for nobody (`observe::for_nobody`), and it's still there.
pub(crate) fn is_nobodys(path: &[u8]) -> bool {
    own_files(|own| own.nobodys().contains(path))
}

/// spec 044 FR41: the calling thread is about to change the file or directory `path`: an [`effect`],
/// unless it is one of the run's own.
pub(crate) fn effect_on(path: &Path) {
    own_files(|own| _ = own.nobodys().remove(path.as_os_str().as_encoded_bytes()));
    // (its own are known by their whole names)
    let whole = match path.is_absolute() {
        true => None,
        false => crate::session::getcwd().ok().map(|dir| dir.join(path)),
    };
    if !own_files(|own| own.has(whole.as_deref().unwrap_or(path))) {
        effect()
    }
}

/// spec 044 FR39, FR41, FR62: slean's own code is about to write the file `path` because Lean code asked for it, and not by a function of `IO.FS`: it asks first what each of those asks.
/// An error where the run changes nothing outside any more, or leaves for this.
pub fn asks_to_write(path: &Path) -> Result<(), String> {
    if crate::io::refused().is_some() {
        return Err(IS_OVER.into());
    }
    effect_on(crate::session::resolve(path).as_deref().unwrap_or(path));
    Ok(())
}

/// [`asks_to_write`] for the run's own result, which nobody but slean's code writes, behind its last command: where `path` is what its options name, one that changes nothing else outside (spec 044
/// FR62) writes that all the same, and doesn't leave.
pub fn asks_to_write_its_result(path: &Path) -> Result<(), String> {
    let at = crate::session::resolve(path);
    match own_files(|own| own.has(at.as_deref().unwrap_or(path))) {
        true if crate::session::writes_its_own() => Ok(()),
        true => Err(IS_OVER.into()),
        false => asks_to_write(path),
    }
}
