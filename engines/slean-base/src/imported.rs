//! What a process says of itself to the one that has started it: what it holds once its imports are there, since nobody else can tell its imports from what it takes on top of
//! them; and whether it has changed something outside.
//!
//! spec 031 FR147, spec 044 FR41: a module's `lean` that is a process of its own says both in a file that the `lake build` which has started it names
//! ([`SLEAN_INTERNAL_IMPORTED`]), each in a line. (`slean verify-batch`'s workers say what they hold in their answers: spec 033 FR11. On Linux and macOS Lake asks for the
//! changes in a table, which a build that starts over has, too: `slean_rt::runs`.)

use crate::env::SLEAN_INTERNAL_IMPORTED;
use crate::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use std::fs::File;
use std::io::{Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

/// What a process holds whose imports are there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Imported {
    /// The bytes of its own.
    pub own: u64,
    /// How many modules it has imported, those of Lean's own library among them.
    pub modules: u64,
}

/// What a process has said by now.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Said {
    NotYet,
    /// It can't say it, and won't.
    Never,
    Is(Imported),
}

/// What this process holds of its own, now that its imports are there, in bytes.
pub fn own() -> u64 {
    crate::mem::held().own
}

/// The file in which a `lean` can say it that makes the module file `made`: empty until then, and gone with this. `None` where none can be made.
pub struct Asked(PathBuf);

impl Asked {
    pub fn of(made: &Path) -> Option<Asked> {
        // (called as a pack in the making, so that whoever clears away what a build has left that was stopped finds it)
        let pack = crate::part::Part::Slean.beside(made);
        let asked = Asked(crate::replace::beside(&pack));
        File::create_new(&asked.0).ok()?;
        Some(asked)
    }

    /// The variable that names it to the process.
    pub fn variable(&self) -> Option<(&'static str, &str)> {
        Some((SLEAN_INTERNAL_IMPORTED.name, self.0.to_str()?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    /// Whether the process has changed something outside, or may have. It hasn't where the file begins with [`UNCHANGED`]: the process alone writes that, and takes it back before it changes
    /// something ([`Says::changes`]). So whatever else is wrong, on its side or on this one, says that it may have.
    pub fn has_changed_something(&self) -> bool {
        !std::fs::read(&self.0).is_ok_and(|said| said.starts_with(UNCHANGED))
    }
}

/// The file's first line, where the process says whether it changes something: it has changed nothing by now.
const UNCHANGED: &[u8] = b"unchanged\n";
/// The same line once it changes something. (As long as the other, over which it's written: that needs no room on the disk.)
const CHANGED: &[u8] = b"changed..\n";

impl Drop for Asked {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// What's said in the file `asked`.
pub fn said(asked: &Path) -> Said {
    let Ok(text) = std::fs::read_to_string(asked) else {
        return Said::Never;
    };
    // (whole once its line ends)
    let is = |line: &str| {
        let (own, modules) = line.strip_suffix('\n')?.split_once(' ')?;
        let (own, modules) = (own.parse().ok()?, modules.parse().ok()?);
        Some(Imported { own, modules })
    };
    let mut lines = text.split_inclusive('\n');
    lines.find_map(is).map_or(Said::NotYet, Said::Is)
}

/// Where a process says it, open from its first moment on: its own code can change the environment, and use up the files that it may open.
pub struct Says {
    at: PathBuf,
    file: Mutex<File>,
    /// Set once it has said that it changes something.
    changed: OnceLock<()>,
}

impl Says {
    /// For `lean`, first thing in `main`: in the file `at`, for which it was asked; with `of_changes` it says there, too, that it has changed nothing by now. `None` where it can't: then
    /// the file is gone, so that nobody waits for it. (Whoever calls this takes the variable away that names the file: the programs that this process starts have nothing to say there.)
    pub fn new(at: PathBuf, of_changes: bool) -> Option<Says> {
        let begins = || {
            let mut file = File::options().write(true).open(&at)?;
            if of_changes {
                file.write_all(UNCHANGED)?;
            }
            Ok::<_, std::io::Error>(file)
        };
        match begins() {
            Ok(file) => Some(Says {
                at,
                file: Mutex::new(file),
                changed: OnceLock::new(),
            }),
            Err(_) => {
                let _ = std::fs::remove_file(&at);
                None
            }
        }
    }

    fn file(&self) -> MutexGuard<'_, File> {
        self.file.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// It's about to change something outside, and takes back that it has changed nothing: when this returns that's said, whichever thread was the first. Where it can't, the process ends: it
    /// changes nothing of which the other one would think that nothing was changed.
    pub fn changes(&self) {
        self.changed.get_or_init(|| self.takes_it_back());
    }

    fn takes_it_back(&self) {
        let mut file = self.file();
        let writes = file
            .seek(SeekFrom::Start(0))
            .and_then(|_| file.write_all(CHANGED));
        let said = writes
            .or_else(|_| file.set_len(0))
            .or_else(|_| std::fs::remove_file(&self.at));
        if let Err(e) = said {
            let at = self.at.display();
            crate::panic::abort_with(&format!("slean: `{at}` can't be written: {e}"))
        }
    }

    /// Its imports are there, so many `modules`. (The first time counts: [`said`].)
    pub fn are_there(&self, modules: usize) {
        let says = format!("{} {modules}\n", own());
        let mut file = self.file();
        let wrote = file
            .seek(SeekFrom::End(0))
            .and_then(|_| file.write_all(says.as_bytes()));
        if wrote.is_err() {
            // (no room on the disk: nobody is to wait for it)
            let _ = std::fs::remove_file(&self.at);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR147: what a process says of its imports is read whole or not at all, once; and that it can't say it is no wait for ever.
    #[test]
    fn a_process_says_once_that_its_imports_are_there() {
        let dir = std::env::temp_dir().join(format!("slean-imported-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let asked = Asked::of(&dir.join("M.olean")).unwrap();
        let path = asked.path().to_owned();
        assert!(crate::replace::is_beside(&path, &dir.join("M.slean")));
        assert_eq!(said(&path), Said::NotYet);
        std::fs::write(&path, "5000 11").unwrap();
        assert_eq!(said(&path), Said::NotYet, "somebody is writing it");
        std::fs::write(&path, "").unwrap();
        let says = Says::new(path.clone(), false).unwrap();
        says.are_there(11125);
        let Said::Is(first) = said(&path) else {
            panic!("{:?}", said(&path));
        };
        assert!(first.modules == 11125 && first.own > 1 << 16, "{first:?}");
        says.are_there(7);
        assert_eq!(said(&path), Said::Is(first));
        drop((says, asked));
        assert_eq!(said(&path), Said::Never);
        assert!(Says::new(path.clone(), false).is_none() && !path.exists());
        assert!(Asked::of(&dir.join("no such directory/M.slean")).is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 044 FR41: that a process has changed nothing outside is believed only where it says so itself. It takes that back before it changes something, beside what its imports hold,
    /// whichever comes first.
    #[test]
    fn a_process_says_that_it_has_changed_nothing_until_it_does() {
        let dir = std::env::temp_dir().join(format!("slean-changes-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for imports_first in [true, false] {
            let asked = Asked::of(&dir.join("M.olean")).unwrap();
            let path = asked.path();
            assert!(asked.has_changed_something(), "nobody has said anything");
            let says = Says::new(path.to_owned(), true).unwrap();
            assert_eq!(said(path), Said::NotYet);
            assert!(!asked.has_changed_something());
            if imports_first {
                says.are_there(11);
                assert!(!asked.has_changed_something());
            }
            says.changes();
            assert!(asked.has_changed_something());
            if !imports_first {
                assert_eq!(said(path), Said::NotYet);
                says.are_there(11);
            }
            assert!(asked.has_changed_something());
            let is = said(path);
            assert!(
                matches!(is, Said::Is(Imported { modules: 11, .. })),
                "{is:?}"
            );
            std::fs::remove_file(path).unwrap();
            assert!(asked.has_changed_something());
        }
        // (what's there and can't be read says nothing: a build may have no file left that it may open, of which macOS allows 256)
        let asked = Asked::of(&dir.join("M.olean")).unwrap();
        std::fs::remove_file(asked.path()).unwrap();
        std::fs::create_dir(asked.path()).unwrap();
        assert!(asked.has_changed_something());
        // (one that says nothing of its changes, as on Linux)
        let asked = Asked::of(&dir.join("N.olean")).unwrap();
        let says = Says::new(asked.path().to_owned(), false).unwrap();
        says.are_there(11);
        assert!(asked.has_changed_something());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
