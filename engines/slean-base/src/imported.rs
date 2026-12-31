//! What a process says of itself to the one that has started it: what it holds once its imports are there, since nobody else can tell its imports from what it takes on top of
//! them.
//!
//! spec 031 FR147: a module's `lean` that is a process of its own says it in a file that the `lake build` which has started it names ([`SLEAN_INTERNAL_IMPORTED`]). (`slean check`'s workers say it
//! in their answers: spec 033 FR11. What a run changes outside Lake asks for in a table, which a build that starts over has, too: `slean_rt::runs`.)

use crate::env::SLEAN_INTERNAL_IMPORTED;
use crate::sync::{Mutex, PoisonError};
use std::fs::File;
use std::io::Write as _;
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
}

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
    let first = text.split_inclusive('\n').next();
    first.and_then(is).map_or(Said::NotYet, Said::Is)
}

/// Where a process says it, open from its first moment on: its own code can change the environment, and use up the files that it may open.
pub struct Says {
    at: PathBuf,
    file: Mutex<File>,
}

impl Says {
    /// For `lean`, first thing in `main`: in the file `at`, for which it was asked. `None` where it can't: then the file is gone, so that nobody waits for it. (Whoever calls this takes the
    /// variable away that names the file: the programs that this process starts have nothing to say there.)
    pub fn new(at: PathBuf) -> Option<Says> {
        match File::options().write(true).open(&at) {
            Ok(file) => Some(Says {
                at,
                file: Mutex::new(file),
            }),
            Err(_) => {
                let _ = std::fs::remove_file(&at);
                None
            }
        }
    }

    /// Its imports are there, so many `modules`. (The first time counts: [`said`].)
    pub fn are_there(&self, modules: usize) {
        let says = format!("{} {modules}\n", own());
        let mut file = self.file.lock().unwrap_or_else(PoisonError::into_inner);
        if file.write_all(says.as_bytes()).is_err() {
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
        let says = Says::new(path.clone()).unwrap();
        says.are_there(11125);
        let Said::Is(first) = said(&path) else {
            panic!("{:?}", said(&path));
        };
        assert!(first.modules == 11125 && first.own > 1 << 16, "{first:?}");
        says.are_there(7);
        assert_eq!(said(&path), Said::Is(first));
        drop((says, asked));
        assert_eq!(said(&path), Said::Never);
        assert!(Says::new(path.clone()).is_none() && !path.exists());
        assert!(Asked::of(&dir.join("no such directory/M.slean")).is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
