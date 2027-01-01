//! What a process says of itself to the one that has started it: what it holds once its imports are there, since nobody else can tell its imports from what it takes on top of
//! them; and how far it has come, if it goes by what its module's commands had left when that was built last ([`GoesBy`]).
//!
//! spec 031 FR147: a module's `lean` that is a process of its own says it in a file that the `lake build` which has started it names ([`SLEAN_INTERNAL_IMPORTED`]). (`slean check`'s workers say it
//! in their answers: spec 033 FR11. What a run changes outside Lake asks for in a table, which a build that starts over has, too: `slean_rt::runs`.)

use crate::env::SLEAN_INTERNAL_IMPORTED;
use crate::sync::{Mutex, PoisonError};
use std::fs::File;
use std::io::{Read as _, Seek as _, Write as _};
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

/// spec 043 FR39: how far a run has come that was given what its module's commands had left when that was built last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GoesBy {
    /// It has given something of that back, and hasn't come to its end. If it ends now, whatever ended it (a program of the module's, a crash), all that it did counts for nothing.
    Them,
    /// The same, and something of that was refused.
    Refused,
    /// It has come to its end, or gave nothing back.
    Nothing,
}

impl GoesBy {
    /// What it says of each.
    const SAYS: [(GoesBy, &str); 3] = [
        (GoesBy::Them, "gives commands back\n"),
        (GoesBy::Refused, "one was refused\n"),
        (GoesBy::Nothing, "is through\n"),
    ];
}

/// The file in which a `lean` can say it that makes the module file `made`: empty until then, and gone with this. `None` where none can be made.
pub struct Asked {
    at: PathBuf,
    file: File,
}

impl Asked {
    pub fn of(made: &Path) -> Option<Asked> {
        // (called as a pack in the making, so that whoever clears away what a build has left that was stopped finds it)
        let pack = crate::part::Part::Slean.beside(made);
        let at = crate::replace::beside(&pack);
        let mut new = File::options();
        let file = new.read(true).write(true).create_new(true).open(&at).ok()?;
        Some(Asked { at, file })
    }

    /// How far the process came, which has ended. (By the file itself: somebody who clears away what's old may have taken its name.)
    pub fn goes_by(&self) -> std::io::Result<GoesBy> {
        let (mut file, mut text) = (&self.file, String::new());
        file.rewind()?;
        file.read_to_string(&mut text)?;
        let lines = text.split_inclusive('\n').rev();
        let says = |line| GoesBy::SAYS.iter().find(|(_, says)| *says == line);
        let last = lines.map(says).find_map(|says| says.map(|(how, _)| *how));
        Ok(last.unwrap_or(GoesBy::Nothing))
    }

    /// The variable that names it to the process.
    pub fn variable(&self) -> Option<(&'static str, &str)> {
        Some((SLEAN_INTERNAL_IMPORTED.name, self.at.to_str()?))
    }

    pub fn path(&self) -> &Path {
        &self.at
    }
}

impl Drop for Asked {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.at);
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
    let first = text.split_inclusive('\n').find_map(is);
    first.map_or(Said::NotYet, Said::Is)
}

/// Where a process says it, open from its first moment on: its own code can change the environment, and use up the files that it may open.
pub struct Says {
    at: PathBuf,
    /// None once something couldn't be written there.
    file: Mutex<Option<File>>,
}

impl Says {
    /// For `lean`, first thing in `main`: in the file `at`, for which it was asked. `None` where it can't: then the file is gone, so that nobody waits for it. (Whoever calls this takes the
    /// variable away that names the file: the programs that this process starts have nothing to say there.)
    pub fn new(at: PathBuf) -> Option<Says> {
        match File::options().write(true).open(&at) {
            Ok(file) => Some(Says {
                at,
                file: Mutex::new(Some(file)),
            }),
            Err(_) => {
                let _ = std::fs::remove_file(&at);
                None
            }
        }
    }

    /// `line`, whole or not at all: whether it's there.
    fn says(&self, line: &str) -> bool {
        let mut file = self.file.lock().unwrap_or_else(PoisonError::into_inner);
        let wrote = file
            .as_mut()
            .is_some_and(|file| file.write_all(line.as_bytes()).is_ok());
        if !wrote {
            // (nothing is to stand behind a part of a line)
            *file = None;
        }
        wrote
    }

    /// Its imports are there, so many `modules`. (The first time counts: [`said`].)
    pub fn are_there(&self, modules: usize) {
        if !self.says(&format!("{} {modules}\n", own())) {
            // (no room on the disk: nobody is to wait for it)
            let _ = std::fs::remove_file(&self.at);
        }
    }

    /// It has come so far: whether whoever has started it can know that. (The last time counts: [`Asked::goes_by`].)
    pub fn goes_by(&self, how: GoesBy) -> bool {
        let says = GoesBy::SAYS.iter().find(|(is, _)| *is == how);
        says.is_some_and(|(_, line)| self.says(line))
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
        // spec 043 FR39: the last word counts, and half a one doesn't; whoever has cleared the file's name away takes nothing of it
        assert_eq!(asked.goes_by().unwrap(), GoesBy::Nothing);
        for how in [GoesBy::Them, GoesBy::Nothing, GoesBy::Them, GoesBy::Refused] {
            assert!(says.goes_by(how));
            assert_eq!(asked.goes_by().unwrap(), how);
        }
        assert!(says.says("is thr"));
        std::fs::remove_file(&path).unwrap();
        assert_eq!(asked.goes_by().unwrap(), GoesBy::Refused);
        drop((says, asked));
        assert_eq!(said(&path), Said::Never);
        assert!(Says::new(path.clone()).is_none() && !path.exists());
        assert!(Asked::of(&dir.join("no such directory/M.slean")).is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
