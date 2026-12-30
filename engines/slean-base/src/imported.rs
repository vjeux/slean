//! What a process holds once its imports are there, which it says itself: nobody else can tell its imports from what it takes on top of them.
//!
//! spec 031 FR147: a module's `lean` that is a process of its own says it in a file that the `lake build` which has started it names ([`SLEAN_INTERNAL_IMPORTED`]). (`slean
//! verify-batch`'s workers say it in their answers: spec 033 FR11.)

use crate::env::SLEAN_INTERNAL_IMPORTED;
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
        std::fs::File::create_new(&asked.0).ok()?;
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
    let is = || {
        let (own, modules) = text.strip_suffix('\n')?.split_once(' ')?;
        let (own, modules) = (own.parse().ok()?, modules.parse().ok()?);
        Some(Imported { own, modules })
    };
    is().map_or(Said::NotYet, Said::Is)
}

/// For `lean`: its imports are there, so many `modules`.
pub fn are_there(modules: usize) {
    if let Some(asked) = SLEAN_INTERNAL_IMPORTED.get() {
        say(Path::new(&asked), modules);
    }
}

fn say(asked: &Path, modules: usize) {
    // (once: the user's code may start another `lean`, which has the variable, too)
    if said(asked) != Said::NotYet {
        return;
    }
    let says = format!("{} {modules}\n", own());
    let file = std::fs::File::options().write(true).open(asked);
    let wrote = file.and_then(|mut file| std::io::Write::write_all(&mut file, says.as_bytes()));
    if wrote.is_err() {
        // (no room on the disk: nobody is to wait for it)
        let _ = std::fs::remove_file(asked);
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
        say(&path, 11125);
        let Said::Is(first) = said(&path) else {
            panic!("{:?}", said(&path));
        };
        assert!(first.modules == 11125 && first.own > 1 << 16, "{first:?}");
        say(&path, 7);
        assert_eq!(said(&path), Said::Is(first));
        drop(asked);
        assert_eq!(said(&path), Said::Never);
        say(&path, 7);
        assert!(!path.exists());
        assert!(Asked::of(&dir.join("no such directory/M.slean")).is_none());
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
