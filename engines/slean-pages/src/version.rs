//! Whether the file that a page is made from still holds what the pack was compared with. A page may be made hours after that, in an
//! editor, once somebody has written into the file.
//!
//! The file's identity says it, where the kernel tells of every change ([`Told::All`]; elsewhere nothing is made late). It can be
//! another though no byte is: a second name was made for the file, or taken away. Then all of it is compared again.

#![forbid(unsafe_code)]

use crate::known::Known;
use slean_base::file::FileId;
use slean_base::sync::Arc;
use slean_base::sync::OnceLock;
use slean_olean::file::{Opened, Told};
use std::sync::atomic::{AtomicUsize, Ordering::AcqRel, Ordering::Acquire};

/// How many identities with which it was compared are remembered of a file. (Past these each page costs a comparison.)
const MOST: usize = 256;
/// How often it's tried again where the file changes meanwhile.
const ROUNDS: usize = 64;

/// What was worked out from the rows of one version of the file. (Another version has its own: whoever read other bytes for a moment
/// has put what they said here, and nobody asks this one any more.)
pub(crate) struct Worked {
    /// Each name's hash.
    pub(crate) names: Known,
    /// Each expression's word.
    pub(crate) exprs: Known,
}

impl Worked {
    /// Of so many names and expressions, nothing yet. `None` where the system gives no room.
    pub(crate) fn new([names, exprs]: [usize; 2]) -> Option<Worked> {
        Some(Worked {
            names: Known::new(names)?,
            exprs: Known::new(exprs)?,
        })
    }
}

/// Why nothing could be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Not {
    /// The file isn't the same any more, or keeps changing.
    TheSame,
    /// There isn't memory for what's worked out from it.
    EnoughMemory,
}

/// The file of a pack, and the identities that it had when its bytes were found to be the pack's.
pub(crate) struct Compared {
    file: Arc<Opened>,
    /// Whether an identity counts where the kernel doesn't tell of every change: for tests alone.
    anyhow: bool,
    good: Box<[OnceLock<(FileId, Worked)>]>,
    /// How many of `good` are taken.
    taken: AtomicUsize,
    rows: [usize; 2],
}

impl Compared {
    /// `file` held the pack's bytes when it had the identity with which it was opened; `rows`: how many names and expressions
    /// it has.
    pub(crate) fn new(file: Arc<Opened>, anyhow: bool, rows: [usize; 2]) -> Option<Compared> {
        let id = file.id();
        let of = Compared {
            file,
            anyhow,
            good: (0..MOST).map(|_| OnceLock::new()).collect(),
            taken: AtomicUsize::new(0),
            rows,
        };
        of.enter(id, Worked::new(rows)?);
        Some(of)
    }

    /// Whether it has the identity with which it was opened.
    pub(crate) fn is_as_opened(&self) -> bool {
        self.now() == Some(self.file.id())
    }

    fn now(&self) -> Option<FileId> {
        self.file.id_now().ok()
    }

    fn known(&self, id: FileId) -> Option<&Worked> {
        let taken = self.taken.load(Acquire).min(MOST);
        let good = self.good[..taken].iter().rev().filter_map(OnceLock::get);
        good.into_iter().find(|g| g.0 == id).map(|g| &g.1)
    }

    /// Its bytes are the pack's while it has the identity `id`, and `worked` was made of them.
    fn enter(&self, id: FileId, worked: Worked) {
        if let Some(slot) = self.good.get(self.taken.fetch_add(1, AcqRel)) {
            let _ = slot.set((id, worked));
        }
    }

    /// What `make` makes of the file while it holds the pack's bytes: it had one identity all the while, and was compared
    /// with that one, before or right after (`is_same` compares all of it).
    pub(crate) fn while_same<T>(
        &self,
        mut make: impl FnMut(&Worked) -> T,
        is_same: impl Fn() -> bool,
    ) -> Result<T, Not> {
        for _ in 0..ROUNDS {
            let id = self.now().ok_or(Not::TheSame)?;
            // (one that's written over is cut to nothing first: nothing of it is read then)
            if id.size() < self.file.id().size() {
                return Err(Not::TheSame);
            }
            if let Some(worked) = self.known(id) {
                let made = make(worked);
                if self.now() == Some(id) {
                    return Ok(made);
                }
                continue;
            }
            let id = self
                .settled()
                .filter(|id| id.size() >= self.file.id().size());
            let Some(id) = id else {
                continue;
            };
            let worked = Worked::new(self.rows).ok_or(Not::EnoughMemory)?;
            let made = make(&worked);
            let same = is_same();
            if self.now() == Some(id) {
                if !same {
                    return Err(Not::TheSame);
                }
                self.enter(id, worked);
                return Ok(made);
            }
        }
        Err(Not::TheSame)
    }

    /// The identity that it has, once that tells of every later change. (Right after a change the next one could have the same
    /// time: the clock's step is some milliseconds.)
    #[cold]
    fn settled(&self) -> Option<FileId> {
        for _ in 0..1000 {
            let (id, told) = self.file.told_now().ok()?;
            if told == Told::All || self.anyhow {
                return Some(id);
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::known::Word;
    use std::cell::Cell;
    use std::path::PathBuf;

    fn compared(name: &str) -> (PathBuf, Compared) {
        let path = std::env::temp_dir().join(format!("slean-late-{name}-{}", std::process::id()));
        std::fs::write(&path, "a").unwrap();
        let file = slean_olean::file::open(&path).unwrap();
        (path, Compared::new(file.into(), true, [1, 1]).unwrap())
    }

    /// spec 017 FR83: what's made while the file has the identity it was compared with stands, made once.
    #[test]
    fn what_is_made_of_the_same_file_stands() {
        let (path, c) = compared("same");
        let made = Cell::new(0);
        let make = |_: &Worked| made.replace(made.get() + 1);
        assert_eq!(c.while_same(make, || unreachable!()), Ok(0));
        assert!(c.is_as_opened() && made.get() == 1);
        std::fs::remove_file(path).unwrap();
    }

    /// spec 017 FR83: a file that is another by now is compared; one with other bytes gives nothing.
    #[test]
    fn another_files_bytes_make_nothing() {
        let (path, c) = compared("other");
        std::fs::write(&path, "bb").unwrap();
        assert_eq!(c.while_same(|_| (), || false), Err(Not::TheSame));
        assert!(!c.is_as_opened());
        std::fs::remove_file(path).unwrap();
    }

    /// spec 017 FR83: a second name for the file changes its identity, and no byte. It's compared once, and what was worked out before
    /// isn't asked any more.
    #[test]
    fn a_file_with_another_identity_is_compared_once() {
        let (path, c) = compared("link");
        let put = |w: &Worked| w.names.put(0, Some(7));
        c.while_same(put, || unreachable!()).unwrap();
        let link = path.with_extension("2");
        let _ = std::fs::remove_file(&link);
        std::fs::hard_link(&path, &link).unwrap();
        let seen = Cell::new(0);
        let same = || seen.replace(seen.get() + 1) == 0;
        let get = |w: &Worked| w.names.get(0);
        assert_eq!(c.while_same(get, same), Ok(Word::Unknown));
        c.while_same(put, same).unwrap();
        assert_eq!(c.while_same(get, same), Ok(Word::Is(7)));
        assert_eq!(seen.get(), 1);
        for file in [path, link] {
            std::fs::remove_file(file).unwrap();
        }
    }

    /// spec 017 FR83: bytes that were others while something was made of them, and are back when it's asked: what was made isn't
    /// taken, and nothing that was worked out from them is asked again.
    #[test]
    fn what_was_made_of_other_bytes_is_made_again() {
        let (path, c) = compared("back");
        let round = Cell::new(0);
        let write = |text: &str| {
            // (a later step of the clock, so that it's another identity)
            std::thread::sleep(std::time::Duration::from_millis(20));
            std::fs::write(&path, text).unwrap();
        };
        let make = |w: &Worked| {
            if round.replace(round.get() + 1) == 0 {
                write("b");
                w.names.put(0, Some(13));
                write("a");
                return ("b", w.names.get(0));
            }
            ("a", w.names.get(0))
        };
        let same = || std::fs::read(&path).unwrap() == b"a";
        assert_eq!(c.while_same(make, same), Ok(("a", Word::Unknown)));
        assert_eq!(round.get(), 2);
        std::fs::remove_file(path).unwrap();
    }
}
