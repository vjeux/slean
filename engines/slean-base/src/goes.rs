//! spec 017 FR77: the file that Lake is about to have made again. Lake takes it away first, and whoever makes the new one may count on that: a script that adds to
//! what's there, or asks whether there is anything. But another `lake build` of the same project comes for the file meanwhile, to link or to load it, and finds none.
//!
//! So it stays until the code that makes the new one looks at anything outside Lean, starts a program or a task, or tells another thread something or waits to hear from one: then it goes, first ([`now`]). slean's own code besides, which
//! reads that code from a module's file, say, has it go only where it comes to the file itself ([`before`]). Lake's own commands put the new file in its place by a rename, and tell
//! nobody of the old one: they take it over ([`take`]), and nobody ever finds the place empty.

use crate::desks::Apart;
use crate::file::{FileId, Kind};
use crate::natives::{self, Before};
use crate::sync::{Arc, Mutex, MutexGuard};
use std::cell::{Cell, RefCell};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// A file that's to be gone for whoever makes it again, and is still there. It goes with this at the latest, unless another one is there by then, which somebody has made
/// since.
pub struct Goes {
    path: PathBuf,
    was: FileId,
    /// What takes it away, if that's still to be done: by its own thread, or by one that brings code into the process that looks at files itself, and which any thread may run.
    remove: Arc<Before>,
}

/// How many all threads have. While there's none, nobody asks for its own thread's: that's one load at each of the many places that say [`now`]. (A thread that has one has
/// counted it before, and finds it here.)
static COUNT: Apart<AtomicUsize> = Apart(AtomicUsize::new(0));

thread_local! {
    /// The one that the code on this thread makes again.
    static FILE: RefCell<Option<Goes>> = const { RefCell::new(None) };
    /// Whether it's Lake's own code that runs, which looks at other files alone ([`apart`]).
    static APART: Cell<bool> = const { Cell::new(false) };
}

crate::noted! {
    pub(crate) fn note { apart: cell(APART), file: none(FILE) }
}

/// Runs `make`, which makes the file at `path` again: for it there's none, `remove` having taken it away before it can look. If `make` leaves the very file of before
/// there, since it failed or did nothing, that goes too. (What isn't a file goes first, or `remove` says why it can't.)
pub fn gone_for<T>(
    path: &Path,
    remove: impl FnOnce() + Send + 'static,
    make: impl FnOnce() -> T,
) -> T {
    // (one that's made inside of another one's making may look at that)
    now();
    let is_a_file = |was: &FileId| matches!(was.kind(), Kind::File | Kind::Link);
    let Some(was) = FileId::at(path, false).filter(is_a_file) else {
        remove();
        return make();
    };
    let goes = Goes::new(path, was, Box::new(remove));
    // (code that isn't slean's asks the system itself, and nobody hears of it: whoever brings it has this one, or it's known here)
    if natives::foreign_code() {
        goes.now();
        return make();
    }
    let file = crate::scoped::replace(&FILE, Some(goes));
    let _apart = crate::scoped::set(&APART, false);
    let made = make();
    drop(file.finish());
    made
}

/// Whether any thread has one.
#[inline(always)]
pub fn is_one() -> bool {
    COUNT.0.load(Ordering::Relaxed) != 0
}

/// Lean code on this thread is about to look at something outside Lean, to start a program or a task, or to tell another thread something or ask one for something, which may look
/// then.
#[inline(always)]
pub fn now() {
    if is_one() {
        of_this_thread();
    }
}

#[cold]
#[inline(never)]
fn of_this_thread() {
    if !APART.get() {
        let goes = FILE.with(|file| file.try_borrow_mut().ok()?.take());
        goes.into_iter().for_each(Goes::now);
    }
}

/// slean's own code on this thread is about to look at `path`.
#[inline(always)]
pub(crate) fn before(path: &Path) {
    #[cold]
    #[inline(never)]
    fn sees(path: &Path) -> bool {
        let is = |file: &Option<Goes>| file.as_ref().is_some_and(|goes| goes.is_seen_at(path));
        FILE.with(|file| file.try_borrow().is_ok_and(|file| is(&file)))
    }
    if is_one() && sees(path) {
        now();
    }
}

/// Runs `make`, code of Lake's own, which makes its file by [`take`] or puts it in place whole, and looks at others alone.
pub fn apart<T>(make: impl FnOnce() -> T) -> T {
    let _apart = crate::scoped::set(&APART, true);
    make()
}

/// The file at `path`, if it's the one that's to be gone, for whoever puts the new one in its place.
pub fn take(path: &Path) -> Option<Goes> {
    FILE.with(|file| {
        let mut file = file.try_borrow_mut().ok()?;
        file.take_if(|goes| goes.path == path)
    })
}

pub(crate) fn lock<T>(of: &Mutex<T>) -> MutexGuard<'_, T> {
    of.lock().unwrap_or_else(|e| e.into_inner())
}

pub(crate) fn run(remove: &mut Option<Box<dyn FnOnce() + Send>>) {
    if let Some(remove) = remove.take() {
        // (it has this one's lock, and doesn't come here again)
        apart(remove);
    }
}

impl Goes {
    fn new(path: &Path, was: FileId, remove: Box<dyn FnOnce() + Send>) -> Goes {
        COUNT.0.fetch_add(1, Ordering::Relaxed);
        let remove = Arc::new(Mutex::new(Some(remove)));
        natives::before_the_next(&remove);
        Goes {
            path: path.to_owned(),
            was,
            remove,
        }
    }

    /// Whether who looks at `path` can see it: by any of its names, or in its directory.
    fn is_seen_at(&self, path: &Path) -> bool {
        let is = |file: &Path| path == file || FileId::at(path, true) == FileId::at(file, true);
        !path.is_absolute() || is(&self.path) || self.path.parent().is_none_or(is)
    }

    /// It goes, whatever is there by now.
    pub fn now(self) {
        run(&mut lock(&self.remove));
    }

    /// Has `put` put the new one in its place. If that fails, this one goes.
    pub fn replaced_by<E>(self, put: impl FnOnce() -> Result<(), E>) -> Result<(), E> {
        // (nobody takes it away any more: that would be the new one)
        let remove = lock(&self.remove).take();
        let done = put();
        *lock(&self.remove) = remove.filter(|_| done.is_err());
        done
    }
}

impl Drop for Goes {
    fn drop(&mut self) {
        let mut remove = lock(&self.remove);
        if remove.is_some() && FileId::at(&self.path, false) == Some(self.was) {
            run(&mut remove);
        }
        drop(remove);
        COUNT.0.fetch_sub(1, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR77: a file that's made again stays until its maker looks or starts something, or puts the new one there. A maker that fails or does nothing
    /// leaves none, and what somebody else has put there meanwhile stays.
    #[test]
    fn a_file_that_is_made_again_stays_until_somebody_looks() {
        let dir = std::env::temp_dir().join(format!("slean-goes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("made");
        let old = || std::fs::write(&path, "old").unwrap();
        let there = || std::fs::read_to_string(&path).ok();
        let gone_for = |make: &dyn Fn()| {
            old();
            let at = path.clone();
            super::gone_for(&path, move || std::fs::remove_file(at).unwrap(), make);
            there()
        };
        // one that looks
        let looks = || {
            assert_eq!(there().as_deref(), Some("old"));
            now();
            assert_eq!(there(), None);
            now();
            std::fs::write(&path, "new").unwrap();
        };
        assert_eq!(gone_for(&looks).as_deref(), Some("new"));
        // slean's own readers, by its name, by another one and in its directory; and at others
        let link = dir.join("link");
        #[cfg(unix)]
        std::os::unix::fs::symlink(&path, &link).unwrap();
        for at in [&path, &link] {
            assert_eq!(gone_for(&|| assert!(!crate::observe::exists(at))), None);
        }
        let list = || {
            let names = crate::observe::read_dir_names(&dir).unwrap();
            assert!(!names.contains(&"made".into()));
        };
        assert_eq!(gone_for(&list), None);
        let others = || {
            assert!(!crate::observe::exists(dir.join("another")));
            assert_eq!(there().as_deref(), Some("old"));
        };
        assert_eq!(gone_for(&others), None);
        // one that does nothing, or that looks at others alone
        assert_eq!(gone_for(&|| ()), None);
        assert_eq!(gone_for(&|| apart(now)), None);
        // one that puts the new one there
        let puts = || {
            apart(|| {
                now();
                assert!(take(&dir.join("another")).is_none());
                let goes = take(&path).unwrap();
                now();
                assert_eq!(there().as_deref(), Some("old"));
                goes.replaced_by(|| crate::replace::replace_file(&path, b"new"))
                    .unwrap();
            });
        };
        assert_eq!(gone_for(&puts).as_deref(), Some("new"));
        // one that finds that the very same one is the new one, one that can't put it there, and one that gives up
        let replaced = |put: Result<(), ()>| {
            gone_for(&|| assert_eq!(take(&path).unwrap().replaced_by(|| put), put))
        };
        assert_eq!(replaced(Ok(())).as_deref(), Some("old"));
        assert_eq!(replaced(Err(())), None);
        assert_eq!(gone_for(&|| drop(take(&path))), None);
        // another thread brings code into the process that nobody hears of
        let brings = || {
            crate::thread::spawn(natives::one_comes).join().unwrap();
            assert_eq!(there(), None);
        };
        assert_eq!(gone_for(&brings), None);
        // this one does, and what takes the file away says that it looks
        old();
        let at = path.clone();
        let remove = move || {
            now();
            std::fs::remove_file(at).unwrap();
        };
        super::gone_for(&path, remove, || {
            natives::one_comes();
            assert_eq!(there(), None);
        });
        // somebody else has put one there
        let anothers = || crate::replace::replace_file(&path, b"another's").unwrap();
        assert_eq!(gone_for(&anothers).as_deref(), Some("another's"));
        // what isn't a file goes before anybody runs
        std::fs::remove_file(&path).unwrap();
        std::fs::create_dir(&path).unwrap();
        let at = path.clone();
        let remove = move || std::fs::remove_dir(at).unwrap();
        super::gone_for(&path, remove, || assert!(!path.exists()));
        // and behind it nobody's file goes
        old();
        now();
        assert!(take(&path).is_none());
        assert_eq!(there().as_deref(), Some("old"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
