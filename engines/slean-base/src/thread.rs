//! spec 010 FR95: the threads that slean starts.
//!
//! std lets go of a thread that nobody joins by the C library's `pthread_detach`, and glibc's reads the thread's memory once more
//! after it has let go of it (its bug 19951). A thread that ends at that moment frees that memory itself, being nobody's any more, or
//! the next thread that ends does; and the process ends with a segmentation fault. A burst of a few dozen helpers, which all end as
//! soon as nothing is left to do, met that once in some thousand runs.
//!
//! So a thread of slean's is let go of by itself, as the last thing that it does: whoever has it and doesn't join it gives it its own
//! handle. One that is past its work by then is joined. Otherwise what's here is std's, by the same names; `cargo xtask
//! concurrency-check` keeps std's own out of slean's crates.

use crate::sync::{Arc, Mutex, PoisonError, waiting};
use std::io;

/// What a program of slean's says as it ends where the system refuses it a thread: stock Lean's words.
pub const REFUSED: &str = "failed to create thread";

/// The stack of a thread that says nothing of it: std's own size, which it would else read from `RUST_MIN_STACK`, whatever that is there for.
const STACK: usize = 2 << 20;

/// Who has a thread.
enum Whose<H> {
    /// Whoever started it.
    Theirs,
    /// The thread itself, by std's handle `H` of it, which was dropped.
    Its(H),
    /// Whoever started it, for good: it is past its work.
    Past,
}

type Shared<H> = Arc<Mutex<Whose<H>>>;

/// In a thread's work: dropped as that ends, a panic's way too.
struct Work<H>(Shared<H>);

impl<H> Drop for Work<H> {
    fn drop(&mut self) {
        let mut whose = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let was = std::mem::replace(&mut *whose, Whose::Past);
        drop(whose);
        // (the thread lets go of itself here, if it has to)
        drop(was);
    }
}

/// `f` as the work of a thread of which std's handle is an `H`.
fn work<T, H, F: FnOnce() -> T>(f: F) -> (impl FnOnce() -> T + use<T, H, F>, Shared<H>) {
    let whose: Shared<H> = Arc::new(Mutex::new(Whose::Theirs));
    let work = Work(whose.clone());
    let run = move || {
        let _work = work;
        f()
    };
    (run, whose)
}

/// Whoever has the thread of `handle` doesn't join it: the handle goes to the thread, or comes back where it is past its work. (It's
/// joined then, which waits for the thread's thread-locals to go and no more. So whoever drops a handle may hold a lock that a
/// thread's work takes, as the task manager does, but none that is taken after it.)
fn let_go<H>(handle: H, whose: &Shared<H>) -> Option<H> {
    let mut whose = whose.lock().unwrap_or_else(PoisonError::into_inner);
    if let Whose::Past = *whose {
        return Some(handle);
    }
    *whose = Whose::Its(handle);
    None
}

/// A thread that was started, for whoever has it: dropped, it lets go of the thread.
pub(crate) struct Started(
    Option<std::thread::JoinHandle<()>>,
    Shared<std::thread::JoinHandle<()>>,
);

impl Started {
    pub(crate) fn join(mut self) -> std::thread::Result<()> {
        self.0.take().expect("there until it's joined").join()
    }
}

/// What a thread gives, once its work is done.
type Made<T> = Arc<Mutex<Option<std::thread::Result<T>>>>;

/// std's `JoinHandle`: dropped, it lets go of the thread.
pub struct JoinHandle<T>(Started, Made<T>);

impl<T> JoinHandle<T> {
    pub fn join(self) -> std::thread::Result<T> {
        self.0.join()?;
        let made = self.1.lock().unwrap_or_else(PoisonError::into_inner).take();
        made.expect("made by a thread that has ended")
    }

    pub fn is_finished(&self) -> bool {
        self.0.0.as_ref().is_none_or(|h| h.is_finished())
    }

    /// The thread alone, for who doesn't ask for what it gives.
    pub(crate) fn itself(self) -> Started {
        self.0
    }
}

impl Drop for Started {
    fn drop(&mut self) {
        if let Some(h) = self.0.take()
            && let Some(h) = let_go(h, &self.1)
        {
            let _waiting = waiting();
            // (nobody hears of the panic of a thread that nobody joins)
            let _ = h.join();
        }
    }
}

/// std's `ScopedJoinHandle`: dropped, it lets go of the thread, which the scope waits for.
pub struct ScopedJoinHandle<'scope, T>(
    Option<std::thread::ScopedJoinHandle<'scope, T>>,
    Shared<std::thread::ScopedJoinHandle<'scope, T>>,
);

impl<T> ScopedJoinHandle<'_, T> {
    pub fn join(mut self) -> std::thread::Result<T> {
        self.0.take().expect("there until it's joined").join()
    }

    pub fn is_finished(&self) -> bool {
        self.0.as_ref().is_none_or(|h| h.is_finished())
    }
}

impl<T> Drop for ScopedJoinHandle<'_, T> {
    fn drop(&mut self) {
        if let Some(h) = self.0.take()
            && let Some(h) = let_go(h, &self.1)
        {
            let waiting = waiting();
            let ended = h.join();
            drop(waiting);
            if let Err(p) = ended
                && !std::thread::panicking()
            {
                // (a scope ends with the panic of a thread of its own that nobody joined, and this one is joined)
                std::panic::resume_unwind(p);
            }
        }
    }
}

/// std's `Scope`, which [`crate::sync::scope`] makes.
#[derive(Clone, Copy)]
pub struct Scope<'scope, 'env: 'scope>(&'scope std::thread::Scope<'scope, 'env>);

impl<'scope, 'env> Scope<'scope, 'env> {
    pub(crate) fn of(s: &'scope std::thread::Scope<'scope, 'env>) -> Self {
        Scope(s)
    }

    pub fn spawn<F, T>(self, f: F) -> ScopedJoinHandle<'scope, T>
    where
        F: FnOnce() -> T + Send + 'scope,
        T: Send + 'scope,
    {
        (Builder::new().spawn_scoped(self, f)).expect(REFUSED)
    }
}

/// Whether the system refused it for want of room: too many threads and processes, or too little memory for one more.
pub fn is_want_of_room(e: &io::Error) -> bool {
    // OUTOFMEMORY, NO_PROC_SLOTS, MAX_THRDS_REACHED, NO_SYSTEM_RESOURCES, COMMITMENT_LIMIT (the memory that Windows has promised is all that there is, with its
    // paging file), NOT_ENOUGH_QUOTA: Windows' numbers that std has no kind for
    let of_windows = || matches!(e.raw_os_error(), Some(14 | 89 | 164 | 1450 | 1455 | 1816));
    matches!(
        e.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::OutOfMemory
    ) || cfg!(windows) && of_windows()
}

/// spec 010 FR116: what `start` gives, a process. While the system refuses it for want of room, one of the desks' threads that sleeps ends, and it's
/// asked again. So it's refused only if none sleeps any more; or where the caller holds a lock of slean's, who may wait for no thread's end.
pub fn with_room<T>(mut start: impl FnMut() -> io::Result<T>) -> io::Result<T> {
    loop {
        let started = start();
        let is_refused = started.as_ref().is_err_and(is_want_of_room);
        if !is_refused || !crate::desks::one_ends() {
            return started;
        }
    }
}

/// What a thread is to do, kept here until one does it: std lets go of what it was given for a thread that the system refuses.
struct Waits<F>(Arc<Mutex<Option<F>>>);

impl<F> Waits<F> {
    fn new(f: F) -> Waits<F> {
        Waits(Arc::new(Mutex::new(Some(f))))
    }

    /// For a thread that's asked for. It's done once.
    fn by_one<T>(&self) -> impl FnOnce() -> T + use<T, F>
    where
        F: FnOnce() -> T,
    {
        let its = self.0.clone();
        move || {
            let f = its.lock().unwrap_or_else(PoisonError::into_inner).take();
            f.expect("a thread that's refused does nothing")()
        }
    }
}

/// std's `Builder`.
#[must_use = "must eventually spawn the thread"]
#[derive(Debug)]
pub struct Builder {
    name: Option<String>,
    stack: usize,
    is_the_desks: bool,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    pub fn new() -> Builder {
        Builder {
            name: None,
            stack: STACK,
            is_the_desks: false,
        }
    }

    pub fn name(self, name: String) -> Builder {
        let name = Some(name);
        Builder { name, ..self }
    }

    pub fn stack_size(self, stack: usize) -> Builder {
        Builder { stack, ..self }
    }

    /// It's one of the desks' own: where the system refuses it, none of the others does what it was to do.
    pub(crate) fn of_the_desks(self) -> Builder {
        let is_the_desks = true;
        Builder {
            is_the_desks,
            ..self
        }
    }

    fn of_std(&self) -> std::thread::Builder {
        let thread = std::thread::Builder::new().stack_size(self.stack);
        match &self.name {
            Some(name) => thread.name(name.clone()),
            None => thread,
        }
    }

    /// Where the system refuses it for want of room, one of the desks' threads that sleeps does what it was to do, and ends after that as this one would
    /// ([`crate::desks::goes_over`]). So it's refused only if none sleeps that has as much stack. Nobody is waited for: the caller may hold any lock but the desks' own.
    pub fn spawn<F, T>(self, f: F) -> io::Result<JoinHandle<T>>
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        crate::step::spoils("another thread");
        let made: Made<T> = Arc::new(Mutex::new(None));
        let to = made.clone();
        let waits = Waits::new(move || {
            // (whoever joins it hears of a panic)
            let its = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
            *to.lock().unwrap_or_else(PoisonError::into_inner) = Some(its);
        });
        let (work, whose) = work(waits.by_one());
        let started = match self.of_std().spawn(work) {
            Ok(h) => Started(Some(h), whose),
            Err(e) if !self.is_the_desks && is_want_of_room(&e) => {
                crate::desks::goes_over(self.stack, waits.by_one()).ok_or(e)?
            }
            Err(e) => return Err(e),
        };
        Ok(JoinHandle(started, made))
    }

    /// (What it does borrows from the caller's stack, so none of the desks' can do it: one ends for it, [`with_room`].)
    pub fn spawn_scoped<'scope, F, T>(
        self,
        scope: Scope<'scope, '_>,
        f: F,
    ) -> io::Result<ScopedJoinHandle<'scope, T>>
    where
        F: FnOnce() -> T + Send + 'scope,
        T: Send + 'scope,
    {
        crate::step::spoils("another thread");
        let waits = Waits::new(f);
        with_room(|| {
            let (work, whose) = work(waits.by_one());
            let started = self.of_std().spawn_scoped(scope.0, work)?;
            Ok(ScopedJoinHandle(Some(started), whose))
        })
    }
}

/// std's `thread::spawn`.
pub fn spawn<F, T>(f: F) -> JoinHandle<T>
where
    F: FnOnce() -> T + Send + 'static,
    T: Send + 'static,
{
    (Builder::new().spawn(f)).expect(REFUSED)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::thread::ThreadId;

    /// A handle that says on which thread it goes.
    struct Told(mpsc::Sender<ThreadId>);

    impl Drop for Told {
        fn drop(&mut self) {
            let _ = self.0.send(std::thread::current().id());
        }
    }

    /// spec 010 FR95: a thread that somebody lets go of has its handle, and lets go of itself once its work is done; one that is past
    /// its work leaves the handle to whoever had it.
    #[test]
    fn a_thread_lets_go_of_itself() {
        let (tell, told) = mpsc::channel();
        let (go, wait) = mpsc::channel::<()>();
        let (run, whose) = work(move || wait.recv());
        let thread = std::thread::spawn(run);
        assert!(let_go(Told(tell), &whose).is_none());
        assert_eq!(
            told.try_recv(),
            Err(mpsc::TryRecvError::Empty),
            "its work isn't done"
        );
        go.send(()).expect("it waits");
        assert_eq!(told.recv(), Ok(thread.thread().id()));
        thread.join().expect("no panic").expect("told to go");

        let (tell, told) = mpsc::channel();
        let (run, whose) = work(|| ());
        std::thread::spawn(run).join().expect("no panic");
        assert!(let_go(Told(tell), &whose).is_some());
        assert_eq!(told.recv(), Ok(std::thread::current().id()));
    }

    /// spec 010 FR95: whoever lets go of a thread that is past its work waits for its end; a scope hears of the panic of a thread that
    /// nobody joined, whether that was past its work or not; and what a thread gives comes to the one who joins it.
    #[test]
    fn a_thread_that_nobody_joins_is_std_s() {
        let past = |finished: &dyn Fn() -> bool| {
            while !finished() {
                std::thread::yield_now();
            }
        };
        let h = spawn(|| 7);
        past(&|| h.is_finished());
        drop(h);
        assert_eq!(spawn(|| 7).join().expect("no panic"), 7);
        drop(spawn(|| panic!("nobody hears of it")));
        for first_past in [false, true] {
            let ended = std::panic::catch_unwind(|| {
                crate::sync::scope(|s| {
                    let h = s.spawn(|| panic!("the scope hears of it"));
                    if first_past {
                        past(&|| h.is_finished());
                    }
                });
            });
            assert!(ended.is_err(), "past its work: {first_past}");
        }
        let sum = crate::sync::scope(|s| {
            let all: Vec<_> = (0..40u64).map(|i| s.spawn(move || i)).collect();
            all.into_iter()
                .map(|h| h.join().expect("no panic"))
                .sum::<u64>()
        });
        assert_eq!(sum, 780);
    }
}
