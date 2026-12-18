//! spec 011 FR19: the reference cells the imports' initializers write, recorded so that an import
//! image can hold what they changed (`slean_image::InitBaseline`) and a later import that hits the
//! image can restore it instead of running them.
//!
//! While a recording runs (`start` to `stop`), every write to a reference cell by the recording
//! thread (`ST.Ref.set`, `swap`, `modify`'s take and put, through `lean_st_ref_take`, `_put`,
//! `_set` and `_swap`) notes the cell the first time, with the value it held before, and every cell
//! the recording thread creates is noted as new. Writes by other threads are only counted: an
//! import's initializers run on the importing thread, so a write from elsewhere means the recording
//! cannot tell which writes are theirs. Off, each write costs a relaxed load.

use crate::lean::*;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

static RECORDING: AtomicBool = AtomicBool::new(false);
static RECORDER: AtomicUsize = AtomicUsize::new(0);

#[derive(Default)]
struct Log {
    /// The cells written, in the order of their first write, each with one reference held.
    written: Vec<usize>,
    /// For each cell written: the value it held before its first write (one reference held), null
    /// for a cell whose first write found it taken.
    before: HashMap<usize, usize>,
    /// The cells created during the recording (not held).
    created: HashSet<usize>,
    /// Writes by other threads.
    foreign: u64,
    /// The initializers [`producing`] named, in the order they started (a producer's id is its
    /// index plus one).
    producers: Vec<String>,
    /// For each cell written: the producers that wrote it, each once, in the order of their first
    /// write (writes outside any producer are not listed).
    writers: HashMap<usize, Vec<u32>>,
}

static LOG: Mutex<Option<Log>> = Mutex::new(None);

thread_local! {
    /// The recording thread's producer running now ([`producing`]): its id, 0 for none.
    static PRODUCER: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

fn on_recorder() -> bool {
    RECORDER.load(Ordering::Relaxed) == crate::alloc::thread_id()
}

/// A write to the cell `r`, whose value before it is `old` (borrowed; null when unknown).
#[inline(always)]
pub(crate) fn note_write(r: *mut lean_object, old: *mut lean_object) {
    if RECORDING.load(Ordering::Relaxed) {
        note_write_slow(r, old);
    }
    if WATCHING.load(Ordering::Relaxed) != 0 {
        watch_write(r);
    }
}

#[cold]
fn note_write_slow(r: *mut lean_object, old: *mut lean_object) {
    let mut g = LOG.lock().unwrap_or_else(|e| e.into_inner());
    let Some(log) = g.as_mut() else {
        return;
    };
    if !on_recorder() {
        log.foreign += 1;
        return;
    }
    let k = r as usize;
    if log.created.contains(&k) {
        return;
    }
    let by = PRODUCER.with(|p| p.get());
    if by != 0 {
        let w = log.writers.entry(k).or_default();
        if !w.contains(&by) {
            w.push(by);
        }
    }
    if log.before.contains_key(&k) {
        return;
    }
    // SAFETY: `r` is a live cell and `old` a live value (or null or a scalar), both borrowed by
    // the caller; the references taken here keep them alive until `stop` hands them over.
    unsafe {
        lean_inc_ref(r);
        if !old.is_null() {
            lean_inc(old);
        }
    }
    log.written.push(k);
    log.before.insert(k, old as usize);
}

/// The cell `r` was just created.
#[inline(always)]
pub(crate) fn note_create(r: *mut lean_object) {
    if RECORDING.load(Ordering::Relaxed) {
        note_create_slow(r);
    }
    if WATCHING.load(Ordering::Relaxed) != 0 {
        watch_create(r);
    }
}

/// spec 011 FR32: how many threads watch their writes now ([`watching_writes`]); while none does,
/// a write or a creation costs one more relaxed load.
static WATCHING: AtomicUsize = AtomicUsize::new(0);

/// spec 011 FR32: the cells whose writes no watch counts ([`exempt`]), by address: the registries
/// slean scopes per import closure.
static EXEMPT: std::sync::RwLock<Option<HashSet<usize>>> = std::sync::RwLock::new(None);

/// A watch on a thread's writes ([`watching_writes`]).
#[derive(Default)]
struct Watch {
    /// The cells the thread created during the watch (not held).
    created: HashSet<usize>,
    /// Whether it wrote a cell it did not create, outside [`EXEMPT`].
    wrote: bool,
}

thread_local! {
    /// The calling thread's watch, while [`watching_writes`] runs.
    static WATCH: core::cell::RefCell<Option<Watch>> = const { core::cell::RefCell::new(None) };
}

#[cold]
fn watch_write(r: *mut lean_object) {
    let k = r as usize;
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut()
            && !w.wrote
            && !w.created.contains(&k)
            && !EXEMPT
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .as_ref()
                .is_some_and(|e| e.contains(&k))
        {
            w.wrote = true;
        }
    });
}

#[cold]
fn watch_create(r: *mut lean_object) {
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut() {
            w.created.insert(r as usize);
        }
    });
}

/// spec 011 FR32: runs `f` (a module's initializers) watching the calling thread's writes to
/// reference cells (`ST.Ref.set`, `swap`, `take`, `modify`'s take and put, from compiled, native or
/// interpreted code alike): `f`'s result, and whether it wrote a cell it did not create during the
/// watch that is not [`exempt`]. Such a write leaves state in the process that an import without the
/// module would see (a package's `IO.Ref` another module declared, Aesop's declared rule sets);
/// cells `f` created only its own constants reach. Writes from other threads are not seen.
pub fn watching_writes<R>(f: impl FnOnce() -> R) -> (R, bool) {
    struct Restore(Option<Watch>);
    impl Drop for Restore {
        fn drop(&mut self) {
            WATCH.with(|w| *w.borrow_mut() = self.0.take());
            WATCHING.fetch_sub(1, Ordering::Relaxed);
        }
    }
    WATCHING.fetch_add(1, Ordering::Relaxed);
    let outer = WATCH.with(|w| w.borrow_mut().replace(Watch::default()));
    let restore = Restore(outer);
    let r = f();
    let wrote = WATCH.with(|w| w.borrow().as_ref().is_some_and(|w| w.wrote));
    drop(restore);
    (r, wrote)
}

/// spec 011 FR32: writes to the cell at address `cell` count in no watch ([`watching_writes`]): a
/// registry slean scopes per import closure, which an import without the writing module does not
/// see.
pub fn exempt(cell: usize) {
    EXEMPT
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(HashSet::new)
        .insert(cell);
}

#[cold]
fn note_create_slow(r: *mut lean_object) {
    let mut g = LOG.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(log) = g.as_mut()
        && on_recorder()
    {
        log.created.insert(r as usize);
    }
}

/// spec 011 FR19: runs `f` as the initializer `name` (an `[init]` declaration's run, which IR's
/// interpreter wraps in this): while a recording runs on this thread, the cells written meanwhile
/// are tagged with `name` ([`Written::writers`]), so that an image can leave out an initializer's
/// value and run it again on a hit, knowing it wrote no cell. Nested producers tag with the
/// innermost. Otherwise just `f()`.
pub fn producing<R>(name: &str, f: impl FnOnce() -> R) -> R {
    if !RECORDING.load(Ordering::Relaxed) || !on_recorder() {
        return f();
    }
    let id = {
        let mut g = LOG.lock().unwrap_or_else(|e| e.into_inner());
        let Some(log) = g.as_mut() else {
            drop(g);
            return f();
        };
        log.producers.push(name.to_owned());
        log.producers.len() as u32
    };
    // the producer before, put back even if `f` unwinds
    struct Restore(u32);
    impl Drop for Restore {
        fn drop(&mut self) {
            PRODUCER.with(|p| p.set(self.0));
        }
    }
    let _restore = Restore(PRODUCER.with(|p| p.replace(id)));
    f()
}

/// Starts recording the calling thread's writes to reference cells: false (nothing started) when a
/// recording already runs.
pub fn start() -> bool {
    let mut g = LOG.lock().unwrap_or_else(|e| e.into_inner());
    if g.is_some() {
        return false;
    }
    *g = Some(Log::default());
    RECORDER.store(crate::alloc::thread_id(), Ordering::Relaxed);
    RECORDING.store(true, Ordering::SeqCst);
    true
}

/// One cell the recording saw written: the cell and the value it held before its first write
/// (null when that write found it taken), each an owned reference, and the initializers that wrote
/// it ([`producing`]; writes outside any are not listed).
pub struct Written {
    pub cell: *mut lean_object,
    pub before: *mut lean_object,
    pub writers: Vec<String>,
}

/// What a recording saw.
pub struct Recorded {
    /// The cells written that existed before the recording started, in the order of their first
    /// write.
    pub written: Vec<Written>,
    /// How many cells the recording thread created.
    pub created: usize,
    /// Writes by other threads during the recording.
    pub foreign: u64,
}

/// Ends the recording and hands over what it saw (nothing when none ran).
pub fn stop() -> Recorded {
    RECORDING.store(false, Ordering::SeqCst);
    let log = LOG
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .unwrap_or_default();
    let written = log
        .written
        .iter()
        .map(|&c| Written {
            cell: c as *mut lean_object,
            before: log.before[&c] as *mut lean_object,
            writers: log
                .writers
                .get(&c)
                .map(|w| {
                    w.iter()
                        .map(|&i| log.producers[i as usize - 1].clone())
                        .collect()
                })
                .unwrap_or_default(),
        })
        .collect();
    Recorded {
        written,
        created: log.created.len(),
        foreign: log.foreign,
    }
}

#[cfg(all(test, feature = "abi"))]
mod tests {
    use super::*;
    use crate::object::{lean_st_mk_ref, lean_st_ref_get, lean_st_ref_swap, lean_st_ref_take};

    /// One recording runs at a time in the process: the tests take turns.
    static SERIAL: Mutex<()> = Mutex::new(());

    /// spec 011 FR19: a recording notes the cells written once each, with their value before,
    /// leaves out the cells it saw created, and counts other threads' writes.
    #[test]
    fn a_recording_notes_the_cells_written_and_their_values_before() {
        let _turn = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: cells and values created and owned here.
        unsafe {
            let old = lean_box(1);
            let cell = lean_st_mk_ref(old);
            let untouched = lean_st_mk_ref(lean_box(9));
            assert!(start());
            assert!(!start(), "one recording at a time");
            let fresh = lean_st_mk_ref(lean_box(5));
            lean_dec(lean_st_ref_swap(fresh, lean_box(6)));
            lean_dec(lean_st_ref_swap(cell, lean_box(2)));
            lean_dec(lean_st_ref_swap(cell, lean_box(3)));
            let other = cell as usize;
            std::thread::spawn(move || {
                let c = other as *mut lean_object;
                lean_dec(lean_st_ref_swap(c, lean_box(4)));
            })
            .join()
            .unwrap();
            let v = lean_st_ref_take(untouched);
            crate::object::lean_st_ref_put(untouched, v);
            let r = stop();
            assert_eq!(r.created, 1);
            assert_eq!(r.foreign, 1);
            let cells: Vec<usize> = r.written.iter().map(|w| w.cell as usize).collect();
            assert_eq!(cells, vec![cell as usize, untouched as usize]);
            assert_eq!(r.written[0].before, lean_box(1));
            assert_eq!(r.written[1].before, lean_box(9));
            assert_eq!(lean_st_ref_get(cell), lean_box(4));
            for w in r.written {
                lean_dec(w.cell);
                lean_dec(w.before);
            }
            lean_dec(cell);
            lean_dec(untouched);
            lean_dec(fresh);
            assert_eq!(stop().written.len(), 0, "nothing recorded after stop");
        }
    }

    /// spec 011 FR19: the cells written inside [`producing`] are tagged with the producer (each once,
    /// the innermost when nested); writes outside any are not; outside a recording, `producing` only
    /// runs its function.
    #[test]
    fn writes_are_tagged_with_the_initializer_producing_them() {
        let _turn = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        // SAFETY: cells and values created and owned here.
        unsafe {
            let (a, b) = (lean_st_mk_ref(lean_box(0)), lean_st_mk_ref(lean_box(0)));
            assert_eq!(producing("Outside", || 7), 7);
            assert!(start());
            lean_dec(lean_st_ref_swap(a, lean_box(1)));
            producing("Init.first", || {
                lean_dec(lean_st_ref_swap(a, lean_box(2)));
                lean_dec(lean_st_ref_swap(a, lean_box(3)));
                producing("Init.inner", || lean_dec(lean_st_ref_swap(b, lean_box(4))));
            });
            producing("Init.second", || lean_dec(lean_st_ref_swap(a, lean_box(5))));
            let r = stop();
            let writers: Vec<(usize, Vec<String>)> = r
                .written
                .iter()
                .map(|w| (w.cell as usize, w.writers.clone()))
                .collect();
            assert_eq!(
                writers,
                vec![
                    (
                        a as usize,
                        vec!["Init.first".to_string(), "Init.second".to_string()]
                    ),
                    (b as usize, vec!["Init.inner".to_string()]),
                ]
            );
            for w in r.written {
                lean_dec(w.cell);
                lean_dec(w.before);
            }
            lean_dec(a);
            lean_dec(b);
        }
    }
}
