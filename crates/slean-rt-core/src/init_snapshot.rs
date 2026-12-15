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
}

static LOG: Mutex<Option<Log>> = Mutex::new(None);

fn on_recorder() -> bool {
    RECORDER.load(Ordering::Relaxed) == crate::alloc::thread_id()
}

/// A write to the cell `r`, whose value before it is `old` (borrowed; null when unknown).
#[inline(always)]
pub(crate) fn note_write(r: *mut lean_object, old: *mut lean_object) {
    if RECORDING.load(Ordering::Relaxed) {
        note_write_slow(r, old);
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
    if log.created.contains(&k) || log.before.contains_key(&k) {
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
/// (null when that write found it taken), each an owned reference.
pub struct Written {
    pub cell: *mut lean_object,
    pub before: *mut lean_object,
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

    /// spec 011 FR19: a recording notes the cells written once each, with their value before,
    /// leaves out the cells it saw created, and counts other threads' writes.
    #[test]
    fn a_recording_notes_the_cells_written_and_their_values_before() {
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
}
