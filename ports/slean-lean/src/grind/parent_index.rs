//! `ParentSet.insert` (Lean/Meta/Tactic/Grind/Types.lean) with an index of the cached hashes of
//! long parent lists.
//!
//! `ParentSet.insert ps p` is `List.insert` by `Expr.eqv`: `p` is consed onto the list unless an
//! `Expr.eqv`-equal parent is already there. A class whose root has many parents scans its whole
//! list on every insertion (grind_cases_next: 200K insertions visit 160M elements, a fifth of its
//! instructions). `Expr.eqv` holds only between expressions of equal cached hash (its own first
//! test), so a parent whose hash no element has is not a member. For each list of at least
//! [`MIN_INDEXED`] elements this module keeps the set of its elements' hashes, keyed by the list
//! object: an insertion whose hash is absent conses without a scan, and the new list takes the old
//! one's index with the hash added. An insertion whose hash is present scans the list as before.
//! The answer is the scan's in every case.
//!
//! Each entry holds a reference to its list, so the address that keys it cannot be reused while it
//! is recorded. Lists are immutable. A list that was extended keeps no entry (the extension took
//! it): inserting into it again (another branch of a case split) rebuilds an index by one scan.
//! The index is per thread and bounded ([`MAX_ENTRIES`] lists); it is released (spec 010 FR24)
//! when a task manager worker goes idle and when the thread ends its Lean code, and it lives in a
//! [`Kept`](slean_rt::containers::regions::Kept), forgotten instead if regions were unmapped since it
//! was filled (spec 003 FR17). The thread-local itself is never dropped, so no reference count is
//! touched after the runtime finalized.

use lean_obj::Obj;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::meta::tactic::grind::types::{ParentSet, ParentSetApi as _};
use lean_types::{List, ListApi as _};
use rustc_hash::{FxHashMap, FxHashSet};
use slean_rt::containers::regions::Kept;
use std::cell::{Cell, RefCell};
use std::mem::ManuallyDrop;

/// Lists shorter than this are scanned: indexing them would cost more than it saves.
const MIN_INDEXED: usize = 32;
/// The index is emptied when it holds this many lists.
const MAX_ENTRIES: usize = 4096;

struct Entry {
    /// The indexed list (kept alive: its address keys the entry).
    list: Obj,
    /// The cached hashes (`Expr.Data.hash`) of the list's elements.
    hashes: FxHashSet<u32>,
}

#[derive(Default)]
struct Index {
    /// By the address of the indexed list object.
    lists: FxHashMap<usize, Entry>,
}

thread_local! {
    static INDEX: ManuallyDrop<RefCell<Kept<Index>>> =
        const { ManuallyDrop::new(RefCell::new(Kept::empty())) };
    /// Whether this thread registered [`release_at_thread_end`].
    static AT_THREAD_END: Cell<bool> = const { Cell::new(false) };
}

/// The low 32 bits of the data word: `Expr.Data.hash` (`Expr.hash`).
#[inline(always)]
fn hash_of(e: &Expr) -> u32 {
    e.data() as u32
}

/// Whether an `Expr.eqv`-equal element of `l` is `p`'s (the scan, stopping at the first), with
/// the number of elements scanned.
fn scan(l: &List<Expr>, p: &Expr, ph: u32) -> (bool, usize) {
    let mut n = 0;
    for q in l.iter() {
        if q.obj().ptr_eq(p.obj())
            || (hash_of(q) == ph && lean_glue::instances::lean_expr_eqv(q.obj(), p.obj()))
        {
            return (true, n);
        }
        n += 1;
    }
    (false, n)
}

/// `ParentSet.insert ps p`.
pub fn insert(ps: &ParentSet, p: Expr) -> ParentSet {
    let l = ps.parents();
    let ph = hash_of(&p);
    // The list's entry, taken out of the index (an extension takes it over).
    let entry = INDEX
        .try_with(|ix| {
            let mut k = ix.try_borrow_mut().ok()?;
            let index = k.get_mut()?;
            let key = l.obj().addr();
            match index.lists.get(&key) {
                Some(e) if e.list.ptr_eq(l.obj()) => index.lists.remove(&key),
                _ => None,
            }
        })
        .ok()
        .flatten();
    let Some(mut e) = entry else {
        let (member, n) = scan(l, &p, ph);
        if member {
            return ps.clone();
        }
        let new = List::cons(p, l.clone());
        if n + 1 >= MIN_INDEXED {
            record(Entry {
                list: new.obj().clone(),
                hashes: new.iter().map(hash_of).collect(),
            });
        }
        return ParentSet::mk(new);
    };
    if e.hashes.contains(&ph) && scan(l, &p, ph).0 {
        // Unchanged: the entry goes back to its list.
        record(e);
        return ps.clone();
    }
    let new = List::cons(p, l.clone());
    e.hashes.insert(ph);
    e.list = new.obj().clone();
    record(e);
    ParentSet::mk(new)
}

/// Records `e` under its list's address (the index emptied first when full).
fn record(e: Entry) {
    static IDLE: std::sync::Once = std::sync::Once::new();
    IDLE.call_once(|| slean_rt::task::on_worker_idle(release));
    if let Ok(false) = AT_THREAD_END.try_with(|c| c.replace(true)) {
        slean_rt::init::register_thread_finalizer(release_at_thread_end, std::ptr::null_mut());
    }
    let released = INDEX.try_with(move |ix| {
        let Ok(mut k) = ix.try_borrow_mut() else {
            return (Some(e), None, None);
        };
        // No index yet, or a stale one (regions were unmapped): a new one.
        let stale = k.get_mut().is_none().then(|| k.replace(Index::default()));
        let index = k.get_mut().expect("just made");
        let full = (index.lists.len() >= MAX_ENTRIES).then(|| std::mem::take(&mut index.lists));
        index.lists.insert(e.list.addr(), e);
        (None, stale, full)
    });
    // Released outside the borrow: dropping a list may free its elements.
    drop(released);
}

/// spec 010 FR24: releases this thread's index (a task manager worker going idle, the end of the
/// thread's Lean code).
pub fn release() {
    let taken = INDEX
        .try_with(|ix| {
            ix.try_borrow_mut()
                .map(|mut k| std::mem::take(&mut *k))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    drop(taken);
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    release();
}
