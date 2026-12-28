//! A per-thread memo of pure lookups in immutable maps, keyed by object identity (moved from
//! slean-env, where the environment's constant and reducibility lookups use it).

use lean_obj::Obj;
use slean_base::regions::{Kept, generation, let_go, letting_go};
use std::cell::RefCell;
use std::thread::LocalKey;

/// A per-thread memo of a pure lookup in an immutable map, by the identities of the map and of
/// the key: per way, the map version it answers for, held, and per slot a key, held, with the
/// lookup's result. Identity keys are safe only because the memo holds both objects: no address
/// can be reused while an entry lives, and a shared map is never updated in place (Lean updates
/// only exclusive objects), so a hit returns exactly what the lookup returns. Two ways, so that
/// two map versions can alternate (the environment's private and public `AsyncConsts`); a third
/// map replaces the way used least recently, so a long-lived thread keeps at most two map
/// versions alive. A way's entries carry the generation of the map version they answer for: a
/// new version bumps the way's generation instead of reallocating and releasing its slots (an
/// environment-keyed memo switches versions on every update of the environment; 1500 `def`s
/// switched tens of thousands of times), and an entry of an older generation is a miss until
/// overwritten, which releases it.
struct IdMemoWay<V> {
    map: Obj,
    generation: u64,
    entries: Vec<Option<(u64, Obj, V)>>,
}
/// (A way that was filled before a region was freed is forgotten, never released: spec 003 FR17.)
pub struct IdMemo<V> {
    ways: [Kept<IdMemoWay<V>>; 2],
    last: usize,
}
/// A key's slot: the top bits of its address times the golden ratio (Fibonacci hashing). The
/// product's low bits depend only on the address's low bits, so a slot taken from them kept only
/// address bits 4 to 11: keys at the same offset of different 4 KiB spans collided, and 32-byte
/// names used half the slots (lean-bench core/simp missed 1.6% to 8.4% of its environment lookups
/// by run, against 0.2% now).
const ID_MEMO_SLOT_BITS: u32 = 8;
const ID_MEMO_SLOTS: usize = 1 << ID_MEMO_SLOT_BITS;

fn slot_of(key: &Obj) -> usize {
    ((key.addr() as u64 >> 4).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - ID_MEMO_SLOT_BITS))
        as usize
}

impl<V> IdMemo<V> {
    pub const fn new() -> Self {
        IdMemo {
            ways: [Kept::empty(), Kept::empty()],
            last: 0,
        }
    }
}

impl<V> Default for IdMemo<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> Drop for IdMemo<V> {
    fn drop(&mut self) {
        // At thread exit the Lean runtime may already be finalized: the held objects are leaked
        // rather than released.
        std::mem::forget(std::mem::take(&mut self.ways));
    }
}

/// `lookup()`, the pure lookup of `key` in `map`, through the per-thread memo `memo` (see
/// [`IdMemo`]).
pub fn id_memoized<V: Clone + 'static>(
    memo: &'static LocalKey<RefCell<IdMemo<V>>>,
    map: &Obj,
    key: &Obj,
    lookup: impl FnOnce() -> V,
) -> V {
    id_memoized_read(memo, map, key, lookup, V::clone)
}

/// What the memo holds for (`map`, `key`), read by `read` where it is: `None` when it holds
/// nothing for them. No lookup runs and nothing is filled: for a caller that would rather ask the
/// underlying question itself than fill the memo with its answer.
pub fn id_memo_peek<V: 'static, R>(
    memo: &'static LocalKey<RefCell<IdMemo<V>>>,
    map: &Obj,
    key: &Obj,
    read: impl Fn(&V) -> R,
) -> Option<R> {
    let slot = slot_of(key);
    memo.try_with(|memo| {
        let mut memo = memo.try_borrow_mut().ok()?;
        for w in 0..2 {
            if let Some(way) = memo.ways[w].held()
                && way.map.ptr_eq(map)
            {
                let r = match &way.entries[slot] {
                    Some((g, k, v)) if *g == way.generation && k.ptr_eq(key) => Some(read(v)),
                    _ => None,
                };
                memo.last = w;
                return r;
            }
        }
        None
    })
    .ok()
    .flatten()
}

/// [`id_memoized`] reading the memoized value where it is: `read` sees it borrowed, so a hit
/// clones only what `read` returns (not the value, then what is read from it, then a drop of
/// the value). `read` runs while the memo is borrowed; a lookup it reaches through the same memo
/// (`Task.get` running code) bypasses the memo rather than failing on the borrow.
pub fn id_memoized_read<V: 'static, R>(
    memo: &'static LocalKey<RefCell<IdMemo<V>>>,
    map: &Obj,
    key: &Obj,
    lookup: impl FnOnce() -> V,
    read: impl Fn(&V) -> R,
) -> R {
    let memo_key = memo;
    if let Some(r) = id_memo_peek(memo, map, key, &read) {
        return r;
    }
    let v = lookup();
    let r = read(&v);
    let slot = slot_of(key);
    let key = key.clone();
    let _ = memo.try_with(|memo| {
        let Ok(mut memo) = memo.try_borrow_mut() else {
            return;
        };
        let since = generation();
        let w = (0..2)
            .find(|&w| memo.ways[w].held().is_some_and(|way| way.map.ptr_eq(map)))
            .unwrap_or(1 - memo.last);
        let mut released = None;
        match memo.ways[w].get_mut() {
            Some(way) if way.map.ptr_eq(map) => {}
            Some(way) => {
                released = Some(std::mem::replace(&mut way.map, map.clone()));
                way.generation += 1;
            }
            None => {
                note_filled(memo_key);
                let mut entries = Vec::with_capacity(ID_MEMO_SLOTS);
                entries.resize_with(ID_MEMO_SLOTS, || None);
                memo.ways[w] = Kept::new(IdMemoWay {
                    map: map.clone(),
                    generation: 0,
                    entries,
                });
            }
        }
        memo.last = w;
        // (no way: a region was freed meanwhile, by another thread)
        let way = memo.ways[w].get_mut();
        let old = way.and_then(|way| way.entries[slot].replace((way.generation, key, v)));
        drop(memo);
        // Released outside the borrow (a release can free objects but never looks up constants), and forgotten where a region was freed
        // since the way was asked for.
        if released.is_some() || old.is_some() {
            let_go(since, (released, old));
        }
    });
    r
}

thread_local! {
    /// The memos this thread has filled since it last released them, by address, with how to
    /// release each (spec 010 FR24).
    static FILLED: RefCell<Vec<(usize, Box<dyn Fn()>)>> = const { RefCell::new(Vec::new()) };
    /// Whether this thread registered [`release_thread_memos`] to run when it ends its Lean code.
    static AT_THREAD_END: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Records that this thread filled `memo` (its first way), so that [`release_thread_memos`]
/// releases it. The release runs when a task manager worker goes idle (registered once per process)
/// and when a thread ends its Lean code (registered once per thread).
fn note_filled<V: 'static>(memo: &'static LocalKey<RefCell<IdMemo<V>>>) {
    static IDLE: slean_base::sync::Once = slean_base::sync::Once::new();
    IDLE.call_once(|| slean_rt_core::task::on_worker_idle(release_thread_memos));
    let addr = std::ptr::from_ref(memo) as usize;
    let _ = FILLED.try_with(|f| {
        let Ok(mut f) = f.try_borrow_mut() else {
            return;
        };
        if f.iter().any(|(a, _)| *a == addr) {
            return;
        }
        if !AT_THREAD_END.replace(true) {
            slean_rt_core::init::register_thread_finalizer(
                release_at_thread_end,
                std::ptr::null_mut(),
            );
        }
        f.push((addr, Box::new(move || release_memo(memo))));
    });
}

extern "C" fn release_at_thread_end(_: *mut core::ffi::c_void) {
    // a thread that goes on after its finalizers ran (a shell run on a thread of its caller's,
    // spec 044 FR28) registers again when it next fills a memo
    let _ = AT_THREAD_END.try_with(|r| r.set(false));
    release_thread_memos();
}

/// Releases what `memo` holds on this thread: its ways' maps and entries (forgotten instead if
/// a region was freed since they were filled, spec 003 FR17).
fn release_memo<V: 'static>(memo: &'static LocalKey<RefCell<IdMemo<V>>>) {
    let ways = memo
        .try_with(|m| {
            m.try_borrow_mut()
                .ok()
                .map(|mut m| std::mem::take(&mut m.ways))
        })
        .ok()
        .flatten();
    drop(ways);
}

/// spec 010 FR24: releases every memo this thread filled. A memo keeps up to two map versions and
/// their entries alive: in a long-lived process an idle thread kept the environments it last looked
/// constants up in (the language server's file workers held the version an edit had replaced).
/// Run by the runtime when a task manager worker goes idle and when a thread ends its Lean code.
pub fn release_thread_memos() {
    let filled = FILLED
        .try_with(|f| {
            f.try_borrow_mut()
                .map(|mut f| std::mem::take(&mut *f))
                .unwrap_or_default()
        })
        .unwrap_or_default();
    letting_go(generation(), |_| {
        for (_, release) in &filled {
            release();
        }
    });
}
