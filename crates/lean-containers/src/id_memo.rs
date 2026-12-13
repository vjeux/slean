//! A per-thread memo of pure lookups in immutable maps, keyed by object identity (moved from
//! slean-env, where the environment's constant and reducibility lookups use it).

use lean_obj::Obj;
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
    /// `crate::regions::generation()` when the way was filled: a way filled before regions were
    /// unmapped is forgotten, never released (spec 003 FR17).
    regions: u64,
    entries: Vec<Option<(u64, Obj, V)>>,
}
pub struct IdMemo<V> {
    ways: [Option<IdMemoWay<V>>; 2],
    last: usize,
}
const ID_MEMO_SLOTS: usize = 256;

impl<V> IdMemo<V> {
    pub const fn new() -> Self {
        IdMemo {
            ways: [None, None],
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
    let slot = (key.addr() >> 4).wrapping_mul(0x9E37_79B9_7F4A_7C15) % ID_MEMO_SLOTS;
    let hit = memo
        .try_with(|memo| {
            let mut memo = memo.try_borrow_mut().ok()?;
            for w in 0..2 {
                if let Some(way) = &memo.ways[w]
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
        .flatten();
    if let Some(r) = hit {
        return r;
    }
    let v = lookup();
    let r = read(&v);
    let key = key.clone();
    let _ = memo.try_with(|memo| {
        let Ok(mut memo) = memo.try_borrow_mut() else {
            return;
        };
        let w = (0..2)
            .find(|&w| memo.ways[w].as_ref().is_some_and(|way| way.map.ptr_eq(map)))
            .unwrap_or(1 - memo.last);
        let now = crate::regions::generation();
        if memo.ways[w].as_ref().is_some_and(|way| way.regions != now) {
            // filled before regions were unmapped: its objects may lie there (spec 003 FR17)
            std::mem::forget(memo.ways[w].take());
        }
        let mut released = None;
        match &mut memo.ways[w] {
            Some(way) if way.map.ptr_eq(map) => {}
            Some(way) => {
                released = Some(std::mem::replace(&mut way.map, map.clone()));
                way.generation += 1;
            }
            None => {
                let mut entries = Vec::with_capacity(ID_MEMO_SLOTS);
                entries.resize_with(ID_MEMO_SLOTS, || None);
                memo.ways[w] = Some(IdMemoWay {
                    map: map.clone(),
                    generation: 0,
                    regions: now,
                    entries,
                });
            }
        }
        memo.last = w;
        let way = memo.ways[w].as_mut().expect("the way was just set");
        let old = way.entries[slot].replace((way.generation, key, v));
        drop(memo);
        // Released outside the borrow (a release can free objects but never looks up constants).
        drop((released, old));
    });
    r
}
