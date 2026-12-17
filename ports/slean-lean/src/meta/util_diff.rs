//! Port of Lean v4.36.0's `src/Lean/Util/Diff.lean` (Copyright Lean FRO, Apache 2.0) on SAFETY.md's
//! safe API: `Diff.diff`, the edit script from the least common subsequence (`lcs`, jgit's
//! histogram diff without its cutoff or Myers fallback), for the element types the hints diff
//! (words and characters). The histogram is a `Std.HashMap` keyed by Lean's `Hashable` and `BEq`
//! (lean-containers' raw map), so `lcs` picks among equally rare elements in Lean's order.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::lean::util::diff::Action;

/// An element the diff compares: Lean's `BEq` (`==`) and `Hashable`, and the element as the
/// histogram's key object.
pub trait DiffItem: Clone + PartialEq {
    /// `hash a` (Lean's `Hashable` instance).
    fn lean_hash(&self) -> u64;
    /// The element as a Lean object (the histogram's key).
    fn key_obj(&self) -> Obj;
    /// The element a key object holds.
    fn from_key(k: &Obj) -> Self;
}

/// `instance : Hashable String := ⟨String.hash⟩`.
impl DiffItem for String {
    fn lean_hash(&self) -> u64 {
        lean_types::derive::string_hash(self.as_bytes())
    }
    fn key_obj(&self) -> Obj {
        LString::new(self).into_obj()
    }
    fn from_key(k: &Obj) -> Self {
        LString::cast_ref(k).as_str().to_string()
    }
}

/// `instance : Hashable Char where hash c := c.val.toUInt64`.
impl DiffItem for char {
    fn lean_hash(&self) -> u64 {
        *self as u32 as u64
    }
    fn key_obj(&self) -> Obj {
        Obj::boxed(*self as u32 as usize)
    }
    fn from_key(k: &Obj) -> Self {
        char::from_u32(k.unbox().unwrap_or(0) as u32).unwrap_or('A')
    }
}

/// The histogram's key operations: the element's `Hashable` and `BEq`, on the key objects.
struct Ops<T>(std::marker::PhantomData<fn() -> T>);

impl<T: DiffItem> slean_rt::containers::key::KeyOps for Ops<T> {
    fn hash(&self, k: &Obj) -> u64 {
        T::from_key(k).lean_hash()
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        T::from_key(a) == T::from_key(b)
    }
}

/// `Histogram.Entry`: counts and indices on each side (the invariants are proofs).
#[derive(Clone, Copy)]
struct Entry {
    left_count: usize,
    left_index: Option<usize>,
    right_count: usize,
    right_index: Option<usize>,
}

/// `matchPrefix left right`: the length of the common prefix.
fn match_prefix<T: PartialEq>(left: &[T], right: &[T]) -> usize {
    let mut i = 0;
    while i < left.len() && i < right.len() && left[i] == right[i] {
        i += 1;
    }
    i
}

/// `matchSuffix left right`: the length of the common suffix.
fn match_suffix<T: PartialEq>(left: &[T], right: &[T]) -> usize {
    let mut i = 0;
    while i < left.len()
        && i < right.len()
        && left[left.len() - i - 1] == right[right.len() - i - 1]
    {
        i += 1;
    }
    i
}

/// `lcs left right` (partial): the least common subsequence.
fn lcs<T: DiffItem>(left: &[T], right: &[T]) -> Vec<T> {
    use slean_rt::containers::hash_map::raw;
    let pn = match_prefix(left, right);
    let pref = &left[..pn];
    let (left, right) = (&left[pn..], &right[pn..]);
    let sn = match_suffix(left, right);
    let suff = &left[left.len() - sn..];
    let (left, right) = (&left[..left.len() - sn], &right[..right.len() - sn]);
    // The histogram (`∅`, then `addLeft`/`addRight` per element): its values are the indices of
    // the entries here; `insert` keeps an existing key's place and may grow the map, as Lean's.
    let ops = Ops::<T>(std::marker::PhantomData);
    let mut keys: Vec<T> = Vec::new();
    let mut entries: Vec<Entry> = Vec::new();
    let mut hist = raw::empty(8);
    let mut add = |hist: Obj, val: &T, from_left: bool, index: usize| -> Obj {
        let k = val.key_obj();
        let slot = raw::find_entry(&ops, &hist, &k).map(|(_, v)| v.unbox().unwrap_or(0));
        let slot = match slot {
            None => {
                entries.push(if from_left {
                    Entry {
                        left_count: 1,
                        left_index: Some(index),
                        right_count: 0,
                        right_index: None,
                    }
                } else {
                    Entry {
                        left_count: 0,
                        left_index: None,
                        right_count: 1,
                        right_index: Some(index),
                    }
                });
                keys.push(val.clone());
                entries.len() - 1
            }
            Some(slot) => {
                let x = entries[slot];
                entries[slot] = if from_left {
                    Entry {
                        left_count: x.left_count + 1,
                        left_index: Some(index),
                        ..x
                    }
                } else {
                    // `rightCount := x.leftCount + 1`, as the source has it
                    Entry {
                        right_count: x.left_count + 1,
                        right_index: Some(index),
                        ..x
                    }
                };
                slot
            }
        };
        raw::insert(&ops, hist, k, Obj::boxed(slot), true)
    };
    for (i, v) in left.iter().enumerate() {
        hist = add(hist, v, true, i);
    }
    for (i, v) in right.iter().enumerate() {
        hist = add(hist, v, false, i);
    }
    // `hist.toList` (`foldRev` consing): the buckets in order, each from its head, the fold's order
    let list: Vec<usize> = raw::fold(&hist, Vec::new(), |mut acc, _k, v| {
        acc.push(v.unbox().unwrap_or(0));
        acc
    });
    let mut best: Option<(usize, usize, usize, usize)> = None;
    for slot in list {
        let e = entries[slot];
        if let (Some(li), Some(ri)) = (e.left_index, e.right_index) {
            let c = e.left_count + e.right_count;
            match best {
                None => best = Some((c, slot, li, ri)),
                Some((count, ..)) if c < count => best = Some((c, slot, li, ri)),
                _ => {}
            }
        }
    }
    let mut out = pref.to_vec();
    if let Some((_, slot, li, ri)) = best {
        out.extend(lcs(&left[..li], &right[..ri]));
        out.push(keys[slot].clone());
        out.extend(lcs(&left[li + 1..], &right[ri + 1..]));
    }
    out.extend_from_slice(suff);
    out
}

/// `Diff.diff original edited`: the edit script turning `original` into `edited`.
pub fn diff<T: DiffItem>(original: &[T], edited: &[T]) -> Vec<(Action, T)> {
    if original.is_empty() {
        return edited.iter().map(|x| (Action::Insert, x.clone())).collect();
    }
    if edited.is_empty() {
        return original
            .iter()
            .map(|x| (Action::Delete, x.clone()))
            .collect();
    }
    let mut out = Vec::new();
    let ds = lcs(original, edited);
    let (mut i, mut j) = (0usize, 0usize);
    for d in &ds {
        while i < original.len() && original[i] != *d {
            out.push((Action::Delete, original[i].clone()));
            i += 1;
        }
        while j < edited.len() && edited[j] != *d {
            out.push((Action::Insert, edited[j].clone()));
            j += 1;
        }
        out.push((Action::Skip, d.clone()));
        i += 1;
        j += 1;
    }
    while i < original.len() {
        out.push((Action::Delete, original[i].clone()));
        i += 1;
    }
    while j < edited.len() {
        out.push((Action::Insert, edited[j].clone()));
        j += 1;
    }
    out
}
