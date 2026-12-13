//! Lookups in v4.37's per-module constant prefix trees and their import-time merge (lean4
//! src/Lean/ConstTrie.lean, v4.37.0-rc2; Copyright Lean FRO, Apache 2.0), on the objects as
//! compiled code lays them out:
//!
//! ```text
//! ConstTrie α     leaf key val (0) | inner key children (1) | node key val children (2)
//! ImportedTree α  mod modIdx tree (0) | merged key entry? children (1)
//!                 | lazy key entry? (Thunk children) (2)
//! ImportedConsts  { cache? : Option LookupCache, tree : ImportedTree α }
//! ```
//!
//! A node's children are sorted by their keys' name hashes and found by binary search, the final
//! component telling apart equal hashes (`findChildIdx?`). A path is the looked-up name and its
//! prefixes, innermost first (`prefixesOf`); a walk starts at the root with `i = path.len()` and
//! steps to the child keyed `path[i - 1]`.

use lean_obj::{LArray, LString, LThunk, Nat, Obj, Value};
use lean_types::init::prelude::Name;

/// `Name.hash`: the hash a `str`/`num` name stores, 1723 for `anonymous`.
fn name_hash(n: &Obj) -> u64 {
    n.ctor().map_or(1723, |c| c.u64(0))
}

/// `lastPartEq a b`: whether the final components agree (both prefixes known to be equal).
fn last_part_eq(a: &Obj, b: &Obj) -> bool {
    match (a.ctor(), b.ctor()) {
        (None, None) => true,
        (Some(ca), Some(cb)) if ca.tag() == cb.tag() => {
            let (x, y) = (ca.field(1), cb.field(1));
            if ca.tag() == 1 {
                LString::cast_ref(x).as_bytes() == LString::cast_ref(y).as_bytes()
            } else {
                Nat::cast_ref(x) == Nat::cast_ref(y)
            }
        }
        _ => false,
    }
}

/// `findChildIdx? cs keyOf k`: the index of the child keyed `k` among `cs`, sorted by key hash
/// (the first index whose key hash is at least `k`'s, then the run of equal hashes).
fn find_child_idx(cs: &LArray<Obj>, key_of: fn(&Obj) -> &Obj, k: &Obj) -> Option<usize> {
    let cs = cs.as_slice();
    let h = name_hash(k);
    let (mut lo, mut hi) = (0, cs.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if name_hash(key_of(&cs[mid])) < h {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    for j in lo..cs.len() {
        let c = key_of(&cs[j]);
        if name_hash(c) != h {
            return None;
        }
        if last_part_eq(c, k) {
            return Some(j);
        }
    }
    None
}

/// `prefixesOf n`: `n` and its prefixes, innermost first, without the anonymous root.
fn prefixes_of(n: &Name) -> Vec<&Obj> {
    let mut out = Vec::with_capacity(8);
    let mut n = n.obj();
    while let Some(c) = n.ctor() {
        out.push(n);
        n = c.field(0);
    }
    out
}

/// `ConstTrie.key`.
fn trie_key(t: &Obj) -> &Obj {
    t.ctor().expect("a ConstTrie").field(0)
}

/// `ConstTrie.findAux t path i`: the value of `path[0]` below `t`, the node for `path[i]` (the
/// root when `i = path.len()`).
fn trie_find_aux<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Option<&'a Obj> {
    loop {
        let c = t.ctor().expect("a ConstTrie");
        let children = match c.tag() {
            // `leaf _ v`
            0 => return (i == 0).then(|| c.field(1)),
            // `inner _ cs`
            1 if i == 0 => return None,
            1 => c.field(1),
            // `node _ v cs`
            _ if i == 0 => return Some(c.field(1)),
            _ => c.field(2),
        };
        let cs = LArray::<Obj>::cast_ref(children);
        let j = find_child_idx(cs, trie_key, path[i - 1])?;
        t = &cs.as_slice()[j];
        i -= 1;
    }
}

/// `ImportedTree.key`.
fn tree_key(t: &Obj) -> &Obj {
    let c = t.ctor().expect("an ImportedTree");
    if c.tag() == 0 {
        trie_key(c.field(1))
    } else {
        c.field(0)
    }
}

/// Where a walk of an `ImportedTree` ends: in a module's own tree (its value and module index),
/// at a merged node's `entry? : Option (α × Nat)`, or nowhere.
pub enum Found<'a> {
    Module(&'a Obj, &'a Obj),
    Entry(&'a Obj),
    None,
}

/// `ImportedTree.findEntryAux t path i` as a [`Found`]: a `lazy` node's children are forced
/// (`Thunk.get`) when the walk passes through it.
fn tree_find<'a>(mut t: &'a Obj, path: &[&Obj], mut i: usize) -> Found<'a> {
    loop {
        let c = t.ctor().expect("an ImportedTree");
        let children = match c.tag() {
            // `mod modIdx tree`
            0 => {
                return match trie_find_aux(c.field(1), path, i) {
                    Some(v) => Found::Module(v, c.field(0)),
                    None => Found::None,
                };
            }
            // `merged _ e? cs` and `lazy _ e? cs`
            _ if i == 0 => return Found::Entry(c.field(1)),
            1 => LArray::<Obj>::cast_ref(c.field(2)),
            _ => LThunk::<LArray<Obj>>::cast_ref(c.field(2)).get(),
        };
        let Some(j) = find_child_idx(children, tree_key, path[i - 1]) else {
            return Found::None;
        };
        t = &children.as_slice()[j];
        i -= 1;
    }
}

/// `ImportedConsts.findEntry? t n` (the tree is object 1 of `t`), as a [`Found`] that allocates
/// nothing.
pub fn find<'a>(t: &'a Obj, n: &Name) -> Found<'a> {
    let tree = t.ctor().expect("an ImportedConsts").field(1);
    let path = prefixes_of(n);
    tree_find(tree, &path, path.len())
}

/// `ImportedConsts.findEntry? t n`: the value for `n` with the index of the first module declaring
/// it, `Option (α × Nat)`. An entry in a module's own tree is a new `(value, modIdx)` pair, as
/// the compiled `findEntryAux` builds it; a merged node's is its stored `entry?`.
pub fn find_entry(t: &Obj, n: &Name) -> Obj {
    match find(t, n) {
        Found::Module(v, idx) => {
            let pair = Obj::new_ctor(0, [v.clone(), idx.clone()], 0).finish();
            Obj::new_ctor(1, [pair], 0).finish()
        }
        Found::Entry(e) => e.clone(),
        Found::None => Obj::boxed(0),
    }
}

/// The module index of `ImportedConsts.findEntry? t n`, plus one, or zero when not found (the
/// `findConstModIdxCached?` scalar, which allocates nothing).
pub fn find_mod_idx(t: &Obj, n: &Name) -> usize {
    let idx = match find(t, n) {
        Found::Module(_, idx) => idx,
        // `some (v, idx)`
        Found::Entry(e) => match e.ctor() {
            Some(c) => c.field(0).ctor().expect("a pair").field(1),
            None => return 0,
        },
        Found::None => return 0,
    };
    idx.unbox().map_or(usize::MAX, |i| i + 1)
}

/// `ImportedConsts.find? t n`: the value for `n`, borrowed.
pub fn find_val<'a>(t: &'a Obj, n: &Name) -> Option<&'a Obj> {
    match find(t, n) {
        Found::Module(v, _) => Some(v),
        Found::Entry(e) => e
            .ctor()
            .map(|c| c.field(0).ctor().expect("a pair").field(0)),
        Found::None => None,
    }
}
