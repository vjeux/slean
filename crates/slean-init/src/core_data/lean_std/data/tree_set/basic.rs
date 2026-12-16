//! Std/Data/TreeSet/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29). A `TreeSet α cmp` is its
//! `TreeMap α Unit cmp`, so its `Impl` tree.

use lean_containers::tree_map::raw;
use lean_obj::{Obj, Value};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::{List, ListApi};

/// `Std.TreeSet.isEmpty t` (`Impl.isEmpty`: `true` for `leaf`).
pub fn tree_set_is_empty(_cmp: &Obj, t: &TreeSet<Obj>) -> bool {
    raw::size(t.as_obj()) == 0
}

/// `Std.TreeSet.toList t` (`Impl.keys`, a `foldr` consing each key): the elements in order.
pub fn tree_set_to_list(_cmp: &Obj, t: TreeSet<Obj>) -> List<Obj> {
    let v = raw::foldl(t.as_obj(), Vec::new(), |mut acc, k, _| {
        acc.push(k.clone());
        acc
    });
    List::from_vec(v)
}
