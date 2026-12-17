//! Std/Data/TreeMap/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR29). A `TreeMap` is its `Impl`
//! tree (one-field wrappers), whose order (`cmp`) is a parameter, not data.

use lean_containers::tree_map::raw;
use lean_obj::{Obj, Value};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::{List, ListApi, Prod, ProdApi};

/// `Std.TreeMap.isEmpty t` (`Impl.isEmpty`: `true` for `leaf`).
#[lean_obj::lean_export("Std.TreeMap.isEmpty", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn tree_map_is_empty(_cmp: &Obj, t: &TreeMap<Obj, Obj>) -> bool {
    raw::size(t.as_obj()) == 0
}

/// `Std.TreeMap.toList t` (`Impl.Const.toList`, a `foldr` consing `(k, v)`): the bindings in key
/// order.
#[lean_obj::lean_export("Std.TreeMap.toList", erased = [0, 1], boxed, red_arg(x3))]
pub fn tree_map_to_list(_cmp: &Obj, t: TreeMap<Obj, Obj>) -> List<Prod<Obj, Obj>> {
    let v = raw::foldl(t.as_obj(), Vec::new(), |mut acc, k, v| {
        acc.push(Prod::new(k.clone(), v.clone()));
        acc
    });
    List::from_vec(v)
}
