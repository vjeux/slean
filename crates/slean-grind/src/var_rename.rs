//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/VarRename.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): variable collectors (`collectVar`, `FoundVars.toArray`) and
//! renamings (`VarRename`, `mkVarRename`). `collectMapVars`, generic over its key type, stays
//! Lean's (forwarded).
//!
//! Safe code over lean-types handles and lean-containers; its C entries are generated
//! (`ports.txt`, `gen/exports.rs`).

use lean_containers::{HashMapExt, HashSetExt};
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::grind::var_rename::{VarRename, VarRenameApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;

/// `FoundVars`.
pub type FoundVars = HashSet<Nat>;

/// `collectVar x s`: `s.insert x`.
pub fn collect_var(x: Nat, s: FoundVars) -> FoundVars {
    s.insert(x)
}

/// `FoundVars.toArray s`: the variables, sorted (`qsort` of distinct numbers).
pub fn found_vars_to_array(s: &FoundVars) -> LArray<Nat> {
    let mut xs: Vec<Nat> = s.fold(Vec::new(), |mut acc, x| {
        acc.push(x.clone());
        acc
    });
    xs.sort();
    LArray::from_vec(xs)
}

/// `f x` for `f : VarRename`: `f.map[x]?.getD 0`.
pub fn rename(f: &VarRename, x: &Nat) -> Nat {
    f.map().get(x).cloned().unwrap_or_else(|| Nat::small(0))
}

/// `mkVarRename new2old`: each old variable mapped to its index.
pub fn mk_var_rename(new2old: &LArray<Nat>) -> VarRename {
    let mut old2new: HashMap<Nat, Nat> = HashMap::empty();
    for (new, old) in new2old.iter().enumerate() {
        old2new = old2new.insert(old.clone(), Nat::small(new));
    }
    VarRename::mk(old2new)
}
