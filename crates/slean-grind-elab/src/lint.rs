//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Lint.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0), the pure helpers: the instance total and the name-suffix test.
//!
//! Stay Lean's: the `#grind_lint` commands and the helpers that read the module's
//! `SimplePersistentEnvExtension`s (their `getState` is inlined into Lean's callers) or run
//! `grind` on artificial goals.
//!
//! Safe code over lean-types handles; entries from export!.

use lean_containers::PersistentHashMapExt;
use lean_obj::{Nat, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::tactic::grind::theorems::Origin;

/// `sum cs`: the total number of generated instances.
pub fn sum(cs: &lean_obj::Obj) -> Nat {
    let cs = PersistentHashMap::<Origin, Nat>::cast_ref(cs);
    cs.foldl(Nat::small(0), |r, _, c| r.add(c))
}

/// `nameEndsWithSuffix name suff`: the last component of `name` ends with `suff`'s string form.
pub fn name_ends_with_suffix(name: &Name, suff: Name) -> bool {
    match name.view() {
        NameView::Str { str, .. } => {
            let s = lean_calls::init::data::to_string::name::to_string(suff, true);
            str.as_str().ends_with(s.as_str())
        }
        _ => false,
    }
}
