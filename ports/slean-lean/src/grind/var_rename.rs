//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/VarRename.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): variable collectors (`collectVar`, `FoundVars.toArray`) and
//! renamings (`VarRename`, `mkVarRename`). `collectMapVars`, generic over its key type, stays
//! Lean's (forwarded).
//!
//! Safe code over lean-types handles and lean-containers; its C entries are generated
//! (by its `#[lean_export]` attributes).

use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::grind::var_rename::{VarRename, VarRenameApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use slean_rt::containers::{HashMapExt, HashSetExt};

/// `FoundVars`.
pub type FoundVars = HashSet<Nat>;

/// `collectVar x s`: `s.insert x`.
#[lean_obj::lean_export("Lean.Meta.Grind.collectVar")]
pub fn collect_var(x: Nat, s: FoundVars) -> FoundVars {
    s.insert(x)
}

/// `FoundVars.toArray s`: the variables, sorted (`qsort` of distinct numbers).
#[lean_obj::lean_export("Lean.Meta.Grind.FoundVars.toArray", boxed)]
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
#[lean_obj::lean_export("Lean.Meta.Grind.mkVarRename", boxed)]
pub fn mk_var_rename(new2old: &LArray<Nat>) -> VarRename {
    let mut old2new: HashMap<Nat, Nat> = HashMap::empty();
    for (new, old) in new2old.iter().enumerate() {
        old2new = old2new.insert(old.clone(), Nat::small(new));
    }
    VarRename::mk(old2new)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_meta_grind_instandthenvarcollector_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instAndThenVarCollector___lam__0" / 3;
        pap fn p_l_lean_meta_grind_instcoefunvarrenameforallvar_lam_0_boxed_1(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_instCoeFunVarRenameForallVar___lam__0___boxed" / 3;
        pap fn p_l_uint64_ofnat_boxed_0() -> lean_obj::closure::Closure = "l_UInt64_ofNat___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instAndThenVarCollector", module = "Lean.Meta.Tactic.Grind.VarRename")] pub c_l_lean_meta_grind_instandthenvarcollector "Lean.Meta.Grind.instAndThenVarCollector" = { obj(p_l_lean_meta_grind_instandthenvarcollector_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instCoeFunVarRenameForallVar", module = "Lean.Meta.Tactic.Grind.VarRename")] pub c_l_lean_meta_grind_instcoefunvarrenameforallvar "Lean.Meta.Grind.instCoeFunVarRenameForallVar" = {
        let v952_x_1 = obj(p_l_uint64_ofnat_boxed_0());
        obj(p_l_lean_meta_grind_instcoefunvarrenameforallvar_lam_0_boxed_1(v952_x_1.clone()))
    } }
}
