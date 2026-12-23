//! `Lean.Meta.Tactic.Grind.VarRename`'s instance lambdas (src/Lean/Meta/Tactic/Grind/VarRename.lean),
//! the closures of the generated `instAndThenVarCollector` and `instCoeFunVarRenameForallVar`
//! globals (spec 016). Ported by compiler-ir (kernel-perf's link-check slice).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value as _};

/// `instance : AndThen VarCollector where andThen c₁ c₂ := fun s => c₂ () (c₁ s)`
/// (`instAndThenVarCollector._lam_0`).
#[lean_obj::lean_export("Lean.Meta.Grind.instAndThenVarCollector._lam_0")]
pub fn inst_and_then_var_collector_lam_0(c1: Obj, c2: Obj, s: Obj) -> Obj {
    let s = Closure::from_obj(c1).into_apply1(s);
    Closure::from_obj(c2).into_apply2(Obj::boxed(0), s)
}

/// `instance : CoeFun VarRename (fun _ => Var → Var) where coe := fun s x => s.map[x]?.getD 0`
/// (`instCoeFunVarRenameForallVar._lam_0`, over the `Hashable Nat` instance `UInt64.ofNat`, which
/// `Nat`'s container key hash is).
#[lean_obj::lean_export("Lean.Meta.Grind.instCoeFunVarRenameForallVar._lam_0", boxed)]
pub fn inst_coe_fun_var_rename_lam_0(_hashable: Obj, map: &Obj, x: Obj) -> Obj {
    use slean_rt::containers::HashMapExt as _;
    let map = lean_types::lean_std::data::hash_map::basic::HashMap::<lean_obj::Nat, lean_obj::Nat>::cast_ref(map);
    match map.get(&lean_obj::Nat::from_obj(x)) {
        Some(v) => v.clone().into_obj(),
        None => Obj::boxed(0),
    }
}
