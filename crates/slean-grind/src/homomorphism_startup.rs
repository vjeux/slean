//! Startup code of `Lean.Meta.Tactic.Grind.Homomorphism`
//! (`src/Lean/Meta/Tactic/Grind/Homomorphism.lean`): `builtin_initialize homExt : SolverExtension
//! State ← registerSolverExtension (return {})`, its `mkInitial` lambda an exported entry (spec 002
//! FR26). Ported by kernel perf (the all-Rust finish line's init steps). The `homExt.setMethods`
//! block is still compiled.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value as _};
use lean_types::init::prelude::Name;

lean_obj::import! {
    /// `return s` as an `IO` action (`initFn._lam_0`, over the initial state).
    pap fn initial_pap(s: Obj) -> Closure = "l___private_Lean_Meta_Tactic_Grind_Homomorphism_0__Lean_Meta_Grind_Homo_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Homomorphism_4000635665____hygCtx___hyg_2____boxed" / 2;
}

/// `({} : State)`: every field its default (empty caches, maps and sets; `initialized := false`),
/// as the compiled closed term builds it.
fn initial_state() -> Obj {
    use lean_containers::phash_map::PersistentHashMapExt as _;
    use lean_types::lean::meta::discr_tree::types::DiscrTree;
    use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems, TheoremsApi as _};
    use lean_types::lean::meta::tactic::grind::homomorphism::{State, StateApi as _};
    let empty = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Nat>::empty()
            .into_obj()
    };
    let thms = Theorems::mk(
        DiscrTree::<Theorem>::from_obj(empty()),
        DiscrTree::<Theorem>::from_obj(empty()),
    );
    let source_types = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::from_obj(
        lean_calls::lean::data::name_map::basic::NAME_SET_EMPTY
            .get()
            .clone()
            .into_obj(),
    );
    // `preds : HomoPredTheorems := {}`: the empty `NameMap`, a tree map's leaf.
    State::mk(empty(), empty(), false, thms, Obj::boxed(1), source_types).into_obj()
}

/// `builtin_initialize homExt : SolverExtension State ← registerSolverExtension (return {})`: its
/// `initFn`.
pub fn init_fn_hom_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    crate::types_solvers::register_solver_extension(initial_pap(initial_state()).into_obj())
        .map(lean_obj::Value::into_obj)
}

/// `return s` (`initFn._lam_0`, over the initial state): the `EST.Out` the compiled lambda
/// returns.
pub fn init_fn_lam_0(s: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(s))
}
