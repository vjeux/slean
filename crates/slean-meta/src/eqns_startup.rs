//! Startup code of `Lean.Meta.Eqns` (`src/Lean/Meta/Eqns.lean`): its two deprecated
//! `register_builtin_option`s' `initFn`s and its two `IO.Ref`s'. (Its suffix constants are
//! elaborator core's, pending in closed_terms.rs.) Ported by compiler-ir for elaborator core (the
//! coordinator's startup work).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::options::Option as LeanOption;

/// `register_builtin_option backward.eqns.nonrecursive : Bool` (deprecated since 2026-03-30).
pub fn init_fn_backward_eqns_nonrecursive() -> Result<LeanOption<Obj>, IoError> {
    slean_data::data::options::register_builtin_bool_option_deprecated(
        slean_data::data::options::name("backward.eqns.nonrecursive"),
        true,
        "Create fine-grained equational lemmas even for non-recursive definitions.",
        slean_data::data::options::name("Lean.Meta.backward.eqns.nonrecursive"),
        "2026-03-30",
        None,
    )
}

/// `register_builtin_option backward.eqns.deepRecursiveSplit : Bool` (deprecated since
/// 2026-03-30).
pub fn init_fn_backward_eqns_deep_recursive_split() -> Result<LeanOption<Obj>, IoError> {
    slean_data::data::options::register_builtin_bool_option_deprecated(
        slean_data::data::options::name("backward.eqns.deepRecursiveSplit"),
        true,
        "Create equational lemmas for recursive functions like for non-recursive functions. If disabled, match statements in recursive function definitions that do not contain recursive calls do not cause further splits in the equational lemmas. This was the behavior before Lean 4.12, and the purpose of this option is to help migrating old code.",
        slean_data::data::options::name("Lean.Meta.backward.eqns.deepRecursiveSplit"),
        "2026-03-30",
        None,
    )
}

/// `private builtin_initialize getEqnsFnsRef : IO.Ref (List GetEqnsFn) ← IO.mkRef []`: its
/// `initFn`.
pub fn init_fn_get_eqns_fns_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(0))
        .as_obj()
        .clone())
}

/// `private builtin_initialize getUnfoldEqnFnsRef : IO.Ref (List GetUnfoldEqnFn) ← IO.mkRef []`:
/// its `initFn`.
pub fn init_fn_get_unfold_eqn_fns_ref() -> Result<Obj, IoError> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(0))
        .as_obj()
        .clone())
}
