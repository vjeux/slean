//! The simprocs of Lean v4.37.0's `src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0) by their names: `ite`/`dite` reduction on a decided condition (`reduceIte`, `reduceDIte`,
//! their `dsimp` versions) and disequalities of different constructors (`reduceCtorEq`), all of which the engine has
//! ([`own`]).

use super::*;

// spec 036 FR4: `ite_cond_eq_{true,false}` / `dite_cond_eq_{true,false}` were renamed to
// `ite_eq_{left_of_eq_true,right_of_eq_false}` in v4.34.

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `reduceIte`.
    #[lean_obj::builtin_simproc(
        decl = "reduceIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:15",
        keys = "c:ite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("reduceIte", monad = MetaSimpM, boxed)]
    pub fn reduce_ite(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::simproc(m, "reduceIte", &e)
    }

    /// `reduceDIte`.
    #[lean_obj::builtin_simproc(
        decl = "reduceDIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:27",
        keys = "c:dite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("reduceDIte", monad = MetaSimpM, boxed)]
    pub fn reduce_dite(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::simproc(m, "reduceDIte", &e)
    }

    /// `dreduceIte`.
    #[lean_obj::builtin_dsimproc(
        decl = "dreduceIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:45",
        keys = "c:ite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("dreduceIte", monad = MetaSimpM, boxed)]
    pub fn dreduce_ite(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::dsimproc(m, "dreduceIte", &e)
    }

    /// `dreduceDIte`.
    #[lean_obj::builtin_dsimproc(
        decl = "dreduceDIte",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:72",
        keys = "c:dite:5 * * * * *",
        sets = "simp seval",
        pre
    )]
    #[lean_obj::lean_export("dreduceDIte", monad = MetaSimpM, boxed)]
    pub fn dreduce_dite(m: &mut SimpM<'_>, e: Expr) -> R<TransformStep> {
        super::own::dsimproc(m, "dreduceDIte", &e)
    }

    /// `reduceCtorEq`.
    #[lean_obj::builtin_simproc(
        decl = "reduceCtorEq",
        lean_src = "Lean/Meta/Tactic/Simp/BuiltinSimprocs/Core.lean:88",
        keys = "c:Eq:3 * * *",
        sets = "simp seval"
    )]
    #[lean_obj::lean_export("reduceCtorEq", monad = MetaSimpM, boxed)]
    pub fn reduce_ctor_eq(m: &mut SimpM<'_>, e: Expr) -> R<Step> {
        super::own::simproc(m, "reduceCtorEq", &e)
    }
}
