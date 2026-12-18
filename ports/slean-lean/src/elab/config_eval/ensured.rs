//! The `EvalExpr` and `EvalTerm` instances that `ensureEvalExpr` and `ensureEvalTerm` (Lean
//! v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalExpr.lean` and `DeriveEvalTerm.lean`, Copyright
//! Lean FRO, LLC, Apache 2.0) derive for Lean's own configuration types, from the
//! `declare_config_elab` commands of the tactics' modules and from `MetaInstances.lean` (spec 002
//! FR17). Each method is the engine's reader over the type's descriptor, which
//! `#[derive(LeanConfig)]` writes on the type's lean-types item: [`derived_eval_expr`],
//! [`derived_eval_term`]. An instance object is the closure over its one method.

#![forbid(unsafe_code)]

use super::engine::{derived_eval_expr, derived_eval_term};
use lean_obj::{Obj, Value};
use lean_types::derive_config::LeanConfigTy;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, TermM};
use lean_types::{Boxed, BoxedApi};

type R<T> = Result<T, Exception>;

/// `evalExpr` of a structure's derived `EvalExpr`: the structure read from its value's `Expr`.
macro_rules! eval_expr {
    ($($(#[$m:meta])* $f:ident: $ty:ty;)*) => {$(
        $(#[$m])*
        pub fn $f(m: &mut MetaM<'_>, e: Expr) -> R<$ty> {
            derived_eval_expr(m, &<$ty as LeanConfigTy>::TY, &e).map(Value::from_obj)
        }
    )*};
}

/// `evalExpr` of an enumeration's derived `EvalExpr`: the constructor's index, unboxed.
macro_rules! eval_expr_enum {
    ($($(#[$m:meta])* $f:ident: $ty:ty;)*) => {$(
        $(#[$m])*
        pub fn $f(m: &mut MetaM<'_>, e: Expr) -> R<$ty> {
            derived_eval_expr(m, &<$ty as LeanConfigTy>::TY, &e)
                .map(|o| <Boxed<$ty> as BoxedApi<$ty>>::get(&Value::from_obj(o)))
        }
    )*};
}

/// `evalExpr` of a one-field structure over a `Bool` (a `bool` to its callers), read through its
/// descriptor type (`<Type>Cfg`).
macro_rules! eval_expr_flag {
    ($($(#[$m:meta])* $f:ident: $cfg:ty;)*) => {$(
        $(#[$m])*
        pub fn $f(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
            derived_eval_expr(m, &<$cfg as LeanConfigTy>::TY, &e).map(|o| o.unbox() == Some(1))
        }
    )*};
}

/// `evalTerm` of a derived `EvalTerm`: the value and its `Expr`, as the pair `α × Expr`.
macro_rules! eval_term {
    ($($(#[$m:meta])* $f:ident: $ty:ty;)*) => {$(
        $(#[$m])*
        pub fn $f<S: Value>(m: &mut TermM<'_>, stx: S) -> R<Obj> {
            derived_eval_term(m, &<$ty as LeanConfigTy>::TY, &Value::from_obj(Value::into_obj(stx)))
                .map(|(v, e)| Obj::new_ctor(0, [v, Value::into_obj(e)], 0).finish())
        }
    )*};
}

eval_expr! {
    #[lean_obj::lean_export("_private.Lean.Elab.BuiltinCommand.0.Lean.Elab.Command.instEvalExprReduceConfig.evalExpr", boxed)]
    reduce_config: lean_types::init::meta_types::ReduceConfig;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalExprOccurrences.evalExpr", boxed)]
    occurrences: lean_types::init::meta_types::Occurrences;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Decide.0.Lean.Elab.Tactic.instEvalExprDecideConfig.evalExpr", boxed)]
    decide_config: lean_types::init::tactics::DecideConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.VCGen.Basic.0.Lean.Elab.Tactic.Do.instEvalExprConfig.evalExpr", boxed)]
    vcgen_config: lean_types::lean_std::tactic::r#do::syntax::Config;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfig.evalExpr", boxed)]
    grind_config: lean_types::init::grind::config::Config;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprConfigInteractive.evalExpr", boxed)]
    grind_config_interactive: lean_types::init::grind::config::ConfigInteractive;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprCutsatConfig.evalExpr", boxed)]
    cutsat_config: lean_types::init::grind::config::CutsatConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprGrobnerConfig.evalExpr", boxed)]
    grobner_config: lean_types::init::grind::config::GrobnerConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprLinarithConfig.evalExpr", boxed)]
    linarith_config: lean_types::init::grind::config::LinarithConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprNoopConfig.evalExpr", boxed)]
    noop_config: lean_types::init::grind::config::NoopConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Config.0.Lean.Elab.Tactic.instEvalExprOrderConfig.evalExpr", boxed)]
    order_config: lean_types::init::grind::config::OrderConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprExtractLetsConfig.evalExpr", boxed)]
    extract_lets_config: lean_types::init::meta_types::ExtractLetsConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Lets.0.Lean.Elab.Tactic.instEvalExprLiftLetsConfig.evalExpr", boxed)]
    lift_lets_config: lean_types::init::meta_types::LiftLetsConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.LibrarySearch.0.Lean.Elab.LibrarySearch.instEvalExprLibrarySearchConfig.evalExpr", boxed)]
    library_search_config: lean_types::init::tactics::LibrarySearchConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprConfig.evalExpr", boxed)]
    norm_cast_simp_config: lean_types::init::meta_types::SimpConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.NormCast.0.Lean.Elab.Tactic.NormCast.instEvalExprNormCastConfig.evalExpr", boxed)]
    norm_cast_config: lean_types::init::meta_types::NormCastConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.instEvalExprOmegaConfig.evalExpr", boxed)]
    omega_config: lean_types::init::meta::defs::OmegaConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Rewrite.0.Lean.Elab.Tactic.instEvalExprConfig.evalExpr", boxed)]
    rewrite_config: lean_types::init::meta::defs::Config;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig_1.evalExpr", boxed)]
    dsimp_config: lean_types::init::meta_types::DSimpConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfig.evalExpr", boxed)]
    simp_config: lean_types::init::meta_types::SimpConfig;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Simp.0.Lean.Elab.Tactic.instEvalExprConfigCtx.evalExpr", boxed)]
    simp_config_ctx: lean_types::init::meta_types::ConfigCtx;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Try.0.Lean.Elab.Tactic.instEvalExprConfig.evalExpr", boxed)]
    try_config: lean_types::init::r#try::Config;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprBVDecideConfig.evalExpr", boxed)]
    bv_decide_config: lean_types::lean_std::tactic::bv_decide::syntax::BVDecideConfig;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprConfig.evalExpr", boxed)]
    epr_config: lean_types::lean_std::tactic::bv_decide::syntax::EprConfig;
}

eval_expr_enum! {
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalExprApplyNewGoals.evalExpr", boxed, ret_repr = u8)]
    apply_new_goals: lean_types::init::meta::defs::ApplyNewGoals;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalExprEtaStructMode.evalExpr", boxed, ret_repr = u8)]
    eta_struct_mode: lean_types::init::meta_types::EtaStructMode;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalExprTransparencyMode.evalExpr", boxed, ret_repr = u8)]
    transparency_mode: lean_types::init::meta_types::TransparencyMode;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprSolverMode.evalExpr", boxed, ret_repr = u8)]
    solver_mode: lean_types::lean_std::tactic::bv_decide::syntax::SolverMode;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalExprEprSymBreak.evalExpr", boxed, ret_repr = u8)]
    epr_sym_break: lean_types::lean_std::tactic::bv_decide::syntax::EprSymBreak;
}

eval_expr_flag! {
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.ElabTerm.0.Lean.Elab.Tactic.instEvalExprConstructorConfig.evalExpr", boxed)]
    constructor_config: lean_types::init::tactics::ConstructorConfigCfg;
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.instEvalExprImpossibleConfig.evalExpr", boxed)]
    impossible_config: lean_types::init::tactics::ImpossibleConfigCfg;
}

eval_term! {
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermApplyNewGoals.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    apply_new_goals_term: lean_types::init::meta::defs::ApplyNewGoals;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermEtaStructMode.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    eta_struct_mode_term: lean_types::init::meta_types::EtaStructMode;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermOccurrences.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    occurrences_term: lean_types::init::meta_types::Occurrences;
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.instEvalTermTransparencyMode.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    transparency_mode_term: lean_types::init::meta_types::TransparencyMode;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermSolverMode.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    solver_mode_term: lean_types::lean_std::tactic::bv_decide::syntax::SolverMode;
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.BVDecide.Attr.0.Lean.Meta.Tactic.BVDecide.instEvalTermEprSymBreak.evalTerm", boxed, types(x0 = "lean_types::init::prelude::TSyntax"))]
    epr_sym_break_term: lean_types::lean_std::tactic::bv_decide::syntax::EprSymBreak;
}

lean_obj::import! {
    pap fn apply_new_goals_closure() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalExprApplyNewGoals_evalExpr___boxed" / 6;
    pap fn eta_struct_mode_closure() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalExprEtaStructMode_evalExpr___boxed" / 6;
    pap fn occurrences_closure() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalExprOccurrences_evalExpr___boxed" / 6;
    pap fn transparency_mode_closure() -> lean_obj::closure::Closure = "l_Lean_Elab_ConfigEval_instEvalExprTransparencyMode_evalExpr___boxed" / 6;
}

/// `MetaInstances.lean`'s `instance : EvalExpr ApplyNewGoals`: the closure over its `evalExpr`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.instEvalExprApplyNewGoals",
    module = "Lean.Elab.ConfigEval.MetaInstances"
)]
pub fn inst_apply_new_goals() -> Obj {
    Value::into_obj(apply_new_goals_closure())
}

/// `MetaInstances.lean`'s `instance : EvalExpr EtaStructMode`: the closure over its `evalExpr`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.instEvalExprEtaStructMode",
    module = "Lean.Elab.ConfigEval.MetaInstances"
)]
pub fn inst_eta_struct_mode() -> Obj {
    Value::into_obj(eta_struct_mode_closure())
}

/// `MetaInstances.lean`'s `instance : EvalExpr Occurrences`: the closure over its `evalExpr`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.instEvalExprOccurrences",
    module = "Lean.Elab.ConfigEval.MetaInstances"
)]
pub fn inst_occurrences() -> Obj {
    Value::into_obj(occurrences_closure())
}

/// `MetaInstances.lean`'s `instance : EvalExpr TransparencyMode`: the closure over its
/// `evalExpr`.
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.instEvalExprTransparencyMode",
    module = "Lean.Elab.ConfigEval.MetaInstances"
)]
pub fn inst_transparency_mode() -> Obj {
    Value::into_obj(transparency_mode_closure())
}
