//! `Lean.Elab.Tactic.Grind.Config` (`src/Lean/Elab/Tactic/Grind/Config.lean`): the `evalConfig`
//! closures `make_elab_grind_config` builds, `fun c => do let cfg : S ← evalExprWithElab c; return
//! { cfg with }` for each configuration structure `S`, as exported entries (spec 002 FR26; the
//! compiled `{ cfg with }` is the value itself). Each reads its structure through the module's
//! `EvalExpr S` instance (olean/db's derived instance once it lands, the same symbol). Ported by
//! kernel perf (the all-Rust finish line's unresolved symbols, tactics' share).

use lean_obj::Obj;
use lean_types::init::prelude::Syntax;
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;

lean_obj::global! {
    pub static INST_CONFIG: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprConfig";
    pub static INST_CONFIG_INTERACTIVE: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprConfigInteractive";
    pub static INST_CUTSAT_CONFIG: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprCutsatConfig";
    pub static INST_LINARITH_CONFIG: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprLinarithConfig";
    pub static INST_ORDER_CONFIG: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprOrderConfig";
    pub static INST_GROBNER_CONFIG: Obj = "l___private_Lean_Elab_Tactic_Grind_Config_0__Lean_Elab_Tactic_instEvalExprGrobnerConfig";
}

/// `evalExprWithElab c` at the instance `inst` (`ConfigEval.evalExprWithElab`).
fn eval(m: &mut TermM<'_>, inst: &Obj, c: Obj) -> Result<Obj, Exception> {
    crate::elab::config_eval::basic::eval_expr_with_elab(m, inst, &Syntax::from_obj(c))
}

/// `elabGrindConfig`'s `evalConfig` (its compiled form is `evalExprWithElab`'s specialization at
/// `Grind.Config`).
#[lean_obj::lean_export(
    "Lean.Elab.ConfigEval.evalExprWithElab._at_.Lean.Elab.Tactic.elabGrindConfig.spec_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_grind_config(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_CONFIG.get(), c)
}

/// `elabGrindConfigInteractive`'s `evalConfig` (`_redArg._lam_0`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.elabGrindConfigInteractive._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_grind_config_interactive(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_CONFIG_INTERACTIVE.get(), c)
}

/// `elabCutsatConfig`'s `evalConfig` (`_redArg._lam_0`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.elabCutsatConfig._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_cutsat_config(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_CUTSAT_CONFIG.get(), c)
}

/// `elabLinarithConfig`'s `evalConfig` (`_redArg._lam_0`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.elabLinarithConfig._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_linarith_config(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_LINARITH_CONFIG.get(), c)
}

/// `elabOrderConfig`'s `evalConfig` (`_redArg._lam_0`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.elabOrderConfig._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_order_config(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_ORDER_CONFIG.get(), c)
}

/// `elabGrobnerConfig`'s `evalConfig` (`_redArg._lam_0`).
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.elabGrobnerConfig._redArg._lam_0",
    via = "Lean.Elab.Term.TermElabM",
    boxed
)]
pub fn eval_grobner_config(m: &mut TermM<'_>, c: Obj) -> Result<Obj, Exception> {
    eval(m, INST_GROBNER_CONFIG.get(), c)
}
