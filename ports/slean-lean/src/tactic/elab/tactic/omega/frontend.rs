//! `src/Lean/Elab/Tactic/Omega/Frontend.lean` (Lean v4.37.0; Copyright (c) 2023 Lean FRO, LLC, Apache 2.0): the tactic, whose whole run
//! is one question to the engine (`slean_meta_arena::omega`).

use super::omega_m;
use crate::meta::imports::MetaResult;
use crate::tactic::elab::tactic::basic::reset_meta_cache_if_env_changed;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util;
use crate::tactic::{calls, runtime};
use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::meta::defs::{OmegaConfig, OmegaConfigApi};
use lean_types::init::prelude::{Inhabited, Name, Syntax};
use lean_types::lean::elab::tactic::omega::core::{Problem, ProblemApi as _};
use lean_types::lean::elab::tactic::omega::frontend::{MetaProblem, MetaProblemApi as _};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::monad::{MetaM, TacticFamily, TacticM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Thunk};
use slean_meta_arena::omega::Question;
use slean_rt::containers::{HashMapExt as _, HashSetExt as _};

crate::names! {
    OMEGA = "Lean.Parser.Tactic.omega";
    OPT_CONFIG = "Lean.Parser.Tactic.optConfig";
    INIT_OMEGA = "Init.Omega";
    TRACE = "omega";
}

/// `omega facts g cfg`: closes `g` by a proof of `False` from `facts`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.omega", boxed)]
pub fn omega(m: &mut MetaM<'_>, facts: List<Expr>, g: MVarId, cfg: OmegaConfig) -> MetaResult<()> {
    use crate::meta::basic::MetaOps as _;
    let goal = g.clone();
    m.with_mvar_context(&g, move |m| {
        // (A question is about one term at least.)
        let no = omega_m::constant(slean_base::name!("False"));
        let terms: Vec<&Expr> = std::iter::once(&no).chain(facts.iter()).collect();
        let question = Question::Contradiction(omega_m::engine_config(&cfg));
        let prf = omega_m::proof(m, question, &terms)?;
        calls::assign(m, &goal, prf);
        Ok(())
    })
}

/// `omegaTactic cfg`
pub fn omega_tactic(t: &mut TacticM<'_>, cfg: OmegaConfig) -> runtime::TacticResult<()> {
    use crate::core::rt::core_m::CoreOps as _;
    // `recordExtraModUse (isMeta := false) `Init.Omega`, which does nothing in that module itself.
    let before = t.inner().inner().inner().env();
    let module = INIT_OMEGA.get().clone();
    if module != crate::env::environment::main_module(&before) {
        use crate::env::extra_mod_uses::record_extra_mod_use_core;
        record_extra_mod_use_core(t, module, false, &Name::anonymous())?;
        reset_meta_cache_if_env_changed(t, &before);
    }
    crate::tactic::elab::tactic::basic::lift_meta_finishing_tactic(t, move |m, g| close(m, &g, cfg))
}

fn close(m: &mut MetaM<'_>, g: &MVarId, cfg: OmegaConfig) -> MetaResult<()> {
    use crate::lean_globals::lean::meta::tactic::util::DEBUG_TERMINAL_TACTICS_AS_SORRY;
    use crate::meta::basic::MetaOps as _;
    use crate::tactic::elab::tactic::false_or_by_contra::false_or_by_contra;
    if crate::data::data::options::get(m.options(), DEBUG_TERMINAL_TACTICS_AS_SORRY.get()) {
        return util::admit(m, g, true);
    }
    let Some(g) = false_or_by_contra(m, g, None)? else {
        return Ok(());
    };
    let goal = g.clone();
    m.with_mvar_context(&g, move |m| {
        let ty = util::get_type(m, &goal)?;
        let new = util::mk_fresh_expr_synthetic_opaque_mvar(m, ty.clone(), Name::anonymous())?;
        let hyps = crate::tactic::elab::tactic::generalize::get_local_hyps(m);
        let hyps = List::from_vec(hyps.into_iter().map(Expr::fvar).collect());
        crate::core::rt::trace::trace_m(m, TRACE.get(), |m| {
            let types = hyps.iter().map(|h: &Expr| m.infer_type(h.clone()));
            let types: Vec<Expr> = types.collect::<MetaResult<_>>()?;
            let n = types.len().to_string();
            let types = types.into_iter().map(|ty| crate::m!(ty)).collect();
            let types = crate::core::rt::message::of_list(List::from_vec(types));
            Ok(crate::m!("analyzing ", n, " hypotheses:\n", types))
        })?;
        omega(m, hyps, crate::data::vocab::expr::mvar_id_bang(&new), cfg)?;
        // (A definition of its own: the proof is large.)
        let value = crate::meta::basic_misc::exports::instantiate_mvars_profiling(m, new)?;
        let e = crate::meta::closure::mk_aux_theorem(m, &ty, &value, true, LOption::none(), true)?;
        calls::assign(m, &goal, e);
        Ok(())
    })
}

/// `evalOmega`: `assumption` first, then `omega`.
#[lean_obj::builtin_tactic(
    "Lean.Parser.Tactic.omega",
    decl = "Lean.Elab.Tactic.Omega.evalOmega",
    lean_src = "Lean/Elab/Tactic/Omega/Frontend.lean:694",
    range = "694:0-698:31",
    selection = "694:4-694:13"
)]
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.evalOmega", boxed)]
pub fn eval_omega(t: &mut TacticM<'_>, stx: Syntax) -> runtime::TacticResult<()> {
    use crate::meta::basic::TransparencyMode;
    use crate::tactic::elab::tactic::{basic, builtin_tactic, config_elabs};
    use crate::tactic::runtime::TacticCtxOps as _;
    use slean_init::core_data::init::prelude::{syntax_get_arg, syntax_is_of_kind};
    if !syntax_is_of_kind(stx.clone(), OMEGA.get()) {
        return throw_unsupported_syntax();
    }
    let (tk, cfg) = (
        syntax_get_arg(&stx, &Nat::small(0)),
        syntax_get_arg(&stx, &Nat::small(1)),
    );
    if !syntax_is_of_kind(cfg.clone(), OPT_CONFIG.get()) {
        return throw_unsupported_syntax();
    }
    let assumption =
        Closure::monadic_over::<TacticFamily, _>(tk, 0, |t: &mut TacticM<'_>, tk, _| {
            let run = |t: &mut TacticM<'_>| builtin_tactic::exports::eval_assumption(t, &tk);
            let r = t.with_transparency_tactic(TransparencyMode::Instances, run);
            r.map(|_| Obj::boxed(0)).map_err(Value::into_obj)
        });
    let omega = Closure::monadic_over::<TacticFamily, _>(cfg, 1, |t: &mut TacticM<'_>, cfg, _| {
        let default = OmegaConfig::mk(true, true, true, true);
        let r = config_elabs::elab_omega_config(t, cfg, default, true);
        let r = r.and_then(|cfg| omega_tactic(t, cfg));
        r.map(|()| Obj::boxed(0)).map_err(Value::into_obj)
    });
    basic::exports::or_else(t, assumption.into_obj(), omega.into_obj())?;
    Ok(())
}

/// `MetaProblem.trivial`: every field at its default.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.MetaProblem.trivial",
    module = "Lean.Elab.Tactic.Omega.Frontend"
)]
pub fn meta_problem_trivial() -> MetaProblem {
    static TRIVIAL: lean_obj::LeanLazy<MetaProblem> = lean_obj::LeanLazy::new(|| {
        let nothing = lean_obj::LThunk::pure(lean_obj::LString::new("")).into_obj();
        let problem = Problem::mk(
            lean_obj::LArray::new(),
            Nat::small(0),
            Value::from_obj(HashMap::<Name, Obj>::empty().into_obj()),
            Value::from_obj(HashSet::<Name>::empty().into_obj()),
            List::nil(),
            true,
            LOption::none(),
            Thunk::from_obj(nothing),
        );
        MetaProblem::mk(problem, List::nil(), List::nil(), HashSet::empty())
    });
    TRIVIAL.get().clone()
}

/// `MetaProblem.instInhabited`
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.Omega.MetaProblem.instInhabited",
    module = "Lean.Elab.Tactic.Omega.Frontend"
)]
pub fn meta_problem_inst_inhabited() -> Inhabited<MetaProblem> {
    Inhabited::from_obj(meta_problem_trivial().into_obj())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Omega_Frontend_0__Lean_Elab_Tactic_Omega_instEvalExprOmegaConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.instEvalExprOmegaConfig", module = "Lean.Elab.Tactic.Omega.Frontend")] pub c_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig "_private.Lean.Elab.Tactic.Omega.Frontend.0.Lean.Elab.Tactic.Omega.instEvalExprOmegaConfig" = {
        let v2062_x_1 = boxed(0);
        let v2069_x_1 = s("OmegaConfig");
        let v2069_x_2 = s("Omega");
        let v2069_x_3 = s("Meta");
        let v2069_x_4 = s("Lean");
        let v2062_x_2 = f_l_lean_name_mkstr4(v2069_x_4.clone(), v2069_x_3.clone(), v2069_x_2.clone(), v2069_x_1.clone());
        let v2063_x_1 = f_l_lean_expr_const_override(v2062_x_2.clone(), v2062_x_1.clone());
        let v2064_x_1 = ctor(1, [v2063_x_1.clone()], 0).finish();
        let v2064_x_2 = obj(p_l_private_lean_elab_tactic_omega_frontend_0_lean_elab_tactic_omega_instevalexpromegaconfig_evalexpr_boxed_0());
        ctor(0, [v2064_x_2.clone(), v2064_x_1.clone()], 0).finish()
    } }
}
