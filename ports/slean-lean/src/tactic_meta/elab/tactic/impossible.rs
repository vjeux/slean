//! Port of Lean v4.37.0's `Lean.Elab.Tactic.Impossible` (Lean/Elab/Tactic/Impossible.lean):
//! `mkImpossibleNegType`, the negated reverted goal the `impossible` tactic's inner proof must
//! inhabit, and `evalImpossible` (the auxiliary theorem it adds under `Elab.async := false`); its
//! configuration elaborator `elabImpossibleConfig` stays compiled for the shared engine.

use crate::meta::basic::MetaOps as _;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::closure::MkValueTypeClosureResultApi as _;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

type Res<T> = Result<T, Exception>;

crate::name! {
    N_TRUE = "True",
    N_FALSE = "False",
    N_X = "x",
}

/// `mkImpossibleNegType mainGoal goalType cfg`: `∀ ms, ¬(∀ xs, body)` over the goal's expression
/// metavariables `ms` (abstracted by `mkValueTypeClosure`) and its reverted hypotheses `xs`, with
/// the metavariables' user names (`x` for anonymous ones). With `cfg.levels`, the declaration's
/// universe parameters become fresh level metavariables instead of being substituted back.
pub fn mk_impossible_neg_type(
    m: &mut MetaM<'_>,
    main_goal: &MVarId,
    goal_type: Expr,
    levels: bool,
) -> Res<Prod<Expr, LArray<Name>>> {
    m.with_mvar_context(main_goal, |m| {
        use lean_types::lean::metavar_context::MetavarDeclApi as _;
        let dummy =
            crate::tactic::meta::tactic::util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                m,
                goal_type,
                Name::anonymous(),
            )?;
        let ExprView::Mvar { mvar_id } = dummy.view() else {
            unreachable!("mkFreshExprSyntheticOpaqueMVar: a metavariable")
        };
        let reverted =
            crate::tactic::meta::tactic::revert::exports::revert_all(m, mvar_id.clone())?;
        let reverted_type = crate::tactic::meta::tactic::util::exports::get_type(m, reverted)?;
        let true_c = Expr::r#const(N_TRUE.get().clone(), List::nil());
        let r =
            crate::meta::closure::exports::mk_value_type_closure(m, reverted_type, true_c, false)?;
        let r_type_levels = if levels {
            let mut ls = Vec::new();
            for _ in r.level_params().iter() {
                ls.push(m.mk_fresh_level_mvar()?);
            }
            LArray::from_vec(ls)
        } else {
            r.level_args().clone()
        };
        let r_type = crate::meta::level_params::exports::instantiate_level_params_array(
            r.r#type(),
            r.level_params().clone(),
            r_type_levels,
        );
        let n = r.expr_args().iter().count();
        let neg_type =
            m.forall_telescope_reducing_aux(r_type, Some(n), false, false, |m, ms, rev_body| {
                let neg_body = if crate::meta::infer_type::exports::is_prop(m, rev_body.clone())? {
                    crate::data::vocab::expr3::mk_not(rev_body)
                } else {
                    let false_c = Expr::r#const(N_FALSE.get().clone(), List::nil());
                    crate::env::core_m_ops::mk_arrow(m.inner_mut(), rev_body, false_c)?
                };
                crate::meta::binding::exports::mk_forall_fvars(
                    m,
                    &LArray::from_vec(ms.to_vec()),
                    neg_body,
                    false,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            })?;
        let mut names = Vec::new();
        for e in r.expr_args().iter() {
            let ExprView::Mvar { mvar_id } = e.view() else {
                names.push(N_X.get().clone());
                continue;
            };
            let decl = crate::meta::meta_basic::exports::mvar_id_get_decl(m, mvar_id.clone())?;
            let n = decl.user_name().clone();
            names.push(
                if matches!(n.view(), lean_types::init::prelude::NameView::Anonymous) {
                    N_X.get().clone()
                } else {
                    n
                },
            );
        }
        Ok(Prod::new(neg_type, LArray::from_vec(names)))
    })
}

crate::name! {
    N_IMPOSSIBLE_KIND = "_impossible",
}

lean_obj::global! {
    /// `Elab.async`.
    pub static ELAB_ASYNC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_async";
}

/// `elabImpossibleConfig cfg init logExceptions` (`declare_config_elab elabImpossibleConfig
/// Parser.Tactic.ImpossibleConfig`): the shared configuration elaborator over lean-types'
/// `ImpossibleConfigCfg` descriptor. The configuration is a one-`Bool` structure, so its object is
/// the boxed `levels`.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabImpossibleConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_impossible_config(
    t: &mut lean_types::monad::TacticM<'_>,
    cfg: lean_types::init::prelude::Syntax,
    init: bool,
    log_exceptions: bool,
) -> Res<bool> {
    let init = lean_types::init::tactics::ImpossibleConfigCfg::from_obj(lean_obj::Obj::boxed(
        init as usize,
    ));
    let r = crate::tactic::elab::tactic::config_elabs::config_elab(t, cfg, init, log_exceptions)?;
    Ok(r.into_obj().unbox() == Some(1))
}

/// `evalImpossible`: `impossible (cfg)? by tacs` proves the negation of the (reverted) goal with
/// `tacs`, admitting the goal itself; the proof goes to the kernel as an auxiliary theorem.
pub fn eval_impossible(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &lean_types::init::prelude::Syntax,
) -> Res<()> {
    use crate::tactic::elab::tactic::basic::{
        done, eval_tactic, get_main_goal, get_unsolved_goals, with_options,
        with_tactic_info_context,
    };
    use crate::tactic::runtime::TacticOps;
    use crate::tactic::syntax;
    use lean_types::lean::declaration::{
        ConstantVal, ConstantValApi, Declaration, DeclarationApi, TheoremVal, TheoremValApi,
    };
    fn meta<'a, 'b>(t: &'a mut lean_types::monad::TacticM<'b>) -> &'a mut MetaM<'b> {
        t.inner_mut().inner_mut()
    }
    let kw = syntax::arg(stx, 0);
    let cfg = elab_impossible_config(t, syntax::arg(stx, 1), false, true)?;
    let by_tk = syntax::arg(stx, 2);
    let tacs = syntax::arg(stx, 3);
    let main_goal = get_main_goal(t)?;
    let goal_type = t.with_mvar_context_tactic(&main_goal, |t| {
        let ty = crate::tactic::meta::tactic::util::get_type(meta(t), &main_goal)?;
        Ok(meta(t).instantiate_mvars(ty))
    })?;
    if crate::data::vocab::expr::has_level_mvar(&goal_type) {
        return crate::tactic::calls::throw_error_at(
            meta(t),
            &kw,
            crate::m!(
                "`impossible`: goal contains universe metavariables",
                crate::core::rt::message::indent_expr(&goal_type)
            ),
        );
    }
    let r = mk_impossible_neg_type(meta(t), &main_goal, goal_type, cfg)?;
    let (neg_type, mvar_names) = (r.fst().clone(), r.snd().clone());
    // Admit before running the inner tactic so failures don't get an extra spurious "unsolved
    // goals" from the outer `by`.
    crate::tactic::elab::tactic::basic::admit_goal(meta(t), &main_goal, true)?;
    let rest_goals = get_unsolved_goals(t);
    let neg_mvar = crate::meta::meta_basic::mk_fresh_expr_mvar_at(
        meta(t),
        crate::lean_globals::lean::local_context::EMPTY
            .get()
            .clone(),
        LArray::new(),
        neg_type.clone(),
        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque as u8,
        crate::tactic::names::anonymous(),
        lean_obj::Nat::small(0),
    );
    let neg_mvar_id = crate::data::vocab::expr::mvar_id_bang(&neg_mvar);
    let (_, inner_mvar_id) = crate::tactic::meta::tactic::intro::intro_n(
        meta(t),
        &neg_mvar_id,
        mvar_names.len(),
        List::from_vec(mvar_names.iter().cloned().collect()),
        false,
    )?;
    let r = (|| -> Res<()> {
        t.set_goals(List::cons(inner_mvar_id, List::nil()));
        with_tactic_info_context(t, &by_tk, |t| eval_tactic(t, tacs.clone()))?;
        // Report unsolved goals outside the `by` info node so that the goal view shows the goal
        // of an empty block instead of "no goals" after admitting it.
        done(t)?;
        // Hand the proof to the kernel via a private aux decl so kernel errors surface here
        // rather than being absorbed by the outer `sorry`. Close over remaining (possibly level)
        // mvars so a parametric counter-example is accepted.
        let proof = meta(t).instantiate_mvars(Expr::mvar(neg_mvar_id.clone()));
        let ty = meta(t).instantiate_mvars(neg_type.clone());
        let r = crate::meta::closure::mk_value_type_closure(meta(t), &ty, &proof, false)?;
        let aux_name = mk_aux_decl_name(t, N_IMPOSSIBLE_KIND.get().clone());
        with_options(
            t,
            |opts| option_set_bool(opts, ELAB_ASYNC.get(), false),
            |t| {
                let level_params = List::from_vec(r.level_params.iter().cloned().collect());
                let decl = Declaration::thm_decl(TheoremVal::mk(
                    ConstantVal::mk(aux_name.clone(), level_params, r.r#type.clone()),
                    r.value.clone(),
                    List::cons(aux_name.clone(), List::nil()),
                ));
                crate::env::add_decl::add_decl(meta(t).inner_mut(), decl, false).map(drop)
            },
        )
    })();
    t.set_goals(rest_goals);
    r
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    pub use super::elab_impossible_config;
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.mkImpossibleNegType",
        boxed
    )]
    pub fn mk_impossible_neg_type(
        m: &mut MetaM<'_>,
        main_goal: MVarId,
        goal_type: Expr,
        levels: bool,
    ) -> Res<Prod<Expr, LArray<Name>>> {
        super::mk_impossible_neg_type(m, &main_goal, goal_type, levels)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.impossible",
        decl = "Lean.Elab.Tactic.evalImpossible",
        lean_src = "Lean/Elab/Tactic/Impossible.lean:58"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalImpossible", boxed)]
    pub fn eval_impossible(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: &lean_types::init::prelude::Syntax,
    ) -> Res<()> {
        super::eval_impossible(t, stx)
    }
}

/// `mkAuxDeclName kind` at `TacticM` (`CoreM`'s `MonadDeclNameGenerator`): a name unique in the
/// environment from the state's `auxDeclNGen`, which advances.
fn mk_aux_decl_name(t: &mut lean_types::monad::TacticM<'_>, kind: Name) -> Name {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::{Prod, ProdApi as _};
    let core = t.inner_mut().inner_mut().inner_mut();
    let ngen = core.with_state(|s| s.aux_decl_n_gen().clone());
    let env = crate::core::rt::core_m::CoreOps::env(core);
    let p: Prod<Name, _> = crate::env::core_m_ops::mk_unique_name(env, ngen, kind);
    let (n, ngen) = (p.fst().clone(), p.snd().clone());
    core.state().update(|s| s.with_aux_decl_n_gen(ngen));
    n
}

/// `opt.set opts v` for a Boolean option (`Option.set`: `opts.set opt.name v`).
fn option_set_bool(
    opts: lean_types::lean::data::options::Options,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    v: bool,
) -> lean_types::lean::data::options::Options {
    use lean_types::lean::data::options::OptionApi as _;
    crate::data::data::options::set_bool(opts, opt.name().clone(), v)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_private_lean_elab_tactic_impossible_0_lean_elab_tactic_instevalexprimpossibleconfig_evalexpr_boxed_0() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Impossible_0__Lean_Elab_Tactic_instEvalExprImpossibleConfig_evalExpr___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.instEvalExprImpossibleConfig", module = "Lean.Elab.Tactic.Impossible")] pub c_l_private_lean_elab_tactic_impossible_0_lean_elab_tactic_instevalexprimpossibleconfig "_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.instEvalExprImpossibleConfig" = {
        let v2020_x_1 = boxed(0);
        let v2027_x_1 = s("ImpossibleConfig");
        let v2027_x_2 = s("Tactic");
        let v2027_x_3 = s("Parser");
        let v2027_x_4 = s("Lean");
        let v2020_x_2 = f_l_lean_name_mkstr4(v2027_x_4.clone(), v2027_x_3.clone(), v2027_x_2.clone(), v2027_x_1.clone());
        let v2021_x_1 = f_l_lean_expr_const_override(v2020_x_2.clone(), v2020_x_1.clone());
        let v2022_x_1 = ctor(1, [v2021_x_1.clone()], 0).finish();
        let v2022_x_2 = obj(p_l_private_lean_elab_tactic_impossible_0_lean_elab_tactic_instevalexprimpossibleconfig_evalexpr_boxed_0());
        ctor(0, [v2022_x_2.clone(), v2022_x_1.clone()], 0).finish()
    } }
}

/// The `evalConfigItem` constants (`def_eval_config_item`, private) of this file's `declare_config_elab`s: the `EvalConfigItem` their bodies use, as compiled code reads it (spec 035 FR10).
pub mod eval_config_items {
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.elabImpossibleConfig.evalConfigItem", module = "Lean.Elab.Tactic.Impossible")] pub c_l_impossible_evalconfigitem "_private.Lean.Elab.Tactic.Impossible.0.Lean.Elab.Tactic.elabImpossibleConfig.evalConfigItem" = {
        crate::elab::config_eval::engine::eval_config_item(&<lean_types::init::tactics::ImpossibleConfigCfg as lean_types::derive_config::LeanConfigTy>::TY, &crate::elab::config_eval::engine::View::default())
    } }
}
