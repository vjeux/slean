//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Sym.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `sym =>` mode's tactics (`intro`, `intros`, `apply`,
//! `internalize`, `internalize_all`, `by_contra`, `simp`), the backward-rule cache and the
//! `Sym.simp` variants' methods (the closures Lean's compiled code builds).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::tactic::syntax::{arg, get_id, is_ident, num_args};
use crate::tactic_meta::grind_elab::basic::{
    ensure_sym, get_main_goal, lift_grind_m, lift_sym_m, replace_main_goal,
};
use crate::tactic_meta::grind_elab::runtime::{Res, core_ctx, get, meta, modify, throw_error};
use lean_obj::{Nat, Obj, Value};
use lean_types::List;
use lean_types::init::grind::config::{Config, ConfigApi};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::core_m::ContextApi as CoreContextApi;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::elab::tactic::grind::basic::{CacheApi, StateApi};
use lean_types::lean::meta::sym::apply::BackwardRule;
use lean_types::lean::meta::sym::grind::{IntrosResult, IntrosResultView};
use lean_types::lean::meta::tactic::grind::types::{ContextApi as GrindContextApi, Goal, GoalApi};
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::{GrindM, GrindTacticM};
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

name! {
    TACTIC_HYGIENIC = "tactic.hygienic",
    H = "h",
}

/// `tactic.hygienic.get (← getOptions)` (default `true`).
fn hygienic(t: &GrindTacticM<'_>) -> bool {
    crate::core::rt::options::get_bool(core_ctx(t).to_cold().options(), TACTIC_HYGIENIC.get(), true)
}

/// The goal of an `IntrosResult`, or `msg` thrown.
fn intro_goal(t: &mut GrindTacticM<'_>, r: IntrosResult, msg: &'static str) -> Res<Goal> {
    match r.view() {
        IntrosResultView::Goal { goal, .. } => Ok(goal.clone()),
        IntrosResultView::Failed => throw_error(t, m!(msg)),
    }
}

/// `evalIntroCore internalize ids`: one binder (or one per identifier, `_` getting a fresh
/// name) introduced on the main goal, then the goal internalized when asked.
pub fn eval_intro_core(t: &mut GrindTacticM<'_>, internalize: bool, ids: &[Syntax]) -> Res<()> {
    ensure_sym(t)?;
    let hyg = hygienic(t);
    let goal = get_main_goal(t)?;
    let goal = if ids.is_empty() {
        let r = lift_sym_m(t, move |s| {
            crate::sym::grind::entry_goal_intro_n(s, goal, Nat::small(1), hyg)
        })?;
        intro_goal(t, r, "`intro` failed, no binders to introduce")?
    } else {
        let mut names = Vec::with_capacity(ids.len());
        for id in ids {
            // `binderIdent := ident <|> hole`.
            let x = arg(id, 0);
            if is_ident(&x) {
                names.push(get_id(&x));
            } else {
                names.push(
                    crate::tactic::meta::tactic::intro::exports::mk_fresh_binder_name_for_tactic(
                        meta(t),
                        H.get().clone(),
                    )?,
                );
            }
        }
        let names = lean_obj::LArray::from_vec(names);
        let r = lift_sym_m(t, move |s| {
            crate::sym::grind::entry_goal_intros(s, goal, names, hyg)
        })?;
        intro_goal(t, r, "`intro` failed")?
    };
    let goal = if internalize {
        lift_grind_m(t, move |g| {
            crate::sym::grind::entry_goal_internalize_all(g, goal)
        })?
    } else {
        goal
    };
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// The export of `evalIntroCore` (`ids`, a `TSyntaxArray`, as the compiled array object).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalIntroCore",
    boxed
)]
pub fn entry_eval_intro_core(t: &mut GrindTacticM<'_>, internalize: bool, ids: Obj) -> Res<()> {
    let ids = lean_obj::LArray::<Syntax>::from_obj(ids);
    let ids: Vec<Syntax> = ids.iter().cloned().collect();
    eval_intro_core(t, internalize, &ids)
}

/// `evalIntrosCore internalize`: every binder introduced, then the goal internalized when asked.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalIntrosCore", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_intros_core(t: &mut GrindTacticM<'_>, internalize: bool) -> Res<()> {
    ensure_sym(t)?;
    let hyg = hygienic(t);
    let goal = get_main_goal(t)?;
    let r = lift_sym_m(t, move |s| {
        crate::sym::grind::entry_goal_intros(s, goal, lean_obj::LArray::new(), hyg)
    })?;
    match r.view() {
        IntrosResultView::Goal { goal, .. } => {
            let goal = goal.clone();
            let goal = if internalize {
                lift_grind_m(t, move |g| {
                    crate::sym::grind::entry_goal_internalize_all(g, goal)
                })?
            } else {
                goal
            };
            replace_main_goal(t, List::cons(goal, List::nil()))
        }
        IntrosResultView::Failed => throw_error(t, m!("`intros` failed")),
    }
}

/// `getOrCreateBackwardRule declName`: the declaration's backward rule, cached by name.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.getOrCreateBackwardRule", boxed, red_arg(x0, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn get_or_create_backward_rule(t: &mut GrindTacticM<'_>, decl_name: Name) -> Res<BackwardRule> {
    let cache = get(t).cache().clone();
    let by_name =
        PersistentHashMap::<Name, BackwardRule>::cast_ref(cache.backward_rule_name()).clone();
    if let Some(rule) = by_name.find(&decl_name) {
        return Ok(rule.clone());
    }
    let rule = crate::sym::apply::mk_backward_rule_from_decl(
        meta(t),
        decl_name.clone(),
        &lean_types::Option::none(),
    )?;
    let r2 = rule.clone();
    modify(t, move |s| {
        let c = s.cache().clone();
        let m = PersistentHashMap::<Name, BackwardRule>::cast_ref(c.backward_rule_name())
            .clone()
            .insert(decl_name, r2);
        s.with_cache(c.with_backward_rule_name(m.into_obj()))
    });
    Ok(rule)
}

/// `evalSymInternalize`: the next `num` hypotheses (1 by default) internalized.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symInternalize",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymInternalize",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:110"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymInternalize", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_internalize(t: &mut GrindTacticM<'_>, stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let opt = arg(stx, 1);
    let num = if num_args(&opt) == 0 {
        Nat::small(1)
    } else {
        slean_init::core_data::init::meta::defs::syntax_to_nat(&arg(&opt, 0))
    };
    let goal = lift_grind_m(t, move |g| {
        crate::sym::grind::entry_goal_internalize(g, goal, num)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `evalSymInternalizeAll`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symInternalizeAll",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymInternalizeAll",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:117"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymInternalizeAll", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_internalize_all(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let goal = lift_grind_m(t, move |g| {
        crate::sym::grind::entry_goal_internalize_all(g, goal)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `evalSymByContra`: `¬target` introduced (after `exfalso` when the target is not a
/// proposition) and internalized, the goal becoming `False`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symByContra",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymByContra",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:123"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymByContra", boxed, red_arg(x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_by_contra(t: &mut GrindTacticM<'_>, _stx: &Syntax) -> Res<()> {
    ensure_sym(t)?;
    let goal = get_main_goal(t)?;
    let target = meta(t).get_mvar_decl(goal.mvar_id())?.r#type().clone();
    if crate::data::vocab::expr2::is_false(target.clone()) {
        return throw_error(t, m!("`by_contra` failed, target is already `False`"));
    }
    let mvar_id = if crate::meta::infer_type::exports::is_prop(meta(t), target)? {
        goal.mvar_id().clone()
    } else {
        crate::tactic::meta::tactic::apply::exports::exfalso(meta(t), goal.mvar_id().clone())?
    };
    let Some(mvar_id) = crate::grind::util::mvar_id_by_contra_q(meta(t), mvar_id)?
        .get()
        .cloned()
    else {
        return throw_error(t, m!("`by_contra` failed"));
    };
    let r = crate::tactic::meta::tactic::intro::exports::intro1(meta(t), mvar_id)?;
    let goal = goal.with_mvar_id(r.snd().clone());
    let goal = lift_grind_m(t, move |g| {
        crate::sym::grind::entry_goal_internalize_all(g, goal)
    })?;
    replace_main_goal(t, List::cons(goal, List::nil()))
}

/// `defaultDischargerConfig cfg`: one round of E-matching with few instances.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.defaultDischargerConfig"
)]
pub fn default_discharger_config(cfg: Config) -> Config {
    cfg.with_ematch(Nat::small(1))
        .with_gen(Nat::small(1))
        .with_gen_local(Nat::small(1))
        .with_instances(Nat::small(20))
}

/// `mkDefaultDischarger goal`: `grind` on `goal` with `defaultDischargerConfig`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.mkDefaultDischarger", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn mk_default_discharger(g: &mut GrindM<'_>, goal: Goal) -> Res<Obj> {
    let ctx = g.inner().ctx().clone();
    let cfg = default_discharger_config(ctx.config().clone());
    let ctx = ctx.with_config(cfg);
    let mut g2 = g.map_inner(|gl| gl.rebind(&ctx));
    crate::sym::grind::entry_goal_mk_sym_simp_discharger(&mut g2, goal)
}

name! {
    K_SYM_INTRO = "Lean.Parser.Tactic.Grind.symIntro",
    K_SYM_INTROS = "Lean.Parser.Tactic.Grind.symIntros",
    ATOM_FALSE = "token.false",
    ATOM_TRUE = "token.true",
}

/// The `(internalize := b)` option of `intro`/`intros`: `Some(true)` when absent, `None` when the
/// syntax matches no pattern (the matcher compares the kind of the `token.false`/`token.true` node the
/// non-reserved symbol parses to).
fn internalize_option(opt: &Syntax) -> Option<bool> {
    use crate::tactic_meta::grind_elab::runtime::stx_is_of_kind;
    // `matchesNull opt n`
    let null = |n: usize| stx_is_of_kind(opt, NULL_KIND.get()) && num_args(opt) == n;
    if null(0) {
        return Some(true);
    }
    if null(5) {
        let v = arg(opt, 3);
        if stx_is_of_kind(&v, ATOM_FALSE.get()) {
            return Some(false);
        }
        if stx_is_of_kind(&v, ATOM_TRUE.get()) {
            return Some(true);
        }
    }
    None
}

name! {
    NULL_KIND = "null",
}

/// `evalSymIntro`: `intro ((internalize := b))? ids*`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symIntro",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymIntro",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:43"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymIntro",
    boxed
)]
pub fn eval_sym_intro(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(stx, K_SYM_INTRO.get()) {
        if let Some(internalize) = internalize_option(&arg(stx, 1)) {
            let ids: Vec<Syntax> = crate::tactic::syntax::args(&arg(stx, 2))
                .iter()
                .cloned()
                .collect();
            return eval_intro_core(t, internalize, &ids);
        }
    }
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// `evalSymIntros`: `intros ((internalize := b))?`.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symIntros",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymIntros",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:61"
)]
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymIntros", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn eval_sym_intros(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(stx, K_SYM_INTROS.get()) {
        if let Some(internalize) = internalize_option(&arg(stx, 1)) {
            return eval_intros_core(t, internalize);
        }
    }
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

name! {
    K_SYM_APPLY = "Lean.Parser.Tactic.Grind.symApply",
    K_SYM_REFINE = "Lean.Parser.Tactic.Grind.symRefine",
    K_RAW_TERM = "Lean.Parser.Term.rawTerm",
    N_REFINE = "refine",
}

/// `getOrCreateBackwardRuleFromTerm term`: the term's backward rule, cached by its source range.
pub fn get_or_create_backward_rule_from_term(
    t: &mut GrindTacticM<'_>,
    term: Syntax,
) -> Res<BackwardRule> {
    let term = &term;
    use lean_types::init::prelude::PosRawApi;
    let pos_of = |p: lean_types::Option<lean_types::init::prelude::PosRaw>| {
        p.get()
            .map(|p| p.byte_idx().clone())
            .unwrap_or_else(|| Nat::small(0))
    };
    let start = pos_of(slean_init::core_data::init::prelude::syntax_get_pos_q(
        term, false,
    ));
    let end = pos_of(slean_init::core_data::init::prelude::syntax_get_tail_pos_q(
        term, false,
    ));
    let term = term.clone();
    let e = crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        let e = crate::elab::term::term_elab_m::elab_term(
            crate::tactic_meta::grind_elab::runtime::term(t),
            term,
            lean_types::Option::none(),
            true,
            true,
        )?;
        // `postpone := .no`
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            crate::tactic_meta::grind_elab::runtime::term(t),
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            false,
        )?;
        Ok(meta(t).instantiate_mvars(e))
    })?;
    let rule = crate::sym::apply::mk_backward_rule_from_expr(
        meta(t),
        e,
        List::nil(),
        &lean_types::Option::none(),
    )?;
    Ok(rule)
}

/// `evalSymApply`: `apply term`, a declaration's rule cached by name, any other term's by range.
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symApply",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymApply",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:91"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymApply",
    boxed
)]
pub fn eval_sym_apply(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    let stx = &stx;
    use lean_types::lean::meta::sym::grind::ApplyResultView;
    ensure_sym(t)?;
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(stx, K_SYM_APPLY.get())
        || num_args(stx) != 2
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let term = arg(stx, 1);
    let goal = get_main_goal(t)?;
    let mvar_id = goal.mvar_id().clone();
    crate::tactic_meta::grind_elab::runtime::with_mvar_context(t, &mvar_id, move |t| {
        let rule = if is_ident(&term) {
            let term2 = term.clone();
            crate::tactic_meta::grind_elab::basic::try_catch_restore(
                t,
                |t| {
                    // Lean v4.38 (`Grind/Sym.lean`): respect local shadowing via `Term.resolveId?`.
                    let resolved = crate::elab::term::term_elab_m::resolve_id_q(
                        crate::tactic_meta::grind_elab::runtime::term(t),
                        term.clone(),
                        lean_obj::LString::new("term"),
                        true,
                    )?;
                    let Some(expr) = resolved.get() else {
                        return throw_error(t, m!("not resolved"));
                    };
                    let lean_types::lean::expr::ExprView::Const { decl_name, .. } = expr.view()
                    else {
                        return throw_error(t, m!("not a constant"));
                    };
                    get_or_create_backward_rule(t, decl_name.clone())
                },
                move |t, _| get_or_create_backward_rule_from_term(t, term2),
            )?
        } else {
            get_or_create_backward_rule_from_term(t, term.clone())?
        };
        let r = lift_sym_m(t, move |s| {
            crate::sym::grind::entry_goal_apply(s, goal, rule)
        })?;
        match r.view() {
            ApplyResultView::Goals { subgoals } => replace_main_goal(t, subgoals.clone()),
            ApplyResultView::Failed => throw_error(t, m!("`apply` failed, rule is not applicable")),
            _ => unreachable!("an ApplyResult"),
        }
    })
}

/// `Lean.Elab.Tactic.Grind.refineRawTerm` (`Lean/Elab/Tactic/Grind/RawRefine.lean`):
/// `refine raw⟦ … ⟧` in `sym =>` mode, sharing preprocessed local contexts across holes.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.refineRawTerm", boxed)]
pub fn refine_raw_term(t: &mut GrindTacticM<'_>, e: &Syntax) -> Res<()> {
    let goal = get_main_goal(t)?;
    let (val, pos, check) =
        crate::elab::raw_term::raw_stx_parts(crate::tactic_meta::grind_elab::runtime::term(t), e)?;
    let transparency = meta(t).transparency();
    let mvar_id = goal.mvar_id().clone();
    let mvar_id_c = mvar_id.clone();
    let r = lift_sym_m(t, move |s| {
        let mvar_decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id_c)?;
        let lctx = mvar_decl.lctx().clone();
        let linst = mvar_decl.local_instances().clone();
        let s_ctx = s.ctx().clone();
        let mut sym_st = s.state_ref().get();
        let res = s.inner_mut().with_transparency(transparency, |m| {
            m.with_local_context(lctx, linst, |m| {
                let mut prep = |mm: &mut lean_types::monad::MetaM<'_>,
                                expr: lean_types::lean::expr::Expr| {
                    use lean_obj::monad::MonadHandle as _;
                    let st_in = sym_st.clone();
                    let (out, st_out) =
                        lean_obj::monad::Layer::run(&s_ctx, st_in, mm.reborrow(), |sym_m| {
                            crate::sym::util::preprocess_expr(&mut sym_m.reborrow(), expr)
                        });
                    sym_st = st_out;
                    out
                };
                crate::elab::raw_term::parser::parse(m, &val, pos, true, &mut prep, check)
            })
        });
        s.state().set(sym_st);
        res
    })?;
    crate::elab::raw_term::run_tac_holes(
        crate::tactic_meta::grind_elab::runtime::term(t),
        &r.tac_holes,
    )?;
    let expr_ty = crate::meta::imports::infer_type(meta(t), r.expr.clone())?;
    let goal_ty = crate::meta::imports::mvar_id_get_decl(meta(t), mvar_id.clone())?
        .r#type()
        .clone();
    if !crate::meta::imports::is_expr_def_eq(meta(t), expr_ty.clone(), goal_ty.clone())? {
        return throw_error(
            t,
            m!(
                "type mismatch: the raw term has type",
                crate::core::rt::message::indent_expr(&expr_ty),
                "\nbut the goal is",
                crate::core::rt::message::indent_expr(&goal_ty)
            ),
        );
    }
    crate::tactic::calls::assign(meta(t), &mvar_id, r.expr);
    let new_goals: Vec<Goal> = r
        .holes
        .into_iter()
        .map(|h| goal.clone().with_mvar_id(h))
        .collect();
    replace_main_goal(t, List::from_vec(new_goals))
}

/// `evalSymRefine`: `refine e` in `sym =>` mode (fast-paths `raw⟦ … ⟧` via `refine_raw_term`).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symRefine",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymRefine",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:108"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymRefine",
    boxed
)]
pub fn eval_sym_refine(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    ensure_sym(t)?;
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_SYM_REFINE.get())
        || num_args(&stx) != 2
    {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let e = arg(&stx, 1);
    if crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&e, K_RAW_TERM.get()) {
        return refine_raw_term(t, &e);
    }
    let goal = get_main_goal(t)?;
    let mvar_id = goal.mvar_id().clone();
    let mvar_ids = crate::tactic::elab::tactic::basic::run(
        crate::tactic_meta::grind_elab::runtime::term(t),
        &mvar_id,
        move |tac| {
            crate::tactic::elab::tactic::elab_term::refine_core(tac, &e, N_REFINE.get(), false)
        },
    )?;
    let goals = lift_sym_m(t, move |s| {
        let mut out = Vec::new();
        for mid in mvar_ids.iter() {
            let pm = crate::sym::util::preprocess_mvar(s, mid.clone())?;
            out.push(goal.clone().with_mvar_id(pm));
        }
        Ok(List::from_vec(out))
    })?;
    replace_main_goal(t, goals)
}

/// `resolveExtraTheorems ids?`: the extra `simp` theorems, local hypotheses first by user name,
/// then global declarations.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.resolveExtraTheorems",
    boxed
)]
pub fn resolve_extra_theorems(
    t: &mut GrindTacticM<'_>,
    ids: &lean_types::Option<lean_obj::LArray<lean_types::init::prelude::TSyntax>>,
) -> Res<
    lean_types::Prod<
        lean_obj::LArray<lean_types::lean::elab::tactic::grind::basic::ExtraTheorem>,
        lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
    >,
> {
    use crate::meta::basic::LocalDeclExt;
    use lean_types::lean::elab::tactic::grind::basic::{ExtraTheorem, ExtraTheoremApi};
    let Some(ids) = ids.get().cloned() else {
        return Ok(lean_types::Prod::new(
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
        ));
    };
    let mut extras = Vec::new();
    let mut thms = Vec::new();
    let lctx = meta(t).lctx().clone();
    for id in ids.iter() {
        let raw = Syntax::from_obj(id.clone().into_obj());
        match crate::data::vocab::local_context::find_from_user_name_q(&lctx, &get_id(&raw)).get() {
            Some(decl) => {
                extras.push(ExtraTheorem::fvar(decl.fvar_id().clone()));
                let e = lean_types::lean::expr::Expr::fvar(decl.fvar_id().clone());
                thms.push(crate::sym::simp::theorems::entry_mk_theorem_from_expr(
                    meta(t),
                    e,
                )?);
            }
            None => {
                let decl_name =
                    crate::meta::reserved_name_action::realize_global_const_no_overload(
                        crate::tactic_meta::grind_elab::runtime::core(t),
                        raw.clone(),
                    )?;
                crate::tactic_meta::grind_elab::param::check_deprecated_at_unless_defn(
                    meta(t),
                    &raw,
                    &decl_name,
                )?;
                extras.push(ExtraTheorem::r#const(decl_name.clone()));
                let more =
                    crate::sym::simp::theorems::entry_mk_theorems_from_decl(meta(t), decl_name)?;
                thms.extend(more.iter().cloned());
            }
        }
    }
    Ok(lean_types::Prod::new(
        lean_obj::LArray::from_vec(extras),
        lean_obj::LArray::from_vec(thms),
    ))
}

lean_obj::import! {
    /// `trivialSimproc` as a closure (its export below).
    pap fn trivial_simproc_pap() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_Grind_Sym_0__Lean_Elab_Tactic_Grind_trivialSimproc___boxed" / 11;
    /// `dischargeNone` as a closure.
    pap fn discharge_none_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
}

/// `trivialSimproc`: `fun _ => return .rfl`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.trivialSimproc",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn trivial_simproc(
    _d: &mut lean_types::monad::SimpM<'_>,
    _e: &lean_types::lean::expr::Expr,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi};
    Ok(SResult::rfl(false, false))
}

/// `elabOptSimproc stx?`: `trivialSimproc` without one.
pub fn elab_opt_simproc(t: &mut GrindTacticM<'_>, stx: Option<Syntax>) -> Res<Obj> {
    match stx {
        None => Ok(trivial_simproc_pap().into_obj()),
        Some(stx) => crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_simproc(t, stx),
    }
}

/// `elabOptDischarger stx?`: `dischargeNone` without one.
pub fn elab_opt_discharger(t: &mut GrindTacticM<'_>, stx: Option<Syntax>) -> Res<Obj> {
    match stx {
        None => Ok(discharge_none_pap().into_obj()),
        Some(stx) => crate::tactic_meta::grind_elab::simproc_dsl::elab_sym_discharger(t, stx),
    }
}

/// `addExtraTheorems post extraThms d`: `post` followed by rewriting with the extra theorems.
pub fn add_extra_theorems(
    _t: &mut GrindTacticM<'_>,
    post: Obj,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
    d: Obj,
) -> Res<Obj> {
    use crate::tactic_meta::grind_elab::simproc_dsl_builtin as b;
    if extra_thms.is_empty() {
        return Ok(post);
    }
    let mut thms = lean_types::lean::meta::sym::simp::theorems::Theorems::from_obj(
        crate::lean_globals::lean::meta::sym::simp::theorems::INST_INHABITED_THEOREMS
            .get()
            .clone()
            .into_obj(),
    );
    for thm in extra_thms.iter() {
        thms = crate::sym::simp::theorems::theorems_insert(thms, thm.clone());
    }
    Ok(b::simproc_and_then(
        post,
        b::theorems_rewrite_pap(thms.into_obj(), d).into_obj(),
    ))
}

/// `mkSimpDefaultMethods extraThms d`: the default variant's methods (control flow and arrow
/// telescopes before, ground evaluation and the `Sym.simp` set after, then the extra theorems).
pub fn mk_simp_default_methods(
    t: &mut GrindTacticM<'_>,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
    d: Obj,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Methods> {
    use crate::tactic_meta::grind_elab::simproc_dsl_builtin as b;
    use lean_types::lean::meta::sym::simp::eval_ground::{EvalStepConfig, EvalStepConfigApi};
    use lean_types::lean::meta::sym::simp::simp_m::{Methods, MethodsApi};
    let thms = crate::sym::simp::attr::get_sym_simp_theorems(
        crate::tactic_meta::grind_elab::runtime::core(t),
    )?;
    // `simpControl >> simpArrowTelescope` (its `simpBody := simp`).
    let pre = b::simproc_and_then(
        b::simp_control_pap().into_obj(),
        b::simp_arrow_telescope_pap(b::simp_pap().into_obj()).into_obj(),
    );
    // `evalGround`'s default `{}` configuration.
    let config = EvalStepConfig::mk(lean_obj::Nat::small(255), lean_obj::Nat::small(65536), true);
    let post0 = b::simproc_and_then(
        b::eval_ground_pap(config.into_obj()).into_obj(),
        b::theorems_rewrite_pap(thms.into_obj(), d.clone()).into_obj(),
    );
    let post = add_extra_theorems(t, post0, extra_thms, d)?;
    Ok(Methods::mk(pre, post))
}

/// `elabSimpVariant variantName extraThms`: the variant's methods and configuration (the
/// default variant's for the anonymous name).
pub fn elab_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
) -> Res<(
    lean_types::lean::meta::sym::simp::simp_m::Methods,
    lean_types::lean::meta::sym::simp::simp_m::Config,
)> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::sym::simp::simp_m::{Config, ConfigApi, Methods, MethodsApi};
    use lean_types::lean::meta::sym::simp::variant::SymSimpVariantApi;
    if matches!(
        variant_name.view(),
        lean_types::init::prelude::NameView::Anonymous
    ) {
        let goal = get_main_goal(t)?;
        let d = lift_grind_m(t, move |g| mk_default_discharger(g, goal))?;
        let methods = mk_simp_default_methods(t, extra_thms, d)?;
        return Ok((
            methods,
            Config::mk(lean_obj::Nat::small(100_000), lean_obj::Nat::small(2)),
        ));
    }
    let env = crate::tactic_meta::grind_elab::runtime::core(t).env();
    let Some(v) = crate::sym::simp::variant::get_sym_simp_variant_q(env, &variant_name)
        .get()
        .cloned()
    else {
        return throw_error(
            t,
            m!(
                "unknown Sym.simp variant `",
                crate::core::rt::message::of_name(&variant_name),
                "`"
            ),
        );
    };
    let pre = elab_opt_simproc(t, v.pre_q().get().cloned())?;
    let post0 = elab_opt_simproc(t, v.post_q().get().cloned())?;
    let d_opt = v.discharger_q().get().cloned();
    let d = elab_opt_discharger(t, d_opt)?;
    let post = add_extra_theorems(t, post0, extra_thms, d)?;
    Ok((Methods::mk(pre, post), v.config().clone()))
}

/// The export of `elabOptSimproc`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.elabOptSimproc",
    boxed
)]
pub fn entry_elab_opt_simproc(
    t: &mut GrindTacticM<'_>,
    stx: lean_types::Option<Syntax>,
) -> Res<Obj> {
    elab_opt_simproc(t, stx.get().cloned())
}

/// The export of `elabOptDischarger`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.elabOptDischarger",
    boxed
)]
pub fn entry_elab_opt_discharger(
    t: &mut GrindTacticM<'_>,
    stx: lean_types::Option<Syntax>,
) -> Res<Obj> {
    elab_opt_discharger(t, stx.get().cloned())
}

/// The export of `addExtraTheorems`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.addExtraTheorems",
    boxed
)]
pub fn entry_add_extra_theorems(
    t: &mut GrindTacticM<'_>,
    post: Obj,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
    d: Obj,
) -> Res<Obj> {
    add_extra_theorems(t, post, extra_thms, d)
}

/// The export of `mkSimpDefaultMethods`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.mkSimpDefaultMethods",
    boxed
)]
pub fn entry_mk_simp_default_methods(
    t: &mut GrindTacticM<'_>,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
    d: Obj,
) -> Res<lean_types::lean::meta::sym::simp::simp_m::Methods> {
    mk_simp_default_methods(t, extra_thms, d)
}

/// The export of `elabSimpVariant`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.elabSimpVariant",
    boxed
)]
pub fn entry_elab_simp_variant(
    t: &mut GrindTacticM<'_>,
    variant_name: Name,
    extra_thms: &lean_obj::LArray<lean_types::lean::meta::sym::simp::theorems::Theorem>,
) -> Res<
    lean_types::Prod<
        lean_types::lean::meta::sym::simp::simp_m::Methods,
        lean_types::lean::meta::sym::simp::simp_m::Config,
    >,
> {
    let (m, c) = elab_simp_variant(t, variant_name, extra_thms)?;
    Ok(lean_types::Prod::new(m, c))
}

lean_obj::import! {
    /// `Sym.Simp.simp e` as a `SimpM` closure.
    pap fn simp_pap(e: Obj) -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_simp___boxed" / 11;
}

crate::name! {
    K_SYM_SIMP = "Lean.Parser.Tactic.Grind.symSimp",
}

/// `goal.withContext x` at `GrindM`: `x` in the goal's local context and instances.
fn grind_with_mvar_context<R>(
    g: &mut lean_types::monad::GrindM<'_>,
    mvar_id: &lean_types::lean::expr::MVarId,
    x: impl FnOnce(&mut lean_types::monad::GrindM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let d = g
        .inner_mut()
        .inner_mut()
        .inner_mut()
        .get_mvar_decl(mvar_id)?;
    let ctx = crate::core::rt::core_m::copy_of(g.inner().inner().inner().ctx())
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    let mut g2 = g.map_inner(|l| l.map_inner(|s| s.map_inner(|meta| meta.rebind(&ctx))));
    x(&mut g2)
}

/// `evalSymSimp`: `simp variant? [extras,*]?` in `sym =>` mode, the main goal simplified by the
/// variant (its simp state cached per variant and extra theorems).
#[lean_obj::builtin_grind_tactic(
    "Lean.Parser.Tactic.Grind.symSimp",
    decl = "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymSimp",
    lean_src = "Lean/Elab/Tactic/Grind/Sym.lean:214"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Sym.0.Lean.Elab.Tactic.Grind.evalSymSimp",
    boxed
)]
pub fn eval_sym_simp(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::elab::tactic::grind::basic::{
        CacheApi, SimpCacheKey, SimpCacheKeyApi, StateApi,
    };
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    use lean_types::lean::meta::sym::simp::simp_m::{State as SimpState, StateApi as SimpStateApi};
    use lean_types::lean::meta::tactic::grind::types::GoalApi;
    crate::tactic_meta::grind_elab::basic::with_main_context(t, move |t| {
        ensure_sym(t)?;
        if &crate::tactic_meta::grind_elab::runtime::stx_kind(&stx) != K_SYM_SIMP.get() {
            return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
        }
        // `$[$variantId?]?`
        let variant_opt = arg(&stx, 1);
        let variant_name = if crate::tactic_meta::grind_elab::runtime::stx_is_none(&variant_opt) {
            Name::anonymous()
        } else {
            crate::tactic::syntax::get_id(&arg(&variant_opt, 0))
        };
        // `$[[ $[$extraIds],* ]]?`
        let extra_opt = arg(&stx, 2);
        let extra_ids: lean_types::Option<lean_obj::LArray<lean_types::init::prelude::TSyntax>> =
            if crate::tactic_meta::grind_elab::runtime::stx_is_none(&extra_opt) {
                lean_types::Option::none()
            } else {
                let ids: Vec<lean_types::init::prelude::TSyntax> =
                    crate::tactic::syntax::args(&arg(&extra_opt, 1))
                        .iter()
                        .step_by(2)
                        .map(|s| lean_types::init::prelude::TSyntax::from_obj(s.clone().into_obj()))
                        .collect();
                lean_types::Option::some(lean_obj::LArray::from_vec(ids))
            };
        let r = resolve_extra_theorems(t, &extra_ids)?;
        let (extras, thms) = (r.fst().clone(), r.snd().clone());
        let cache_key = SimpCacheKey::mk(variant_name.clone(), extras);
        let cache = get(t).cache().clone();
        let cached = {
            use slean_rt::containers::HashMapExt;
            cache.simp_state().get(&cache_key).cloned()
        };
        let simp_state = match cached {
            Some(s) => s,
            None => {
                let phm = || {
                    lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty().into_obj()
                };
                SimpState::mk(Nat::small(0), phm(), phm(), phm())
            }
        };
        let (methods, config) = elab_simp_variant(t, variant_name, &thms)?;
        let goal = get_main_goal(t)?;
        let mvar_id = goal.mvar_id().clone();
        let (mv, ms) = (mvar_id.clone(), methods.clone());
        let res: lean_types::Prod<lean_types::lean::meta::sym::simp::simp_m::Result, SimpState> =
            ::lean_obj::retype(lift_grind_m(t, move |g| {
                let mv2 = mv.clone();
                grind_with_mvar_context(g, &mv, move |g| {
                    let target = crate::tactic::meta::tactic::util::exports::get_type(
                        g.inner_mut().inner_mut().inner_mut(),
                        mv2,
                    )?;
                    crate::sym::simp::simp_m::entry_simp_m_run(
                        g.inner_mut().inner_mut(),
                        simp_pap(target.into_obj()).into_obj(),
                        ms,
                        config,
                        simp_state,
                    )
                })
            })?);
        let (simp_result, simp_state) = (res.fst().clone(), res.snd().clone());
        let key = cache_key.clone();
        // In place: the cache (field 3) and its `Std.HashMap` (field 2) taken out of the state.
        modify(t, move |s| {
            use crate::core::rt::fields::modify_field_as;
            use slean_rt::containers::HashMapExt;
            modify_field_as(
                s,
                3,
                |s| s.cache(),
                |c| modify_field_as(c, 1, |c| c.simp_state(), |m| m.insert(key, simp_state)),
            )
        });
        let mv = mvar_id.clone();
        let gr = lift_grind_m(t, move |g| {
            crate::sym::simp::goal::entry_result_to_simp_goal_result(
                g.inner_mut().inner_mut(),
                simp_result,
                mv,
            )
        })?;
        match gr.view() {
            SimpGoalResultView::Closed => replace_main_goal(t, List::nil()),
            SimpGoalResultView::Goal { mvar_id } => replace_main_goal(
                t,
                List::cons(goal.with_mvar_id(mvar_id.clone()), List::nil()),
            ),
            SimpGoalResultView::NoProgress => throw_error(t, m!("`Sym.simp` made no progress")),
            _ => unreachable!("a SimpGoalResult"),
        }
    })
}
