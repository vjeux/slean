//! `Lean.Elab.Tactic.VCGen.Driver` (`Lean/Elab/Tactic/VCGen/Driver.lean`): the worklist driver of
//! `vcgen`: `solve` over a queue of pending goals, VCs emitted for the goals it cannot decompose.
//!
//! Stays compiled: `elabInvariant` (it runs the alternative through `Lean.Elab.runTactic` with
//! default term contexts) and `run` (sets up `VCGenM`'s state from `GrindM`).

use super::entails::elim_top_pre;
use super::handles::{grind_v, meta_v, sym_v};
use super::util::cleanup_vc;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use lean_types::lean::elab::tactic::vc_gen::context::{Scope, StateApi};
use lean_types::lean::elab::tactic::vc_gen::solve::{SolveResultView, StopReason, StopReasonView};
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi, GoalStateApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;

/// `processHypotheses goal` (`Lean.Elab.Tactic.VCGen.Util`, compiled).
fn process_hypotheses(v: &mut VCGenM<'_>, goal: Goal) -> MetaResult<Goal> {
    super::util::process_hypotheses(v, goal)
}

/// `simpVC goal`: the target of a verification condition simplified with `Context.simpMethods`.
fn simp_vc(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi as _;
    use lean_types::lean::meta::sym::simp::goal::{SimpGoalResult, SimpGoalResultApi as _};
    super::handles::with_mvar_context_v(v, goal, |v| {
        let Some(methods) = v.ctx().simp_methods().get().cloned() else {
            return Ok(SimpGoalResult::no_progress());
        };
        let target = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal)?;
        let r =
            super::context::run_simp(v, &methods, |d| crate::sym::simp::simp_m::simp(d, target))?;
        crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &r, goal)
    })
}

/// `emitVC goal reason`: the goal, once it cannot be decomposed further, recorded as a VC. `simp`
/// rewrites the VC only when `reason` says that nothing is left to decompose, so a VC that `until`,
/// a missing spec or the step limit leaves behind keeps its program as written.
pub fn emit_vc(v: &mut VCGenM<'_>, goal: &Goal, reason: &StopReason) -> MetaResult<()> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    let mvar = elim_top_pre(v, goal.mvar_id())?;
    let mut goal = goal.clone().with_mvar_id(mvar);
    if matches!(
        reason.view(),
        StopReasonView::NoEntailment { .. } | StopReasonView::NoProgress { .. }
    ) {
        // An invariant from an `invariants` alternative is assigned while the target is built, as
        // in `?inv pref suff (a, b)`. Instantiating it lets `simp` reduce the body of the
        // invariant.
        let target = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal.mvar_id())?;
        let target2 =
            crate::sym::instantiate_mvars_s::instantiate_mvars_s(sym_v(v), target.clone())?;
        if !crate::sym::expr_ptr::is_same_expr(&target, &target2) {
            let mv = super::util::replace_target_def_eq_fast(meta_v(v), goal.mvar_id(), &target2)?;
            goal = goal.with_mvar_id(mv);
        }
        let r = simp_vc(v, goal.mvar_id())?;
        match r.view() {
            SimpGoalResultView::Closed => return Ok(()),
            SimpGoalResultView::Goal { mvar_id } => goal = goal.with_mvar_id(mvar_id.clone()),
            _ => {}
        }
    }
    let goal = process_hypotheses(v, goal)?;
    if goal.to_goal_state().inconsistent() {
        return Ok(());
    }
    let Some(mvar_id) = cleanup_vc(v, goal.mvar_id())? else {
        return Ok(());
    };
    calls::set_kind(meta_v(v), &mvar_id, MetavarKind::SyntheticOpaque);
    let g = goal.with_mvar_id(mvar_id);
    v.state().update(|s| {
        let vcs = s.vcs().clone().push(g);
        s.with_vcs(vcs)
    });
    Ok(())
}

/// `handleInvariantSubgoals subgoals`: the invariant subgoals registered in `State.invariants`
/// (1-based stable index) and elaborated from their matching user alternative when there is one;
/// the other subgoals are returned for `work` to enqueue.
pub fn handle_invariant_subgoals(
    v: &mut VCGenM<'_>,
    subgoals: &[MVarId],
) -> MetaResult<Vec<MVarId>> {
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi;
    use slean_rt::containers::hash_set::HashSetExt;
    let env = crate::meta::basic::MetaOps::env(meta_v(v));
    let mut others = Vec::new();
    for sg in subgoals {
        let ty = crate::tactic::meta::tactic::util::get_type(meta_v(v), sg)?;
        if crate::tactic_do::do_::attr::is_spec_invariant_type(&env, &ty) {
            let n = v.state().invariants().len() + 1;
            v.state().update(|s| {
                let invs = s.invariants().clone().push(sg.clone());
                s.with_invariants(invs)
            });
            let alts = v.ctx().invariant_alts().clone();
            let handled = elab_invariant(sym_v(v), &alts, &lean_obj::Nat::small(n), sg)?;
            if handled {
                v.state().update(|s| {
                    let set = s
                        .inline_handled_invariants()
                        .clone()
                        .insert(lean_obj::Nat::small(n));
                    s.with_inline_handled_invariants(set)
                });
            } else {
                calls::set_kind(meta_v(v), sg, MetavarKind::SyntheticOpaque);
            }
        } else {
            others.push(sg.clone());
        }
    }
    Ok(others)
}

/// `work scope goal`: `solve` run over the worklist starting at `goal`.
pub fn work(v: &mut VCGenM<'_>, scope: &Scope, goal: &Goal) -> MetaResult<()> {
    let mvar_id = crate::sym::util::preprocess_mvar(sym_v(v), goal.mvar_id().clone())?;
    let mut worklist: Vec<(Goal, Scope)> =
        vec![(goal.clone().with_mvar_id(mvar_id), scope.clone())];
    while let Some((g, s)) = worklist.pop() {
        if crate::tactic::meta::tactic::util::is_assigned(meta_v(v), g.mvar_id()) {
            continue;
        }
        let pending = {
            use slean_rt::containers::hash_map::HashMapExt as _;
            v.with_state(|st| st.pending_join_points().get(g.mvar_id()).cloned())
        };
        if let Some(entry) = pending {
            use lean_types::ProdApi as _;
            use slean_rt::containers::hash_map::HashMapExt as _;
            let key = g.mvar_id().clone();
            v.state().update(|st| {
                let p = st.pending_join_points().clone().erase(&key);
                st.with_pending_join_points(p)
            });
            let jumps: Vec<_> = entry.snd().iter().cloned().collect();
            super::join_point::finalize_join_point(v, entry.fst(), &jumps)?;
        }
        let g = process_hypotheses(v, g)?;
        if g.to_goal_state().inconsistent() {
            continue;
        }
        let r = crate::tactic_do::vc_gen::solve::exports::solve(v, s, g.mvar_id().clone())?;
        match r.view() {
            SolveResultView::Stop { reason } => emit_vc(v, &g, reason)?,
            SolveResultView::Goals { scope, subgoals } => {
                // Handle invariant subgoals eagerly, so that VC subgoals popped from the worklist
                // later see the invariant metavariable already assigned.
                let subgoals: Vec<MVarId> = subgoals.iter().cloned().collect();
                let others = handle_invariant_subgoals(v, &subgoals)?;
                let scope = scope.clone();
                for mv in others.iter().rev() {
                    worklist.push((g.clone().with_mvar_id(mv.clone()), scope.clone()));
                }
            }
            _ => unreachable!(),
        }
    }
    let _ = grind_v;
    Ok(())
}

/// `run goal ctx scope stepLimit? frameDB`: the verification conditions of a goal `pre ⊑ wp e post
/// eposts s⃗`, decomposed by the registered `@[spec]` theorems (invariants tagged `inv1, …`, VCs
/// `vc1…, …`), with the `frames` alternatives that matched nothing.
pub fn run(
    g: &mut lean_types::monad::GrindM<'_>,
    goal: &Goal,
    ctx: &lean_types::lean::elab::tactic::vc_gen::context::Context,
    scope: &Scope,
    step_limit_q: Option<&lean_obj::Nat>,
    frame_db: &lean_types::lean::elab::tactic::vc_gen::context::FrameDB,
) -> MetaResult<lean_types::lean::elab::tactic::vc_gen::driver::Result> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::elab::tactic::r#do::vc_gen::basic::{Fuel, FuelApi};
    use lean_types::lean::elab::tactic::vc_gen::context::{
        FrameDBApi, FrameEntryApi, State as VState,
    };
    use lean_types::lean::elab::tactic::vc_gen::driver::{
        Result as DriverResult, ResultApi as DriverResultApi,
    };
    use lean_types::lean::meta::sym::sym_m::{
        ConfigApi as SymConfigApi, ContextApi as SymContextApi,
    };
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt;
    let fuel = match step_limit_q {
        Some(n) => Fuel::limited(n.clone()),
        None => Fuel::unlimited(),
    };
    // `{}` maps: the empty map's layout does not depend on its key type.
    let empty_map = || {
        let m: HashMap<lean_types::init::prelude::Name, lean_obj::Obj> = HashMap::empty();
        lean_obj::Value::into_obj(m)
    };
    let init = VState::mk(
        lean_obj::Value::from_obj(empty_map()),
        lean_obj::Value::from_obj(empty_map()),
        lean_obj::Value::from_obj(empty_map()),
        lean_obj::Value::from_obj(empty_map()),
        lean_obj::Value::from_obj(empty_map()),
        frame_db.clone(),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        super::context::sym_simp_state_empty(),
        fuel,
        lean_obj::Value::from_obj(empty_map()),
        lean_obj::Value::from_obj(empty_map()),
    );
    // `Sym.withoutFoldProjsCheck`
    let sctx = g.inner().inner().ctx().clone();
    let sctx = sctx
        .clone()
        .with_config(sctx.config().clone().with_enforce_fold_projs(false));
    let (r, state) = {
        let mut g2 = g.map_inner(|gl| gl.map_inner(|s| s.rebind(&sctx)));
        lean_obj::monad::Layer::run(ctx, init, g2.reborrow(), |v| {
            let mut v2 = v.reborrow();
            work(&mut v2, scope, goal)
        })
    };
    r?;
    let m = g.inner_mut().inner_mut().inner_mut();
    for (idx, mv) in state.invariants().iter().enumerate() {
        let n = lean_types::init::prelude::Name::str(
            lean_types::init::prelude::Name::anonymous(),
            lean_obj::LString::new(&format!("inv{}", idx + 1)),
        );
        crate::tactic::meta::tactic::util::set_tag(m, mv, n);
    }
    for (idx, vc) in state.vcs().iter().enumerate() {
        let id = vc.mvar_id().clone();
        let t = crate::tactic::meta::tactic::util::get_tag(m, &id)?;
        let n = slean_init::core_data::init::prelude::name_append(
            lean_types::init::prelude::Name::str(
                lean_types::init::prelude::Name::anonymous(),
                lean_obj::LString::new(&format!("vc{}", idx + 1)),
            ),
            slean_init::core_data::init::prelude::name_erase_macro_scopes(&t),
        );
        crate::tactic::meta::tactic::util::set_tag(m, &id, n);
    }
    let vcs: Vec<Goal> = state
        .vcs()
        .iter()
        .filter(|vc| !crate::tactic::meta::tactic::util::is_assigned(m, vc.mvar_id()))
        .cloned()
        .collect();
    let unmatched: Vec<lean_types::init::prelude::Syntax> = state
        .frame_db()
        .entries()
        .iter()
        .filter(|e| !e.retired())
        .map(|e| e.frame_stx().clone())
        .collect();
    Ok(DriverResult::mk(
        state.invariants().clone(),
        lean_obj::LArray::from_vec(vcs),
        state.inline_handled_invariants().clone(),
        lean_obj::LArray::from_vec(unmatched),
    ))
}

crate::tactic_do_name! {
    INVARIANT_DOT_ALT = "Lean.Parser.Tactic.invariantDotAlt",
    INVARIANT_CASE_ALT = "Lean.Parser.Tactic.invariantCaseAlt",
    CASE_ARG = "Lean.Parser.Tactic.caseArg",
    CDOT_TK = "Lean.cdotTk",
    TACTIC_PAREN = "Lean.Parser.Tactic.paren",
    TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    NULL_KIND = "null",
    RENAME_I = "Lean.Parser.Tactic.renameI",
    TACTIC_EXACT = "Lean.Parser.Tactic.exact",
}

/// `elabInvariant invariantAlts n mv`: the user's invariant alternative number `n` elaborated
/// inline (`exact $rhs` for the bullet form, `(rename_i $args*; exact $rhs)` for the labelled
/// form), discharging `mv` when it gets assigned; whether it did. Any failure is `false`.
pub fn elab_invariant(
    s: &mut lean_types::monad::SymM<'_>,
    invariant_alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
        lean_obj::Nat,
        lean_types::init::prelude::Syntax,
    >,
    n: &lean_obj::Nat,
    mv: &MVarId,
) -> MetaResult<bool> {
    use lean_types::init::prelude::Syntax;
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use slean_rt::containers::hash_map::HashMapExt;
    let r = (|| -> MetaResult<bool> {
        let Some(alt) = invariant_alts.get(n).cloned() else {
            return Ok(false);
        };
        let atom = |info: &lean_types::init::prelude::SourceInfo, v: &str| {
            Syntax::atom(info.clone(), lean_obj::LString::new(v))
        };
        let core_ctx = s.inner().inner().ctx().clone();
        let tac = if slean_init::core_data::init::prelude::syntax_is_of_kind(
            alt.clone(),
            INVARIANT_DOT_ALT.get(),
        ) {
            let tk = slean_init::core_data::init::prelude::syntax_get_arg(
                &alt,
                &lean_obj::Nat::small(0),
            );
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(tk, CDOT_TK.get()) {
                return Ok(false);
            }
            let rhs = slean_init::core_data::init::prelude::syntax_get_arg(
                &alt,
                &lean_obj::Nat::small(1),
            );
            let info =
                slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
            slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                TACTIC_EXACT.get().clone(),
                atom(&info, "exact"),
                rhs,
            )
        } else if slean_init::core_data::init::prelude::syntax_is_of_kind(
            alt.clone(),
            INVARIANT_CASE_ALT.get(),
        ) {
            let case_arg = slean_init::core_data::init::prelude::syntax_get_arg(
                &alt,
                &lean_obj::Nat::small(1),
            );
            if !slean_init::core_data::init::prelude::syntax_is_of_kind(
                case_arg.clone(),
                CASE_ARG.get(),
            ) {
                return Ok(false);
            }
            let args = slean_init::core_data::init::prelude::syntax_get_args(
                &slean_init::core_data::init::prelude::syntax_get_arg(
                    &case_arg,
                    &lean_obj::Nat::small(1),
                ),
            );
            let rhs = slean_init::core_data::init::prelude::syntax_get_arg(
                &alt,
                &lean_obj::Nat::small(3),
            );
            let info =
                slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
            let rename = slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                RENAME_I.get().clone(),
                atom(&info, "rename_i"),
                Syntax::node(info.clone(), NULL_KIND.get().clone(), args),
            );
            let exact = slean_init::core_data::init::prelude::syntax_node2(
                info.clone(),
                TACTIC_EXACT.get().clone(),
                atom(&info, "exact"),
                rhs,
            );
            let seq = slean_init::core_data::init::prelude::syntax_node3(
                info.clone(),
                NULL_KIND.get().clone(),
                rename,
                atom(&info, ";"),
                exact,
            );
            let seq = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                TACTIC_SEQ1_INDENTED.get().clone(),
                seq,
            );
            let seq = slean_init::core_data::init::prelude::syntax_node1(
                info.clone(),
                TACTIC_SEQ.get().clone(),
                seq,
            );
            slean_init::core_data::init::prelude::syntax_node3(
                info.clone(),
                TACTIC_PAREN.get().clone(),
                atom(&info, "("),
                seq,
                atom(&info, ")"),
            )
        } else {
            return Ok(false);
        };
        // `withRef alt <| discard <| Meta.withDefault <| runTactic mv tac {} {}`
        let new_ref = slean_init::core_data::init::prelude::replace_ref(&alt, core_ctx.r#ref());
        let core_ctx2 = core_ctx.with_ref(new_ref);
        let mctx = s.inner().ctx().clone();
        let cfg = crate::meta::basic_state::exports::config_with_key_set_transparency(
            lean_types::init::meta_types::TransparencyMode::Default,
            mctx.keyed_config().clone(),
        );
        let mctx2 = mctx.with_keyed_config(cfg);
        {
            let mut m2 = s.inner_mut().map_inner(|core| core.rebind(&core_ctx2));
            let mut m3 = m2.rebind(&mctx2);
            crate::tactic_meta::elab::tactic::meta::exports::run_tactic(
                &mut m3,
                mv.clone(),
                tac,
                crate::elab::term::term_elab_m::default_term_context(),
                crate::tactic_do::vc_gen::solve::term_state_default(),
            )?;
        }
        let m = s.inner_mut();
        if !crate::tactic::meta::tactic::util::is_assigned(m, mv) {
            return Ok(false);
        }
        if let Some(val) = crate::meta::basic::MetaOps::get_expr_mvar_assignment(m, mv) {
            let val = crate::sym::sym_m::entry_unfold_reducible(m, val)?;
            let val = crate::sym::sym_m::share_common(s, val)?;
            crate::tactic::calls::assign(s.inner_mut(), mv, val);
        }
        Ok(true)
    })();
    match r {
        Ok(b) => Ok(b),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                Ok(false)
            }
        }
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.elabInvariant", boxed)]
    pub fn elab_invariant(
        s: &mut lean_types::monad::SymM<'_>,
        invariant_alts: &lean_types::lean_std::data::hash_map::basic::HashMap<
            lean_obj::Nat,
            lean_types::init::prelude::Syntax,
        >,
        n: &lean_obj::Nat,
        mv: MVarId,
    ) -> MetaResult<bool> {
        crate::tactic_do::util::init();
        super::elab_invariant(s, invariant_alts, n, &mv)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.run", boxed)]
    pub fn run(
        g: &mut lean_types::monad::GrindM<'_>,
        goal: Goal,
        ctx: lean_types::lean::elab::tactic::vc_gen::context::Context,
        scope: Scope,
        step_limit_q: lean_types::Option<lean_obj::Nat>,
        frame_db: lean_types::lean::elab::tactic::vc_gen::context::FrameDB,
    ) -> MetaResult<lean_types::lean::elab::tactic::vc_gen::driver::Result> {
        crate::tactic_do::util::init();
        super::run(g, &goal, &ctx, &scope, step_limit_q.get(), &frame_db)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.emitVC", boxed)]
    pub fn emit_vc(v: &mut VCGenM<'_>, goal: Goal, reason: &StopReason) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::emit_vc(v, &goal, reason)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Driver.0.Lean.Elab.Tactic.VCGen.simpVC",
        boxed
    )]
    pub fn simp_vc(
        v: &mut VCGenM<'_>,
        goal: MVarId,
    ) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
        crate::tactic_do::util::init();
        super::simp_vc(v, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.work", boxed)]
    pub fn work(v: &mut VCGenM<'_>, scope: Scope, goal: Goal) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::work(v, &scope, &goal)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Driver.0.Lean.Elab.Tactic.VCGen.handleInvariantSubgoals",
        boxed
    )]
    pub fn handle_invariant_subgoals(
        v: &mut VCGenM<'_>,
        subgoals: &lean_types::List<MVarId>,
    ) -> MetaResult<lean_obj::LArray<MVarId>> {
        crate::tactic_do::util::init();
        let subgoals: Vec<MVarId> = subgoals.iter().cloned().collect();
        super::handle_invariant_subgoals(v, &subgoals).map(lean_obj::LArray::from_vec)
    }
}
