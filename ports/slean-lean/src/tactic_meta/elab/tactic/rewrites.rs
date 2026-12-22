//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Rewrites` (Lean/Elab/Tactic/Rewrites.lean): the
//! `rw?` tactic, which searches for a lemma rewriting the goal or a hypothesis and suggests
//! `rw [h]` calls.

use crate::core::rt::core_m::CoreOps as _;
use crate::m;
use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
use crate::tactic::runtime::{TacticOps as _, TacticResult};
use crate::tactic::syntax;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::meta::tactic::rewrite::RewriteResultApi as _;
use lean_types::lean::meta::tactic::rewrites::{
    RewriteResult, RewriteResultApi as _, SideConditions,
};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

use crate::tactic_meta::quote::{atom, info, node, null_node};

crate::name! {
    K_REWRITES_Q = "Lean.Parser.Tactic.rewrites?",
    K_REWRITES_FORBIDDEN = "Lean.Parser.Tactic.rewrites_forbidden",
    K_GROUP = "group",
    N_FIND_REWRITES = "findRewrites",
    N_REWRITES = "rewrites",
    K_TACTIC_TRY = "Lean.Parser.Tactic.tacticTry_",
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    K_TACTIC_SEQ1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
    K_TACTIC_RFL = "Lean.Parser.Tactic.tacticRfl",
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

fn unsupported<T>() -> TacticResult<T> {
    crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax()
}

/// `withMCtx mctx x`.
fn with_mctx<R>(
    t: &mut TacticM<'_>,
    mctx: lean_types::lean::metavar_context::MetavarContext,
    x: impl FnOnce(&mut TacticM<'_>) -> TacticResult<R>,
) -> TacticResult<R> {
    let saved = meta(t).mctx();
    meta(t).set_mctx(mctx);
    let r = x(t);
    meta(t).set_mctx(saved);
    r
}

/// `localHypotheses (except := except)` in `findRewrites`' shape.
fn hyps(
    m: &mut MetaM<'_>,
    except: &[FVarId],
) -> Res<LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>> {
    let hs = crate::tactic::meta::tactic::rewrites::local_hypotheses(m, except)?;
    Ok(LArray::from_vec(
        hs.into_iter()
            .map(|(e, b, n)| Prod::new(e, Prod::new(lean_types::Boxed::new(b), Nat::from_u64(n))))
            .collect(),
    ))
}

type Res<T> = Result<T, Exception>;

/// `evalExact` (`rw?`): `rw? (at loc)? ([-forbidden,*])?`.
pub fn eval_exact(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_of_kind(stx, K_REWRITES_Q.get()) {
        return unsupported();
    }
    let tk = syntax::arg(stx, 0);
    let loc_stx = syntax::arg(stx, 1);
    let loc = if syntax::is_none(&loc_stx) {
        None
    } else if syntax::is_node_of(&loc_stx, syntax::null_kind(), 1) {
        Some(syntax::arg(&loc_stx, 0))
    } else {
        return unsupported();
    };
    let forbidden_stx = syntax::arg(stx, 2);
    let forbidden: Option<Vec<Syntax>> = if syntax::is_none(&forbidden_stx) {
        None
    } else if syntax::is_node_of(&forbidden_stx, syntax::null_kind(), 1) {
        let inner = syntax::arg(&forbidden_stx, 0);
        if !syntax::is_of_kind(&inner, K_REWRITES_FORBIDDEN.get()) {
            return unsupported();
        }
        let mut ids = Vec::new();
        for item in syntax::sep_args(&syntax::arg(&inner, 1)) {
            // `-$forbidden`
            if !syntax::is_of_kind(&item, K_GROUP.get()) {
                return unsupported();
            }
            ids.push(syntax::arg(&item, 1));
        }
        Some(ids)
    } else {
        return unsupported();
    };
    let module_ref = crate::tactic::meta::tactic::rewrites::create_module_tree_ref(meta(t))?;
    let forbidden_set = {
        use slean_rt::containers::TreeSetExt as _;
        let mut s = lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty();
        for id in forbidden.unwrap_or_default() {
            s = s.insert(slean_rt::containers::name::quick_cmp, syntax::get_id(&id));
        }
        s
    };
    crate::data::util::heartbeats::report_out_of_heartbeats(
        meta(t).inner_mut(),
        N_FIND_REWRITES.get().clone(),
        &tk,
        &Nat::small(90),
    )?;
    let goal = crate::tactic::elab::tactic::basic::get_main_goal(t)?;
    let loc = crate::tactic::elab::tactic::location::expand_opt_location(
        &slean_init::core_data::init::meta::defs::mk_optional_node(
            lean_types::Option::from_option(loc),
        ),
    );
    let (goal1, mref1, tk1, forb1) = (
        goal.clone(),
        module_ref.clone(),
        tk.clone(),
        forbidden_set.clone(),
    );
    let (goal2, mref2, tk2, forb2) = (goal, module_ref, tk, forbidden_set);
    crate::tactic::elab::tactic::location::with_location(
        t,
        &loc,
        move |t, f| at_local(t, &f, &goal1, &mref1, &tk1, &forb1),
        move |t| at_target(t, &goal2, &mref2, &tk2, &forb2),
        |t, _| {
            crate::tactic::meta::tactic::util::throw_error(
                meta(t),
                m!("Failed to find a rewrite for some location"),
            )
        },
    )
}

type ModuleRef = lean_types::lean::meta::lazy_discr_tree::ModuleDiscrTreeRef<
    Prod<Name, lean_types::Boxed<lean_types::lean::meta::tactic::rewrites::RwDirection>>,
>;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

fn find(
    t: &mut TacticM<'_>,
    hyps: LArray<Prod<Expr, Prod<lean_types::Boxed<bool>, Nat>>>,
    module_ref: &ModuleRef,
    goal: &MVarId,
    target: &Expr,
    forbidden: &NameSet,
    stop_at_rfl: bool,
) -> TacticResult<Vec<RewriteResult>> {
    crate::tactic::meta::tactic::rewrites::find_rewrites(
        meta(t),
        hyps,
        module_ref.clone(),
        goal,
        target,
        forbidden,
        SideConditions::SolveByElim,
        stop_at_rfl,
        &Nat::small(20),
        &Nat::small(10),
    )
}

/// The `atLocal` case: rewrites of the hypothesis `f`, the first one applied.
fn at_local(
    t: &mut TacticM<'_>,
    f: &FVarId,
    goal: &MVarId,
    module_ref: &ModuleRef,
    tk: &Syntax,
    forbidden: &NameSet,
) -> TacticResult<()> {
    let Some(a) = crate::meta::meta_basic::exports::fvar_id_find_decl_q(meta(t), f.clone())?
        .get()
        .cloned()
    else {
        return Ok(());
    };
    if a.is_implementation_detail() {
        return Ok(());
    }
    let ty = crate::meta::meta_basic::exports::fvar_id_get_type(meta(t), f.clone())?;
    let target = meta(t).instantiate_mvars(ty);
    let hs = hyps(meta(t), std::slice::from_ref(f))?;
    let results = find(t, hs, module_ref, goal, &target, forbidden, false)?;
    crate::data::util::heartbeats::report_out_of_heartbeats(
        meta(t).inner_mut(),
        N_REWRITES.get().clone(),
        tk,
        &Nat::small(90),
    )?;
    if results.is_empty() {
        let user_name =
            crate::meta::meta_basic::exports::fvar_id_get_user_name(meta(t), f.clone())?;
        return crate::tactic::meta::tactic::util::throw_error(
            meta(t),
            m!(
                "Could not find any lemmas which can rewrite the hypothesis ",
                crate::core::rt::message::of_name(&user_name)
            ),
        );
    }
    for r in &results {
        with_mctx(t, r.mctx().clone(), |t| {
            let orig_span = t.inner().inner().inner().ref_();
            let check_state = t.save_state()?;
            crate::tactic_meta::meta::tactic::try_this::add_rewrite_suggestion(
                t,
                tk,
                &[(r.expr().clone(), r.symm())],
                &lean_types::lean::data::l_option::LOption::some(r.result().e_new().clone()),
                Some(&Expr::fvar(f.clone())),
                lean_types::Option::some(orig_span),
                Some(&check_state),
            )
        })?;
    }
    if let Some(r) = results.first() {
        meta(t).set_mctx(r.mctx().clone());
        let replace_result = crate::tactic::meta::tactic::replace::exports::replace_local_decl(
            meta(t),
            goal.clone(),
            f.clone(),
            r.result().e_new().clone(),
            r.result().eq_proof().clone(),
        )?;
        use lean_types::lean::meta::tactic::assert::AssertAfterResultApi as _;
        let mut goals = vec![replace_result.mvar_id().clone()];
        goals.extend(r.result().mvar_ids().iter().cloned());
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(goals))?;
    }
    Ok(())
}

/// The `atTarget` case: rewrites of the goal, the first one applied (then `try rfl`); every one
/// suggested, replayed in the state after the first.
fn at_target(
    t: &mut TacticM<'_>,
    goal: &MVarId,
    module_ref: &ModuleRef,
    tk: &Syntax,
    forbidden: &NameSet,
) -> TacticResult<()> {
    let ty = crate::tactic::meta::tactic::util::get_type(meta(t), goal)?;
    let target = meta(t).instantiate_mvars(ty);
    let hs = hyps(meta(t), &[])?;
    let results = find(t, hs, module_ref, goal, &target, forbidden, true)?;
    crate::data::util::heartbeats::report_out_of_heartbeats(
        meta(t).inner_mut(),
        N_REWRITES.get().clone(),
        tk,
        &Nat::small(90),
    )?;
    if results.is_empty() {
        return crate::tactic::meta::tactic::util::throw_error(
            meta(t),
            m!("Could not find any lemmas which can rewrite the goal"),
        );
    }
    let mut state = t.save_state()?;
    if let Some(r) = results.first() {
        meta(t).set_mctx(r.mctx().clone());
        state = t.save_state()?;
        let g = crate::tactic::meta::tactic::replace::exports::replace_target_eq(
            meta(t),
            goal.clone(),
            r.result().e_new().clone(),
            r.result().eq_proof().clone(),
        )?;
        let mut goals = vec![g];
        goals.extend(r.result().mvar_ids().iter().cloned());
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(goals))?;
        // `try rfl`
        let i = info(&t.inner().inner().inner().ref_());
        let seq = node(
            &i,
            K_TACTIC_SEQ.get(),
            vec![node(
                &i,
                K_TACTIC_SEQ1_INDENTED.get(),
                vec![null_node(
                    &i,
                    vec![node(&i, K_TACTIC_RFL.get(), vec![atom(&i, "rfl")])],
                )],
            )],
        );
        let try_rfl = node(&i, K_TACTIC_TRY.get(), vec![atom(&i, "try"), seq]);
        let _: lean_obj::Obj =
            crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(t, try_rfl)?;
    }
    for r in results {
        crate::tactic::meta::tactic::rewrites::exports::add_suggestion(
            t,
            tk.clone(),
            r,
            lean_types::Option::some(state.clone()),
        )?;
    }
    Ok(())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.rewrites?",
        decl = "Lean.Elab.Rewrites.evalExact",
        lean_src = "Lean/Elab/Tactic/Rewrites.lean:29",
        range = "29:0-67:70",
        selection = "29:4-29:13"
    )]
    #[lean_obj::lean_export("Lean.Elab.Rewrites.evalExact", boxed)]
    pub fn eval_exact(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::eval_exact(t, &stx)
    }
}
