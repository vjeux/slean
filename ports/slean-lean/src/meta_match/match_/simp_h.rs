//! `Lean.Meta.Match.SimpH` (Lean v4.37.0's `Lean/Meta/Match/SimpH.lean`): the simplifier of the
//! overlap hypotheses of conditional equation theorems (`forall xs, eqs → False`), by
//! substitution, injection, distinct float literals and `contradiction`.

use crate::meta::basic::{MetaM, MetaOps, TransparencyMode};
use crate::meta_match::util::*;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::injection::{InjectionResultView, InjectionsResultView};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt;

/// `SimpH.State`: the goal representing the hypothesis, the pattern variables of a previous
/// case, the equations to process, and the processed ones (in the order they were added, i.e.
/// Lean's `eqsNew` reversed).
struct State {
    mvar_id: MVarId,
    xs: Vec<FVarId>,
    eqs: Vec<FVarId>,
    eqs_new_rev: Vec<FVarId>,
}

/// `SimpH.applySubst s fvarIds`.
fn apply_subst(s: &FVarSubst, fvar_ids: &[FVarId]) -> Vec<FVarId> {
    fvar_ids
        .iter()
        .filter_map(|id| match subst_apply(s, &mk_fvar(id)).view() {
            ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
            _ => None,
        })
        .collect()
}

/// `SimpH.substRHS eq rhs`: `lhs = rhs` with `rhs` a variable of `xs`, replaced by `lhs`.
fn subst_rhs(m: &mut MetaM<'_>, st: &mut State, eq: &FVarId, rhs: &FVarId) -> R<()> {
    let r = crate::meta::meta_tactic::subst::exports::subst_core(
        m,
        st.mvar_id.clone(),
        eq.clone(),
        true,
        subst_empty(),
        true,
        false,
    )?;
    let (s, mvar_id) = (r.fst().clone(), r.snd().clone());
    st.mvar_id = mvar_id;
    // `s.xs.erase rhs`: the first occurrence.
    let mut xs = st.xs.clone();
    if let Some(i) = xs.iter().position(|x| x == rhs) {
        xs.remove(i);
    }
    st.xs = apply_subst(&s, &xs);
    st.eqs = apply_subst(&s, &st.eqs);
    st.eqs_new_rev = apply_subst(&s, &st.eqs_new_rev);
    Ok(())
}

/// `SimpH.contradiction mvarId`: `contradiction` without disequality generation and empty types.
fn contradiction(m: &mut MetaM<'_>, mvar_id: &MVarId) -> R<bool> {
    let cfg = Config::mk(true, false, Nat::small(16), false);
    crate::tactic::meta::tactic::contradiction::exports::contradiction_core(m, mvar_id.clone(), cfg)
}

/// `commitWhen x`: the state before `x` restored unless it returns `true`.
pub fn commit_when(m: &mut MetaM<'_>, x: impl FnOnce(&mut MetaM<'_>) -> R<bool>) -> R<bool> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| {
            if x(m)? {
                Ok(true)
            } else {
                m.restore(&s)?;
                Ok(false)
            }
        },
        |m, ex| {
            m.restore(&s)?;
            Err(ex)
        },
    )
}

/// `SimpH.trySubstVarsAndContradiction mvarId forbidden`.
fn try_subst_vars_and_contradiction(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    forbidden: TreeSet<FVarId>,
) -> R<bool> {
    commit_when(m, |m| {
        let mvar_id = crate::meta::meta_tactic::subst::exports::subst_vars(m, mvar_id.clone())?;
        let r = crate::meta::meta_tactic::injection::exports::injections(
            m,
            mvar_id.clone(),
            lean_types::List::nil(),
            Nat::small(5),
            forbidden,
        )?;
        match r.view() {
            InjectionsResultView::Solved => Ok(true),
            InjectionsResultView::Subgoal {
                mvar_id: mvar_id2,
                forbidden,
                ..
            } => {
                if *mvar_id2 == mvar_id {
                    contradiction(m, &mvar_id)
                } else {
                    try_subst_vars_and_contradiction(m, mvar_id2, forbidden.clone())
                }
            }
            _ => unreachable!(),
        }
    })
}

/// `SimpH.processNextEq`.
fn process_next_eq(m: &mut MetaM<'_>, st: &mut State) -> R<bool> {
    let s_mvar_id = st.mvar_id.clone();
    let s_xs = st.xs.clone();
    m.with_mvar_context(&s_mvar_id, |m| {
        if !st.eqs.is_empty() {
            let eq = st.eqs.remove(0);
            let eq_type = infer_type(m, &mk_fvar(&eq))?;
            if let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_q(m, &eq_type)? {
                if is_def_eq(m, &lhs, &rhs)? {
                    st.mvar_id = crate::meta::meta_tactic::clear::exports::clear(
                        m,
                        s_mvar_id.clone(),
                        eq.clone(),
                    )?;
                    return Ok(true);
                }
                if crate::tactic::meta::tactic::contradiction::close_if_distinct_float_lits(
                    m,
                    &s_mvar_id,
                    &mk_fvar(&eq),
                    &lhs,
                    &rhs,
                )? {
                    return Ok(false);
                }
                if is_fvar(&rhs) && s_xs.contains(&fvar_id_of(&rhs)) {
                    subst_rhs(m, st, &eq, &fvar_id_of(&rhs))?;
                    return Ok(true);
                }
            }
            if crate::meta::match_util::match_heq_q(m, &eq_type)?.is_some() {
                let r = crate::meta::meta_tactic::subst::exports::heq_to_eq(
                    m,
                    s_mvar_id.clone(),
                    eq.clone(),
                    true,
                )?;
                let (eq_new, mvar_id) = (r.fst().clone(), r.snd().clone());
                if mvar_id != s_mvar_id {
                    st.mvar_id = mvar_id;
                    st.eqs.insert(0, eq_new);
                    return Ok(true);
                } else if try_subst_vars_and_contradiction(m, &s_mvar_id, TreeSet::empty())? {
                    return Ok(false);
                }
            }
            let r = lean_obj::except::try_catch(
                m,
                |m| {
                    crate::meta::meta_tactic::injection::exports::injection(
                        m,
                        s_mvar_id.clone(),
                        eq.clone(),
                        lean_types::List::nil(),
                    )
                    .map(Some)
                },
                |_, _| Ok(None),
            )?;
            match r {
                None => st.eqs_new_rev.push(eq.clone()),
                Some(r) => match r.view() {
                    InjectionResultView::Solved => return Ok(false),
                    InjectionResultView::Subgoal {
                        mvar_id, new_eqs, ..
                    } => {
                        st.mvar_id = mvar_id.clone();
                        let mut eqs: Vec<FVarId> = new_eqs.iter().cloned().collect();
                        eqs.extend(st.eqs.iter().cloned());
                        st.eqs = eqs;
                    }
                    _ => unreachable!(),
                },
            }
        }
        Ok(true)
    })
}

/// `SimpH.go`.
fn go(m: &mut MetaM<'_>, st: &mut State) -> R<bool> {
    loop {
        if st.eqs.is_empty() {
            return Ok(true);
        }
        if !process_next_eq(m, st)? {
            return Ok(false);
        }
    }
}

/// `simpH mvarId numEqs`: simplifies the overlap hypothesis `∀ xs, eqs → False` (the goal's type)
/// of an equation for a `match` alternative. `none` when the hypothesis is redundant (its
/// equations are contradictory, and the goal is closed); otherwise a goal whose type is the
/// simplified hypothesis, from which the goal is proved. The equations are processed one at a time
/// (`SimpH.go`).
pub fn simp_h(m: &mut MetaM<'_>, mvar_id: &MVarId, num_eqs: usize) -> R<Option<MVarId>> {
    m.with_transparency(TransparencyMode::Default, |m| {
        let ty = get_mvar_type(m, mvar_id)?;
        let num_vars =
            m.forall_telescope(ty, false, |_, ys, _| Ok(ys.len().saturating_sub(num_eqs)))?;
        // The local declarations the hypothesis does not depend on, removed in one pass
        // (`cleanup`): `tryClearMany` cleared them one at a time, a new goal for each, quadratic in
        // a `match` on many string literals.
        let mvar_id = crate::tactic::meta::tactic::cleanup::exports::cleanup(
            m,
            mvar_id.clone(),
            LArray::new(),
            false,
        )?;
        let r = crate::meta::meta_tactic::intro::exports::intro_n(
            m,
            mvar_id,
            Nat::small(num_vars),
            lean_types::List::nil(),
            false,
        )?;
        let (xs, mvar_id) = (vec_of_array(r.fst()), r.snd().clone());
        let r = crate::meta::meta_tactic::intro::exports::intro_n(
            m,
            mvar_id,
            Nat::small(num_eqs),
            lean_types::List::nil(),
            false,
        )?;
        let (eqs, mvar_id) = (vec_of_array(r.fst()), r.snd().clone());
        let mut st = State {
            mvar_id,
            xs,
            eqs,
            eqs_new_rev: Vec::new(),
        };
        if go(m, &mut st)? {
            let s_mvar_id = st.mvar_id.clone();
            m.with_mvar_context(&s_mvar_id, |m| {
                let eqs = LArray::from_vec(st.eqs_new_rev.clone());
                let mvar_id2 = crate::meta::meta_tactic::revert::exports::revert(
                    m,
                    s_mvar_id.clone(),
                    eqs,
                    false,
                    false,
                )?
                .snd()
                .clone();
                let r = get_mvar_type(m, &mvar_id2)?;
                m.with_mvar_context(&mvar_id2, |m| {
                    let mut xs = Vec::new();
                    for x in st.xs.iter().rev() {
                        if depends_on(m, &r, x)? {
                            xs.push(x.clone());
                        }
                    }
                    let mvar_id3 = crate::meta::meta_tactic::revert::exports::revert(
                        m,
                        mvar_id2.clone(),
                        LArray::from_vec(xs),
                        false,
                        false,
                    )?
                    .snd()
                    .clone();
                    Ok(Some(mvar_id3))
                })
            })
        } else {
            Ok(None)
        }
    })
}

/// `simpH? h numEqs`: the simplified form of the overlap hypothesis `h`, or `none` when it is
/// redundant (see [`simp_h`]); only the statement is computed.
pub fn simp_h_q(m: &mut MetaM<'_>, h: &Expr, num_eqs: usize) -> R<Option<Expr>> {
    {
        let prf = mk_fresh_expr_synthetic_opaque_mvar(
            m,
            h.clone(),
            crate::meta_match::names::anonymous(),
        )?;
        match simp_h(m, &mvar_id_of(&prf), num_eqs)? {
            None => Ok(None),
            Some(mvar_id2) => Ok(Some(get_mvar_type(m, &mvar_id2)?)),
        }
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Match.simpH", boxed)]
    pub fn simp_h(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        num_eqs: Nat,
    ) -> R<lean_types::Option<MVarId>> {
        Ok(lean_types::Option::from_option(super::simp_h(
            m,
            &mvar_id,
            small(&num_eqs),
        )?))
    }

    #[lean_obj::lean_export("Lean.Meta.Match.simpH?", boxed)]
    pub fn simp_h_q(m: &mut MetaM<'_>, h: Expr, num_eqs: Nat) -> R<lean_types::Option<Expr>> {
        Ok(lean_types::Option::from_option(super::simp_h_q(
            m,
            &h,
            small(&num_eqs),
        )?))
    }
}

/// The `SimpH.M` definitions and the private helpers at their compiled signatures. At `M`
/// (spec 016's `SimpHM`), the state is read from the handle into [`State`] and written
/// back after, also when the step throws (the `ST.Ref` keeps what the steps did).
pub mod private_entries {
    use super::*;
    use lean_types::lean::meta::r#match::simp_h::{State as LState, StateApi};
    use lean_types::monad::SimpHM;

    fn list_of(v: &[FVarId]) -> lean_types::List<FVarId> {
        v.iter().rev().fold(lean_types::List::nil(), |t, h| {
            lean_types::List::cons(h.clone(), t)
        })
    }
    fn state_from_lean(s: &LState) -> State {
        let mut eqs_new_rev: Vec<FVarId> = s.eqs_new().iter().cloned().collect();
        eqs_new_rev.reverse();
        State {
            mvar_id: s.mvar_id().clone(),
            xs: s.xs().iter().cloned().collect(),
            eqs: s.eqs().iter().cloned().collect(),
            eqs_new_rev,
        }
    }
    fn state_to_lean(s: &State) -> LState {
        let eqs_new: Vec<FVarId> = s.eqs_new_rev.iter().rev().cloned().collect();
        LState::mk(
            s.mvar_id.clone(),
            list_of(&s.xs),
            list_of(&s.eqs),
            list_of(&eqs_new),
        )
    }
    fn with_state<T>(
        m: &mut SimpHM<'_>,
        f: impl FnOnce(&mut MetaM<'_>, &mut State) -> R<T>,
    ) -> R<T> {
        let mut st = state_from_lean(&m.get_state());
        let r = f(m.inner_mut(), &mut st);
        m.state().set(state_to_lean(&st));
        r
    }

    /// `SimpH.applySubst s fvarIds`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.applySubst")]
    pub fn apply_subst_e(
        s: FVarSubst,
        fvar_ids: lean_types::List<FVarId>,
    ) -> lean_types::List<FVarId> {
        let ids: Vec<FVarId> = fvar_ids.iter().cloned().collect();
        list_of(&apply_subst(&s, &ids))
    }
    /// `SimpH.substRHS eq rhs`, with its `assert! (← get).xs.contains rhs`: on failure the
    /// panic message, then `()` (the compiled `panic` at `M Unit`, `pure default`).
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.substRHS",
        boxed
    )]
    pub fn subst_rhs_e(m: &mut SimpHM<'_>, eq: FVarId, rhs: &FVarId) -> R<()> {
        if !m.with_state(|s| s.xs().iter().any(|x| x == rhs)) {
            let inst: lean_types::init::prelude::Inhabited<lean_obj::Obj> =
                lean_obj::Value::from_obj(lean_obj::Obj::boxed(0));
            let _: lean_obj::Obj = slean_init::system::init::util::panic_with_pos_with_decl(
                &inst,
                &lean_obj::LString::new("Lean.Meta.Match.SimpH"),
                &lean_obj::LString::new(
                    "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.substRHS",
                ),
                Nat::small(47),
                Nat::small(2),
                &lean_obj::LString::new(
                    "assertion violation: ( __do_lift._@.Lean.Meta.Match.SimpH.2345676235._hygCtx._hyg.10.0 ).xs.contains rhs\n  ",
                ),
            );
            return Ok(());
        }
        with_state(m, |m, st| subst_rhs(m, st, &eq, rhs))
    }
    /// `SimpH.isDone`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.isDone", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn is_done_e(m: &mut SimpHM<'_>) -> R<bool> {
        Ok(m.with_state(|s| s.eqs().is_nil()))
    }
    /// `SimpH.contradiction mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.contradiction",
        boxed
    )]
    pub fn contradiction_e(m: &mut MetaM<'_>, mvar_id: MVarId) -> R<bool> {
        contradiction(m, &mvar_id)
    }
    /// `SimpH.trySubstVarsAndContradiction mvarId forbidden`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.trySubstVarsAndContradiction",
        boxed
    )]
    pub fn try_subst_vars_and_contradiction_e(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        forbidden: TreeSet<FVarId>,
    ) -> R<bool> {
        try_subst_vars_and_contradiction(m, &mvar_id, forbidden)
    }
    /// `SimpH.processNextEq`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.processNextEq",
        boxed
    )]
    pub fn process_next_eq_e(m: &mut SimpHM<'_>) -> R<bool> {
        with_state(m, process_next_eq)
    }
    /// `SimpH.go`.
    #[lean_obj::lean_export("_private.Lean.Meta.Match.SimpH.0.Lean.Meta.Match.SimpH.go", boxed)]
    pub fn go_e(m: &mut SimpHM<'_>) -> R<bool> {
        with_state(m, go)
    }
}
