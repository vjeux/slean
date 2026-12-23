//! Port of the `MutualClosure` part of Lean v4.36.0's `src/Lean/Elab/MutualDef.lean` (Copyright
//! Microsoft Corporation, Apache 2.0): the closures of the `let rec` declarations lifted out of a
//! mutual block (their free variables, through the fixpoint of their mutual uses), the replacement
//! of the functions' local variables by the closed constants, and the pre-definitions.
//!
//! `FVarIdSet`s are kept as vectors sorted by `Name.quickCmp` on the variables' names (the order an
//! `FVarIdSet` iterates in); the `MonadMCtx`-generic helpers run in `MetaM`.

use crate::elab::port_util::R;
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::mutual_def::{
    ClosureState, ClosureStateApi, DefViewElabHeader, DefViewElabHeaderApi, LetRecClosure,
    LetRecClosureApi,
};
use lean_types::lean::elab::term::term_elab_m::{LetRecToLift, LetRecToLiftApi};
use lean_types::lean::expr::{Expr, ExprView, FVarId, FVarIdApi, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclApi, LocalDeclView};
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};
use slean_rt::containers::name::quick_cmp;
use std::cmp::Ordering;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    quick_cmp(a.name(), b.name())
}

fn fvar_eq(a: &FVarId, b: &FVarId) -> bool {
    lean_types::externs::init::prelude::name_beq(a.name(), b.name())
}

/// An `FVarIdSet`: sorted by `Name.quickCmp`, no duplicates.
#[derive(Clone, Default)]
struct FVarSet(Vec<FVarId>);

impl FVarSet {
    /// `insert`: whether `x` was new.
    fn insert(&mut self, x: FVarId) -> bool {
        match self.0.binary_search_by(|y| fvar_cmp(y, &x)) {
            Ok(_) => false,
            Err(i) => {
                self.0.insert(i, x);
                true
            }
        }
    }
    fn of_collect_state(s: &lean_types::lean::util::collect_f_vars::State) -> FVarSet {
        use lean_types::lean::util::collect_f_vars::StateApi;
        let mut r = FVarSet::default();
        for x in s.fvar_ids().iter() {
            r.insert(x.clone());
        }
        r
    }
}

/// A `UsedFVarsMap` (`FVarIdMap FVarIdSet`), only looked up and updated.
#[derive(Clone, Default)]
struct UsedFVarsMap(Vec<(FVarId, FVarSet)>);

impl UsedFVarsMap {
    fn get(&self, k: &FVarId) -> Option<&FVarSet> {
        self.0.iter().find(|(x, _)| fvar_eq(x, k)).map(|(_, v)| v)
    }
    fn insert(&mut self, k: FVarId, v: FVarSet) {
        match self.0.iter_mut().find(|(x, _)| fvar_eq(x, &k)) {
            Some(e) => e.1 = v,
            None => self.0.push((k, v)),
        }
    }
}

/// `getDelayedMVarRoot mvarId` (`MetaM`): the pending metavariable at the end of the chain of
/// delayed assignments.
fn get_delayed_mvar_root(m: &mut MetaM<'_>, mvar_id: MVarId) -> MVarId {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    let mut id = mvar_id;
    loop {
        let mctx = m.with_state(|s| s.mctx().clone());
        match crate::data::vocab::metavar_context::get_delayed_mvar_assignment_core_q(&mctx, &id)
            .get()
        {
            Some(d) => id = d.mvar_id_pending().clone(),
            None => return id,
        }
    }
}

/// `mkInitialUsedFVarsMap sectionVars mainFVarIds letRecsToLift` (`MetaM`): the section
/// variables for the main functions; for each `let rec`, the free variables of its value and type,
/// the `let rec`s its placeholder metavariables stand for, and the free variables of the other
/// metavariables' delayed assignments.
fn mk_initial_used_fvars_map(
    m: &mut MetaM<'_>,
    section_vars: &LArray<Expr>,
    main_fvar_ids: &LArray<FVarId>,
    let_recs_to_lift: &[LetRecToLift],
) -> UsedFVarsMap {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    use lean_types::lean::util::collect_m_vars::StateApi as CollectMVarsStateApi;
    let mut section_var_set = FVarSet::default();
    for var in section_vars.iter() {
        section_var_set.insert(crate::data::vocab::expr::fvar_id_bang(var));
    }
    let mut used = UsedFVarsMap::default();
    for id in main_fvar_ids.iter() {
        used.insert(id.clone(), section_var_set.clone());
    }
    for to_lift in let_recs_to_lift {
        let empty = crate::meta::imports::collect_fvars_state_default();
        let mut state =
            crate::data::util::collect_fvars::collect_fvars(empty, to_lift.val().clone());
        state = crate::data::util::collect_fvars::collect_fvars(state, to_lift.r#type().clone());
        let mut set = FVarSet::default();
        let mvars = crate::data::util::collect_mvars::collect_mvars(
            {
                use lean_types::init::prelude::InhabitedApi;
                crate::lean_globals::lean::util::collect_m_vars::INST_INHABITED_STATE
                    .get()
                    .default()
                    .clone()
            },
            to_lift.val().clone(),
        );
        for mvar_id in mvars.result().iter() {
            let root = get_delayed_mvar_root(m, mvar_id.clone());
            let found = let_recs_to_lift
                .iter()
                .find(|t| {
                    lean_types::externs::init::prelude::name_beq(
                        mvar_name(t.mvar_id()),
                        mvar_name(&root),
                    )
                })
                .map(|t| t.fvar_id().clone());
            match found {
                Some(fvar_id) => {
                    set.insert(fvar_id);
                }
                None => {
                    let mctx = m.with_state(|s| s.mctx().clone());
                    if let Some(a) =
                        crate::data::vocab::metavar_context::get_expr_assignment_core_q(
                            &mctx, &root,
                        )
                        .get()
                    {
                        state = crate::data::util::collect_fvars::collect_fvars(state, a.clone());
                    }
                }
            }
        }
        // `state.fvarSet.union set`
        let mut u = FVarSet::of_collect_state(&state);
        for x in set.0 {
            u.insert(x);
        }
        used.insert(to_lift.fvar_id().clone(), u);
    }
    used
}

fn mvar_name(id: &MVarId) -> &Name {
    use lean_types::lean::expr::MVarIdApi;
    id.name()
}

/// `FixPoint.run letRecFVarIds usedFVarsMap`: each `let rec`'s set closed under the sets of the
/// functions it uses.
fn fix_point_run(let_rec_fvar_ids: &[FVarId], mut used: UsedFVarsMap) -> UsedFVarsMap {
    loop {
        let mut modified = false;
        for fvar_id in let_rec_fvar_ids {
            // `updateUsedVarsOf fvarId`
            let Some(fvar_ids) = used.get(fvar_id).cloned() else {
                continue;
            };
            let mut new = fvar_ids.clone();
            for other in fvar_ids.0.iter() {
                if fvar_eq(fvar_id, other) {
                    continue;
                }
                if let Some(other_ids) = used.get(other) {
                    for k in other_ids.0.clone() {
                        if new.insert(k) {
                            modified = true;
                        }
                    }
                }
            }
            used.insert(fvar_id.clone(), new);
        }
        if !modified {
            return used;
        }
    }
}

/// `mkFreeVarMap sectionVars mainFVarIds recFVarIds letRecsToLift` (`MetaM`): each `let rec`'s
/// free variables in its own local context, without the functions being defined.
fn mk_free_var_map(
    m: &mut MetaM<'_>,
    section_vars: &LArray<Expr>,
    main_fvar_ids: &LArray<FVarId>,
    rec_fvar_ids: &LArray<FVarId>,
    let_recs_to_lift: &[LetRecToLift],
) -> Vec<(FVarId, Vec<FVarId>)> {
    let used = mk_initial_used_fvars_map(m, section_vars, main_fvar_ids, let_recs_to_lift);
    let let_rec_fvar_ids: Vec<FVarId> = let_recs_to_lift
        .iter()
        .map(|t| t.fvar_id().clone())
        .collect();
    let used = fix_point_run(&let_rec_fvar_ids, used);
    let mut out: Vec<(FVarId, Vec<FVarId>)> = Vec::new();
    for to_lift in let_recs_to_lift {
        let lctx = to_lift.lctx();
        let set = used.get(to_lift.fvar_id()).cloned().unwrap_or_default();
        let fvar_ids: Vec<FVarId> = set
            .0
            .into_iter()
            .filter(|x| {
                crate::data::vocab::local_context::contains(lctx, x)
                    && !rec_fvar_ids.iter().any(|r| fvar_eq(r, x))
            })
            .collect();
        match out.iter_mut().find(|(k, _)| fvar_eq(k, to_lift.fvar_id())) {
            Some(e) => e.1 = fvar_ids,
            None => out.push((to_lift.fvar_id().clone(), fvar_ids)),
        }
    }
    out
}

/// `pickMaxFVar? lctx fvarIds`: the variable declared last (`Array.getMax?`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.pickMaxFVar?",
    boxed
)]
pub fn pick_max_fvar_q(
    lctx: lean_types::lean::local_context::LocalContext,
    fvar_ids: &LArray<FVarId>,
) -> LOption<FVarId> {
    let index = |x: &FVarId| {
        crate::data::vocab::local_context::index(&crate::data::vocab::local_context::get_bang(
            lctx.clone(),
            x.clone(),
        ))
    };
    let mut it = fvar_ids.iter();
    let Some(first) = it.next() else {
        return LOption::none();
    };
    let mut best = first.clone();
    let mut best_idx = index(&best);
    for x in it {
        let i = index(x);
        if best_idx < i {
            best = x.clone();
            best_idx = i;
        }
    }
    LOption::some(best)
}

/// `preprocess e`: `e` instantiated and type-checked (which records the dependent let
/// variables).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.preprocess", boxed, red_arg(x0, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn preprocess(m: &mut TermM<'_>, e: Expr) -> R<Expr> {
    let e = crate::meta::basic_misc::exports::instantiate_mvars_profiling(m.inner_mut(), e)?;
    crate::meta::check::exports::check(
        m.inner_mut(),
        e.clone(),
        lean_types::init::meta_types::TransparencyMode::from_repr(0),
    )?;
    Ok(e)
}

/// `pushNewVars toProcess s`: the variables of `s` not yet in `toProcess`, appended.
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.pushNewVars")]
pub fn push_new_vars(
    to_process: LArray<FVarId>,
    s: lean_types::lean::util::collect_f_vars::State,
) -> LArray<FVarId> {
    use lean_types::lean::util::collect_f_vars::StateApi as _;
    use slean_rt::containers::tree_set::TreeSetExt as _;
    // in `fvarSet`'s order, the names'
    s.fvar_set().foldl(to_process, |to_process, x| {
        if to_process.iter().any(|y| fvar_eq(y, x)) {
            to_process
        } else {
            to_process.push(x.clone())
        }
    })
}

/// The `StateRefT ClosureState` state of `mkClosureForAux`.
struct ClosureSt {
    new_local_decls: Vec<LocalDecl>,
    local_decls: Vec<LocalDecl>,
    new_let_decls: Vec<LocalDecl>,
    expr_args: Vec<Expr>,
}

/// `pushLocalDecl toProcess fvarId userName type bi kind`.
fn push_local_decl(
    m: &mut TermM<'_>,
    st: &mut ClosureSt,
    to_process: LArray<FVarId>,
    fvar_id: FVarId,
    user_name: Name,
    ty: Expr,
    bi: lean_types::lean::expr::BinderInfo,
    kind: lean_types::lean::local_context::LocalDeclKind,
) -> R<LArray<FVarId>> {
    let ty = preprocess(m, ty)?;
    st.new_local_decls.push(LocalDecl::cdecl(
        Nat::from_u64(0),
        fvar_id.clone(),
        user_name,
        ty.clone(),
        bi,
        kind,
    ));
    st.expr_args
        .push(crate::data::vocab::expr::mk_fvar(fvar_id));
    let s = crate::data::util::collect_fvars::collect_fvars(
        crate::meta::imports::collect_fvars_state_default(),
        ty,
    );
    Ok(push_new_vars(to_process, s))
}

static MK_CLOSURE_CLASS: lean_obj::LeanLazy<Name> =
    lean_obj::LeanLazy::new(|| crate::elab::options::name_of(&["Elab", "definition", "mkClosure"]));

/// `mkClosureForAux toProcess`: the variables of `toProcess`, latest first, become closure
/// parameters (dependent `let`s become `let`s and are substituted in what was collected).
fn mk_closure_for_aux(m: &mut TermM<'_>, st: &mut ClosureSt, to_process: LArray<FVarId>) -> R<()> {
    let mut to_process = to_process;
    loop {
        let lctx = m.inner().ctx().lctx().clone();
        let Some(fvar_id) = pick_max_fvar_q(lctx, &to_process).get().cloned() else {
            return Ok(());
        };
        let (tp, fv) = (to_process.clone(), fvar_id.clone());
        crate::core::rt::trace::trace(m, MK_CLOSURE_CLASS.get(), move || {
            let xs: Vec<Expr> = tp
                .iter()
                .map(|x| crate::data::vocab::expr::mk_fvar(x.clone()))
                .collect();
            let xs = crate::data::vocab::message::message_of_list(List::from_vec(
                xs.into_iter()
                    .map(crate::data::vocab::message_format::of_expr_port)
                    .collect(),
            ));
            crate::m!(
                "toProcess: ",
                xs,
                ", maxVar: ",
                crate::data::vocab::expr::mk_fvar(fv)
            )
        })?;
        // `toProcess.erase fvarId`
        let mut v: Vec<FVarId> = to_process.iter().cloned().collect();
        if let Some(i) = v.iter().position(|x| fvar_eq(x, &fvar_id)) {
            v.remove(i);
        }
        to_process = LArray::from_vec(v);
        let local_decl =
            crate::meta::meta_basic::exports::fvar_id_get_decl(m.inner_mut(), fvar_id.clone())?;
        match local_decl.view() {
            LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                kind,
                ..
            } => {
                let (n, t, bi, k) = (user_name.clone(), r#type.clone(), bi, kind);
                to_process = push_local_decl(m, st, to_process, fvar_id, n, t, bi, k)?;
            }
            LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                nondep,
                kind,
                ..
            } => {
                let (n, t, val, nondep, k) = (
                    user_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    nondep,
                    kind,
                );
                let zeta =
                    crate::meta::basic_misc::exports::get_zeta_delta_fvar_ids(m.inner_mut())?;
                let zeta_contains = {
                    use slean_rt::containers::tree_set::TreeSetExt;
                    zeta.contains(fvar_cmp, &fvar_id)
                };
                if nondep || !zeta_contains {
                    to_process = push_local_decl(
                        m,
                        st,
                        to_process,
                        fvar_id,
                        n,
                        t,
                        lean_types::lean::expr::BinderInfo::Default,
                        k,
                    )?;
                } else {
                    let t = preprocess(m, t)?;
                    let val = preprocess(m, val)?;
                    st.new_let_decls.push(LocalDecl::ldecl(
                        Nat::from_u64(0),
                        fvar_id.clone(),
                        n,
                        t.clone(),
                        val.clone(),
                        false,
                        k,
                    ));
                    st.new_local_decls = st
                        .new_local_decls
                        .drain(..)
                        .map(|d| {
                            crate::data::vocab::local_context::odb_entries::local_decl_replace_fvar_id(
                                fvar_id.clone(),
                                &val,
                                d,
                            )
                        })
                        .collect();
                    st.local_decls = st
                        .local_decls
                        .drain(..)
                        .map(|d| {
                            crate::data::vocab::local_context::odb_entries::local_decl_replace_fvar_id(
                                fvar_id.clone(),
                                &val,
                                d,
                            )
                        })
                        .collect();
                    let s = crate::data::util::collect_fvars::collect_fvars(
                        crate::meta::imports::collect_fvars_state_default(),
                        t,
                    );
                    let s = crate::data::util::collect_fvars::collect_fvars(s, val);
                    to_process = push_new_vars(to_process, s);
                }
            }
            _ => unreachable!(),
        }
    }
}

/// `mkClosureFor freeVars localDecls`: the closure state for the free variables (the new local
/// and let declarations and the arguments in declaration order).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.mkClosureFor",
    boxed
)]
pub fn mk_closure_for(
    m: &mut TermM<'_>,
    free_vars: LArray<FVarId>,
    local_decls: LArray<LocalDecl>,
) -> R<ClosureState> {
    let mut st = ClosureSt {
        new_local_decls: Vec::new(),
        local_decls: local_decls.iter().cloned().collect(),
        new_let_decls: Vec::new(),
        expr_args: Vec::new(),
    };
    mk_closure_for_aux(m, &mut st, free_vars)?;
    st.new_local_decls.reverse();
    st.new_let_decls.reverse();
    st.expr_args.reverse();
    Ok(ClosureState::mk(
        LArray::from_vec(st.new_local_decls),
        LArray::from_vec(st.local_decls),
        LArray::from_vec(st.new_let_decls),
        LArray::from_vec(st.expr_args),
    ))
}

/// `mkLetRecClosureFor toLift freeVars`: the `let rec`'s closure (its value and type abstracted
/// over the free variables), its placeholder assigned to the closed constant.
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.mkLetRecClosureFor",
    boxed
)]
pub fn mk_let_rec_closure_for(
    m: &mut TermM<'_>,
    to_lift: LetRecToLift,
    free_vars: LArray<FVarId>,
) -> R<LetRecClosure> {
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let ctx = MetaContextApi::with_local_instances(
        MetaContextApi::with_lctx(m.inner().ctx().clone(), to_lift.lctx().clone()),
        to_lift.local_instances().clone(),
    );
    crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        let lambda_arity =
            crate::data::vocab::expr2::get_num_head_lambdas(to_lift.val()).saturating_usize();
        let (tctx, xs, ty) = crate::elab::port_util::forall_bounded_telescope_ctx(
            m.inner_mut(),
            to_lift.r#type().clone(),
            Some(lambda_arity),
            false,
            false,
        )?;
        crate::elab::term::term_elab_m::with_meta_ctx(m, &tctx, move |m| {
            let val = crate::data::vocab::expr2::beta(to_lift.val().clone(), xs.clone());
            let lctx = m.inner().ctx().lctx().clone();
            let decls: Vec<LocalDecl> = xs
                .iter()
                .map(|x| {
                    crate::data::vocab::local_context::get_bang(
                        lctx.clone(),
                        crate::data::vocab::expr::fvar_id_bang(x),
                    )
                })
                .collect();
            let s = mk_closure_for(m, free_vars.clone(), LArray::from_vec(decls))?;
            let clean_local_decls: Vec<LocalDecl> = s
                .local_decls()
                .iter()
                .map(|d| {
                    let t = crate::data::vocab::expr2::cleanup_annotations(
                        crate::data::vocab::local_context::ty(d),
                    );
                    crate::data::vocab::local_context::set_type(d.clone(), t)
                })
                .collect();
            let ty = crate::meta::closure::exports::mk_forall_e(
                s.local_decls().clone(),
                &crate::meta::closure::exports::mk_forall_e(s.new_let_decls().clone(), &ty),
            );
            let val = crate::meta::closure::exports::mk_lambda_e(
                LArray::from_vec(clean_local_decls),
                &crate::meta::closure::exports::mk_lambda_e(s.new_let_decls().clone(), &val),
            );
            let c = crate::data::vocab::expr::mk_app_n(
                crate::data::vocab::expr::mk_const(to_lift.decl_name().clone(), List::nil()),
                s.expr_args(),
            );
            assign_mvar(m.inner_mut(), to_lift.mvar_id().clone(), c.clone());
            Ok(LetRecClosure::mk(
                to_lift.r#ref().clone(),
                s.new_local_decls().clone(),
                c,
                to_lift.clone().with_val(val).with_type(ty),
            ))
        })
    })
}

/// `mvarId.assign val` in `MetaM`.
fn assign_mvar(m: &mut MetaM<'_>, mvar_id: MVarId, val: Expr) {
    use lean_types::lean::meta::basic::StateApi as MetaStateApi;
    m.state().update(|st| {
        let mctx = st.mctx().clone();
        st.with_mctx(crate::data::vocab::metavar_context::assign_exp(
            mctx, mvar_id, val,
        ))
    });
}

/// `mkLetRecClosures sectionVars mainFVarIds recFVarIds letRecsToLift`: the closures of the
/// `let rec`s, nested ones first (an outer value is instantiated once its nested ones are
/// resolved, and the free variables recomputed).
#[lean_obj::lean_export(
    "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.mkLetRecClosures",
    boxed
)]
pub fn mk_let_rec_closures(
    m: &mut TermM<'_>,
    section_vars: &LArray<Expr>,
    main_fvar_ids: &LArray<FVarId>,
    rec_fvar_ids: &LArray<FVarId>,
    let_recs_to_lift: LArray<LetRecToLift>,
) -> R<List<LetRecClosure>> {
    let mut let_recs: Vec<LetRecToLift> = let_recs_to_lift.iter().cloned().collect();
    let mut free_var_map = mk_free_var_map(
        m.inner_mut(),
        &section_vars,
        &main_fvar_ids,
        &rec_fvar_ids,
        &let_recs,
    );
    let mut result: Vec<LetRecClosure> = Vec::new();
    for i in 0..let_recs.len() {
        if lean_types::expr_data::ExprDataApi::has_expr_mvar(let_recs[i].val()) {
            let val_new = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                m.inner_mut(),
                let_recs[i].val().clone(),
            )?;
            let_recs[i] = let_recs[i].clone().with_val(val_new);
            free_var_map = mk_free_var_map(
                m.inner_mut(),
                &section_vars,
                &main_fvar_ids,
                &rec_fvar_ids,
                &let_recs,
            );
        }
        let to_lift = let_recs[i].clone();
        let free_vars = free_var_map
            .iter()
            .find(|(k, _)| fvar_eq(k, to_lift.fvar_id()))
            .map(|(_, v)| LArray::from_vec(v.clone()))
            .unwrap_or_else(|| crate::data::panic::option_get_bang_none(LArray::new()));
        result.push(mk_let_rec_closure_for(m, to_lift, free_vars)?);
    }
    Ok(List::from_vec(result))
}

type Replacement = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, Expr>;

/// `insertReplacementForMainFns r sectionVars mainHeaders mainFVars`.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.insertReplacementForMainFns", boxed)]
pub fn insert_replacement_for_main_fns(
    r: lean_obj::Obj,
    section_vars: &LArray<Expr>,
    main_headers: &LArray<DefViewElabHeader>,
    main_fvars: &LArray<Expr>,
) -> lean_obj::Obj {
    let r = Replacement::from_obj(r);
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
    use slean_rt::containers::tree_map::TreeMapExt;
    let mut r = r;
    for (i, fv) in main_fvars.iter().enumerate() {
        let header = main_headers.get(i).cloned().unwrap_or_else(|| {
            use lean_types::init::prelude::InhabitedApi;
            crate::lean_globals::lean::elab::mutual_def::INST_INHABITED_DEF_VIEW_ELAB_HEADER
                .get()
                .default()
                .clone()
        });
        let c = crate::data::vocab::expr::mk_app_n(
            crate::data::vocab::expr::mk_const(
                header.to_def_view_elab_header_data().decl_name().clone(),
                List::nil(),
            ),
            section_vars,
        );
        r = r.insert(fvar_cmp, crate::data::vocab::expr::fvar_id_bang(fv), c);
    }
    r.into_obj()
}

/// `insertReplacementForLetRecs r letRecClosures`.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.insertReplacementForLetRecs")]
pub fn insert_replacement_for_let_recs(
    r: lean_obj::Obj,
    let_rec_closures: List<LetRecClosure>,
) -> lean_obj::Obj {
    use slean_rt::containers::tree_map::TreeMapExt;
    let mut r = Replacement::from_obj(r);
    for c in let_rec_closures.iter() {
        r = r.insert(fvar_cmp, c.to_lift().fvar_id().clone(), c.closed().clone());
    }
    r.into_obj()
}

/// `isApplicable r e`: whether `e` mentions a variable `r` replaces.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.isApplicable", boxed)]
pub fn is_applicable(r: lean_obj::Obj, e: &Expr) -> bool {
    is_applicable_r(&Replacement::from_obj(r), e)
}

/// `isApplicable r e`: some free variable of `r` occurs in `e` (`e.findExt?`, which visits each
/// shared subterm once: without that cache the walk is exponential in the sharing, 4.5x the
/// reference on tests/elab/4595_slowdown.lean).
fn is_applicable_r(r: &Replacement, e: &Expr) -> bool {
    use slean_leanobj::fx::FxHashSet;
    use slean_rt::containers::tree_map::TreeMapExt;
    fn go(r: &Replacement, e: &Expr, seen: &mut FxHashSet<usize>) -> bool {
        if !lean_types::expr_data::ExprDataApi::has_fvar(e) {
            return false;
        }
        if !seen.insert(e.as_obj().addr()) {
            return false;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => r.contains(fvar_cmp, fvar_id),
            ExprView::App { r#fn, arg } => go(r, r#fn, seen) || go(r, arg, seen),
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => go(r, binder_type, seen) || go(r, body, seen),
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => go(r, r#type, seen) || go(r, value, seen) || go(r, body, seen),
            ExprView::Mdata { expr, .. } => go(r, expr, seen),
            ExprView::Proj { r#struct, .. } => go(r, r#struct, seen),
            _ => false,
        }
    }
    go(r, e, &mut FxHashSet::default())
}

/// `Replacement.apply r e`: the replaced variables substituted.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.Replacement.apply", boxed)]
pub fn replacement_apply(r: lean_obj::Obj, e: &Expr) -> Expr {
    use slean_rt::containers::tree_map::TreeMapExt;
    let r = Replacement::from_obj(r);
    if r.size() == 1 && !is_applicable_r(&r, e) {
        return e.clone();
    }
    let (f, _scope_f) = crate::elab::scoped::scoped_fn(1, move |args| {
        let x = Expr::from_obj(args.into_iter().next().expect("a subterm"));
        match x.view() {
            ExprView::Fvar { fvar_id } => match r.get(fvar_cmp, fvar_id) {
                Some(c) => LOption::some(c.clone()).into_obj(),
                None => LOption::<Expr>::none().into_obj(),
            },
            _ => LOption::<Expr>::none().into_obj(),
        }
    });
    crate::data::util::replace_expr::expr_replace(&f.into_obj(), e)
}

/// `pushLetRecs preDefs letRecClosures kind modifiers`: a pre-definition per lifted `let rec`
/// (proofs inside definitions become theorems, data inside theorems definitions).
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.pushLetRecs", boxed, repr(x2 = u8))]
pub fn push_let_recs(
    m: &mut MetaM<'_>,
    pre_defs: LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>,
    let_rec_closures: List<LetRecClosure>,
    kind: lean_types::lean::elab::def_view::DefKind,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> R<LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>> {
    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
    use lean_types::lean::elab::def_view::DefKind;
    use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let mut out: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    for c in let_rec_closures.iter() {
        let to_lift = c.to_lift();
        let ty =
            crate::meta::closure::exports::mk_forall_e(c.local_decls().clone(), to_lift.r#type());
        let value =
            crate::meta::closure::exports::mk_lambda_e(c.local_decls().clone(), to_lift.val());
        let is_prop = |m: &mut MetaM<'_>| -> R<bool> {
            let ctx = MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(m.ctx().clone(), to_lift.lctx().clone()),
                to_lift.local_instances().clone(),
            );
            let t = to_lift.r#type().clone();
            m.with_ctx(&ctx, move |m| {
                let s = crate::meta::infer_type::exports::infer_type_imp(m, t)?;
                Ok(crate::data::vocab::expr::is_prop(&s))
            })
        };
        let k =
            match kind {
                DefKind::Def | DefKind::Instance | DefKind::Opaque | DefKind::Abbrev => {
                    if is_prop(m)? { DefKind::Theorem } else { kind }
                }
                _ if crate::elab::def_view::def_kind_is_theorem(kind) => {
                    if is_prop(m)? {
                        DefKind::Theorem
                    } else {
                        DefKind::Def
                    }
                }
                _ => kind,
            };
        if crate::elab::decl_modifiers::modifiers_is_meta(modifiers) {
            let name = to_lift.decl_name().clone();
            crate::elab::port_util::meta_modify_env(m, move |env| {
                crate::compiler_ir::compiler::meta_attr::mark_meta(env, name)
            });
        }
        let mods = modifiers
            .clone()
            .with_attrs(to_lift.attrs().clone())
            .with_doc_string_q(to_lift.doc_string_q().clone());
        out.push(PreDefinition::mk(
            c.r#ref().clone(),
            k,
            List::nil(),
            mods,
            to_lift.decl_name().clone(),
            to_lift.binders().clone(),
            Nat::from_u64(0),
            ty,
            value,
            to_lift.termination().clone(),
        ));
    }
    Ok(LArray::from_vec(out))
}

/// `withTrackingZetaDelta x` in `TermElabM`: `x` with a fresh cache, zeta-delta tracking on and
/// the recorded zeta-delta variables reset (the cache and the variables restored afterwards).
fn with_tracking_zeta_delta<T>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> R<T>) -> R<T> {
    use lean_types::lean::meta::basic::{ContextApi as MetaContextApi, StateApi as MetaStateApi};
    use slean_rt::containers::tree_set::TreeSetExt;
    // `withFreshCache`
    let cache_saved = m.inner().with_state(|s| s.cache().clone());
    let empty_cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.inner_mut().state().update(|s| s.with_cache(empty_cache));
    // `withReader (trackZetaDelta := true)`
    let ctx = MetaContextApi::with_track_zeta_delta(m.inner().ctx().clone(), true);
    let r = crate::elab::term::term_elab_m::with_meta_ctx(m, &ctx, move |m| {
        // `withResetZetaDeltaFVarIds`
        let saved = m.inner().with_state(|s| s.zeta_delta_f_var_ids().clone());
        m.inner_mut()
            .state()
            .update(|s| s.with_zeta_delta_f_var_ids(TreeSetExt::empty()));
        let r = x(m);
        m.inner_mut()
            .state()
            .update(|s| s.with_zeta_delta_f_var_ids(saved));
        r
    });
    m.inner_mut().state().update(|s| s.with_cache(cache_saved));
    r
}

/// `MutualClosure.main sectionVars mainHeaders mainFVars mainVals letRecsToLift`: the
/// pre-definitions of the mutual block (lifted `let rec`s first), with the functions' local
/// variables replaced by their closed constants.
#[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.main", boxed)]
pub fn main(
    m: &mut TermM<'_>,
    section_vars: &LArray<Expr>,
    main_headers: LArray<DefViewElabHeader>,
    main_fvars: LArray<Expr>,
    main_vals: LArray<Expr>,
    let_recs_to_lift: List<LetRecToLift>,
) -> R<LArray<lean_types::lean::elab::pre_definition::basic::PreDefinition>> {
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    let let_recs: Vec<LetRecToLift> = let_recs_to_lift.iter().cloned().collect();
    let main_fvar_ids: Vec<FVarId> = main_fvars
        .iter()
        .map(crate::data::vocab::expr::fvar_id_bang)
        .collect();
    let mut rec_fvar_ids: Vec<FVarId> = let_recs.iter().map(|t| t.fvar_id().clone()).collect();
    rec_fvar_ids.extend(main_fvar_ids.iter().cloned());
    let section_vars = section_vars.clone();
    with_tracking_zeta_delta(m, move |m| {
        let mut checked: Vec<LetRecToLift> = Vec::with_capacity(let_recs.len());
        for to_lift in let_recs {
            let ctx = MetaContextApi::with_local_instances(
                MetaContextApi::with_lctx(m.inner().ctx().clone(), to_lift.lctx().clone()),
                to_lift.local_instances().clone(),
            );
            let t = to_lift.clone();
            checked.push(crate::elab::term::term_elab_m::with_meta_ctx(
                m,
                &ctx,
                move |m| {
                    crate::meta::check::exports::check(
                        m.inner_mut(),
                        t.r#type().clone(),
                        lean_types::init::meta_types::TransparencyMode::from_repr(0),
                    )?;
                    crate::meta::check::exports::check(
                        m.inner_mut(),
                        t.val().clone(),
                        lean_types::init::meta_types::TransparencyMode::from_repr(0),
                    )?;
                    let val = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                        m.inner_mut(),
                        t.val().clone(),
                    )?;
                    let ty = crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                        m.inner_mut(),
                        t.r#type().clone(),
                    )?;
                    Ok(t.clone().with_val(val).with_type(ty))
                },
            )?);
        }
        let closures = mk_let_rec_closures(
            m,
            &section_vars,
            &LArray::from_vec(main_fvar_ids.clone()),
            &LArray::from_vec(rec_fvar_ids.clone()),
            LArray::from_vec(checked),
        )?;
        let mut vals = Vec::with_capacity(main_vals.len());
        for v in main_vals.iter() {
            vals.push(
                crate::meta::basic_misc::exports::instantiate_mvars_profiling(
                    m.inner_mut(),
                    v.clone(),
                )?,
            );
        }
        let mut headers = Vec::with_capacity(main_headers.len());
        for h in main_headers.iter() {
            headers.push(crate::elab::mutual_def::instantiate_mvars_at_header(
                m,
                h.clone(),
            )?);
        }
        let mut cs = Vec::new();
        for c in closures.iter() {
            let t = crate::elab::mutual_def::instantiate_mvars_at_let_rec_to_lift(
                m,
                c.to_lift().clone(),
            )?;
            cs.push(c.clone().with_to_lift(t));
        }
        let headers_arr = LArray::from_vec(headers);
        let r = insert_replacement_for_main_fns(
            <Replacement as slean_rt::containers::tree_map::TreeMapExt<_, _>>::empty().into_obj(),
            &section_vars,
            &headers_arr,
            &main_fvars,
        );
        let r = insert_replacement_for_let_recs(r, List::from_vec(cs.clone()));
        let vals: Vec<Expr> = vals
            .into_iter()
            .map(|v| replacement_apply(r.clone(), &v))
            .collect();
        let headers: Vec<DefViewElabHeader> = headers_arr
            .iter()
            .map(|h| {
                let data = h.to_def_view_elab_header_data().clone();
                let t = replacement_apply(r.clone(), data.r#type());
                h.clone()
                    .with_to_def_view_elab_header_data(data.with_type(t))
            })
            .collect();
        let cs: Vec<LetRecClosure> = cs
            .into_iter()
            .map(|c| {
                let t = c.to_lift().clone();
                let ty = replacement_apply(r.clone(), t.r#type());
                let val = replacement_apply(r.clone(), t.val());
                c.clone().with_to_lift(t.with_type(ty).with_val(val))
            })
            .collect();
        let headers = LArray::from_vec(headers);
        let kind = crate::elab::mutual_def::get_kind_for_let_recs(&headers);
        let mods = crate::elab::mutual_def::get_modifiers_for_let_recs(&headers);
        let pre_defs = push_let_recs(
            m.inner_mut(),
            LArray::new(),
            List::from_vec(cs),
            kind,
            &mods,
        )?;
        crate::elab::mutual_def::push_main(
            m,
            pre_defs,
            &section_vars,
            &headers,
            &LArray::from_vec(vals),
        )
    })
}

// ----- `FixPoint` (`M := ReaderT (Array FVarId) (StateM State)`) on Lean's maps: `UsedFVarsMap`
// is `FVarIdMap FVarIdSet`, a `Std.TreeMap` of `Std.TreeSet`s ordered by `Name.quickCmp`

type LFVarSet = lean_types::lean_std::data::tree_set::basic::TreeSet<FVarId>;
type LUsedFVarsMap = lean_types::lean_std::data::tree_map::basic::TreeMap<FVarId, LFVarSet>;
type FixState = lean_types::lean::elab::mutual_def::State;

fn fix_fvar_cmp(a: &FVarId, b: &FVarId) -> Ordering {
    quick_cmp(a.name(), b.name())
}

fn fix_used_map(st: &FixState) -> LUsedFVarsMap {
    use lean_types::lean::elab::mutual_def::StateApi as _;
    LUsedFVarsMap::cast_ref(st.used_f_vars_map()).clone()
}

/// `merge s₁ s₂`: `s₂`'s variables added to `s₁`, the state marked modified for each new one.
fn fix_merge(s1: LFVarSet, s2: &LFVarSet, st: FixState) -> (LFVarSet, FixState) {
    use lean_types::lean::elab::mutual_def::StateApi as _;
    use slean_rt::containers::TreeSetExt;
    s2.foldl((s1, st), |(s1, st), k| {
        if s1.contains(fix_fvar_cmp, k) {
            (s1, st)
        } else {
            (s1.insert(fix_fvar_cmp, k.clone()), st.with_modified(true))
        }
    })
}

/// `updateUsedVarsOf fvarId`: its set merged with the sets of the variables in it (read from the
/// map as it was before).
fn fix_update_used_vars_of(fvar_id: &FVarId, st: FixState) -> FixState {
    use lean_types::lean::elab::mutual_def::StateApi as _;
    use slean_rt::containers::{TreeMapExt, TreeSetExt};
    let used = fix_used_map(&st);
    let Some(fvar_ids) = used.get(fix_fvar_cmp, fvar_id).cloned() else {
        return st;
    };
    let (new, st) = fvar_ids.foldl((fvar_ids.clone(), st), |(new, st), other| {
        if lean_types::externs::init::prelude::name_beq(fvar_id.name(), other.name()) {
            return (new, st);
        }
        match used.get(fix_fvar_cmp, other) {
            None => (new, st),
            Some(other_ids) => fix_merge(new, other_ids, st),
        }
    });
    let map = fix_used_map(&st).insert(fix_fvar_cmp, fvar_id.clone(), new);
    st.with_used_f_vars_map(map.into_obj())
}

/// `fixpoint ()`: rounds of `updateUsedVarsOf` over the `let rec` variables until one changes
/// nothing.
fn fix_fixpoint(let_rec_fvar_ids: &LArray<FVarId>, st: FixState) -> FixState {
    use lean_types::lean::elab::mutual_def::StateApi as _;
    let mut st = st;
    loop {
        st = st.with_modified(false);
        for fvar_id in let_rec_fvar_ids.iter() {
            st = fix_update_used_vars_of(fvar_id, st);
        }
        if !st.modified() {
            return st;
        }
    }
}

/// Port entries of `MutualClosure.FixPoint`: the reader (the `let rec` variables) borrowed, the
/// state threaded and returned with each result (`(a, s)`).
pub mod fix_point_entries {
    use super::*;

    fn out(a: lean_obj::Obj, st: FixState) -> lean_obj::Obj {
        lean_types::Prod::<lean_obj::Obj, FixState>::new(a, st).into_obj()
    }
    fn unit() -> lean_obj::Obj {
        lean_obj::Obj::boxed(0)
    }

    /// `isModified`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.isModified",
        boxed,
        red_arg(x1)
    )]
    pub fn is_modified(_ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        let b = st.modified();
        out(lean_obj::Obj::boxed(b as usize), st)
    }
    /// `resetModified`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.resetModified",
        boxed,
        red_arg(x1)
    )]
    pub fn reset_modified(_ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        out(unit(), st.with_modified(false))
    }
    /// `markModified`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.markModified",
        boxed,
        red_arg(x1)
    )]
    pub fn mark_modified(_ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        out(unit(), st.with_modified(true))
    }
    /// `getUsedFVarsMap`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.getUsedFVarsMap",
        boxed,
        red_arg(x1)
    )]
    pub fn get_used_fvars_map(_ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        let map = st.used_f_vars_map().clone();
        out(map, st)
    }
    /// `modifyUsedFVars f`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.modifyUsedFVars",
        boxed,
        red_arg(x0, x2)
    )]
    pub fn modify_used_fvars(
        f: lean_obj::Obj,
        _ctx: &LArray<FVarId>,
        st: FixState,
    ) -> lean_obj::Obj {
        let map = lean_obj::closure::Closure::from_obj(f).into_apply1(st.used_f_vars_map().clone());
        out(unit(), st.with_used_f_vars_map(map))
    }
    /// `merge s₁ s₂`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.merge",
        boxed
    )]
    pub fn merge(s1: LFVarSet, s2: LFVarSet, _ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        let (r, st) = fix_merge(s1, &s2, st);
        out(r.into_obj(), st)
    }
    /// `updateUsedVarsOf fvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.updateUsedVarsOf",
        boxed
    )]
    pub fn update_used_vars_of(
        fvar_id: FVarId,
        _ctx: &LArray<FVarId>,
        st: FixState,
    ) -> lean_obj::Obj {
        out(unit(), fix_update_used_vars_of(&fvar_id, st))
    }
    /// `fixpoint ()`.
    #[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.MutualClosure.FixPoint.fixpoint", boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
    pub fn fixpoint(_u: lean_obj::Obj, ctx: &LArray<FVarId>, st: FixState) -> lean_obj::Obj {
        out(unit(), fix_fixpoint(ctx, st))
    }
    /// `FixPoint.run letRecFVarIds usedFVarsMap`.
    #[lean_obj::lean_export("Lean.Elab.Term.MutualClosure.FixPoint.run", boxed)]
    pub fn run(let_rec_fvar_ids: &LArray<FVarId>, used_fvars_map: lean_obj::Obj) -> lean_obj::Obj {
        let st = fix_fixpoint(let_rec_fvar_ids, FixState::mk(used_fvars_map, false));
        st.used_f_vars_map().clone()
    }
}

/// `collectUsed headers values toLift` (`StateRefT CollectFVars.State MetaM`, lean-types'
/// `CollectFVarsM`): the free variables of the headers' types, the values, and each `let rec`'s
/// type and value, collected in that order (`Expr.collectFVars`, which instantiates first).
#[lean_obj::lean_export("_private.Lean.Elab.MutualDef.0.Lean.Elab.Term.collectUsed", boxed)]
pub fn collect_used_entry(
    m: &mut lean_types::monad::CollectFVarsM<'_>,
    headers: &LArray<lean_types::lean::elab::mutual_def::DefViewElabHeader>,
    values: &LArray<Expr>,
    to_lift: List<LetRecToLift>,
) -> R<()> {
    use lean_types::lean::elab::def_view::DefViewElabHeaderDataApi as _;
    use lean_types::lean::elab::mutual_def::DefViewElabHeaderApi as _;
    for h in headers.iter() {
        crate::meta::collect_fvars::exports::expr_collect_fvars(
            m,
            h.to_def_view_elab_header_data().r#type().clone(),
        )?;
    }
    for v in values.iter() {
        crate::meta::collect_fvars::exports::expr_collect_fvars(m, v.clone())?;
    }
    for t in to_lift.iter() {
        crate::meta::collect_fvars::exports::expr_collect_fvars(m, t.r#type().clone())?;
        crate::meta::collect_fvars::exports::expr_collect_fvars(m, t.val().clone())?;
    }
    Ok(())
}
