//! `Lean.Meta.Tactic.Induction` (`Lean/Meta/Tactic/Induction.lean`): `MVarId.induction` with a
//! recursor (`mkRecursorAppPrefix`, `getMajorTypeIndices`, the subgoal loop `finalize`).

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::expr_util::app_fn_args;
use crate::meta::meta_tactic::fvar_subst;
use crate::meta::meta_tactic::names;
use crate::meta::meta_tactic::{clear, intro, revert};
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, mk_fresh_expr_synthetic_opaque_mvar, mk_tactic_ex_msg,
    throw_error, throw_tactic_ex,
};
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::recursor_info::{RecursorInfo, RecursorUnivLevelPosView};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::induction::{
    AltVarNames, AltVarNamesApi, InductionSubgoal, InductionSubgoalApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();
static TRACE_INDUCTION: LeanStatic<Name> = LeanStatic::new();
static ERR_PROP_REC_LARGE_ELIM: LeanStatic<Name> = LeanStatic::new();
static MSG_ILL_FORMED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_INST: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NOT_C: LeanStatic<MessageData> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_INDUCTION.set(names::simple("induction"));
    NAME_X.set(names::simple("x"));
    TRACE_INDUCTION.set(dotted(&["Meta", "Tactic", "induction"]));
    ERR_PROP_REC_LARGE_ELIM.set(dotted(&["lean", "propRecLargeElim"]));
    MSG_ILL_FORMED.set(calls::string_to_message_data("ill-formed recursor"));
    MSG_INST.set(calls::string_to_message_data(
        "failed to generate type class instance parameter",
    ));
    MSG_NOT_C.set(calls::string_to_message_data(
        "major premise is not of the form (C ...)",
    ));
}

fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

/// `getTargetArity e`: the binders of `e`, looking through metadata and head-beta redexes.
fn get_target_arity(e: &Expr) -> usize {
    match e.view() {
        ExprView::Mdata { expr, .. } => get_target_arity(expr),
        ExprView::ForallE { body, .. } => get_target_arity(body) + 1,
        _ => {
            if crate::data::vocab::expr2::is_head_beta_target_fn(false, e) {
                get_target_arity(&calls::head_beta(e.clone()))
            } else {
                0
            }
        }
    }
}

/// `addRecParams mvarId majorTypeArgs paramsPos recursor`.
fn add_rec_params(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    major_type_args: &[Expr],
    params_pos: &List<lean_types::Option<Nat>>,
    mut recursor: Expr,
) -> MetaResult<Expr> {
    for pos in params_pos.iter() {
        match pos.get() {
            Some(p) => {
                let p = small(p);
                if p < major_type_args.len() {
                    recursor = Expr::app(recursor, major_type_args[p].clone());
                } else {
                    return throw_tactic_ex(
                        m,
                        NAME_INDUCTION.get(),
                        mvar_id,
                        Some(MSG_ILL_FORMED.get()),
                    );
                }
            }
            None => {
                let ty = m.infer_type(recursor.clone())?;
                let ty = crate::meta::meta_basic::exports::whnf_forall(m, ty)?;
                let ExprView::ForallE { binder_type, .. } = ty.view() else {
                    return throw_tactic_ex(
                        m,
                        NAME_INDUCTION.get(),
                        mvar_id,
                        Some(MSG_ILL_FORMED.get()),
                    );
                };
                let d = binder_type.clone();
                let param = lean_obj::except::try_catch(
                    m,
                    |m| calls::synth_instance(m, d),
                    |m, _| throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(MSG_INST.get())),
                )?;
                recursor = Expr::app(recursor, param);
            }
        }
    }
    Ok(recursor)
}

/// `getTypeBody mvarId type x`: the body of the `∀` `type` instantiated with `x`.
fn get_type_body(m: &mut MetaM<'_>, mvar_id: &MVarId, ty: Expr, x: &Expr) -> MetaResult<Expr> {
    let ty = crate::meta::meta_basic::exports::whnf_forall(m, ty)?;
    match ty.view() {
        ExprView::ForallE { body, .. } => Ok(calls::instantiate1(body, x)),
        _ => throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(MSG_ILL_FORMED.get())),
    }
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

struct RecInfo {
    recursor_name: Name,
    type_name: Name,
    univ_level_pos: List<lean_types::lean::meta::recursor_info::RecursorUnivLevelPos>,
    dep_elim: bool,
    num_args: usize,
    params_pos: List<lean_types::Option<Nat>>,
    num_minors: usize,
}

impl RecInfo {
    fn of(info: &RecursorInfo) -> RecInfo {
        let v = info.view();
        RecInfo {
            recursor_name: v.recursor_name.clone(),
            type_name: v.type_name.clone(),
            univ_level_pos: v.univ_level_pos.clone(),
            dep_elim: v.dep_elim,
            num_args: small(v.num_args),
            params_pos: v.params_pos.clone(),
            num_minors: v.produce_motive.iter().count(),
        }
    }

    /// `firstIndexPos`: `majorPos - numIndices`.
    fn first_index_pos(info: &RecursorInfo) -> usize {
        let v = info.view();
        small(v.major_pos).saturating_sub(v.indices_pos.iter().count())
    }
}

/// `finalize mvarId givenNames recursorInfo reverted major indices baseSubst recursor`: applies
/// the recursor's remaining arguments, one new goal per minor premise.
#[allow(clippy::too_many_arguments)]
fn finalize(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    given_names: &[AltVarNames],
    info: &RecursorInfo,
    reverted: &[FVarId],
    major: &Expr,
    indices: &[Expr],
    base_subst: &FVarSubst,
    recursor: Expr,
) -> MetaResult<Vec<InductionSubgoal>> {
    let ri = RecInfo::of(info);
    let first_index_pos = RecInfo::first_index_pos(info);
    let target = get_type(m, mvar_id)?;
    let initial_arity = get_target_arity(&target);
    let mut recursor_type = m.infer_type(recursor.clone())?;
    let mut recursor = recursor;
    let mut pos = ri.params_pos.iter().count() + 1;
    let mut minor_idx = 0;
    let mut consumed_major = false;
    let mut subgoals: Vec<InductionSubgoal> = Vec::new();
    loop {
        recursor_type = crate::meta::meta_basic::exports::whnf_forall(m, recursor_type)?;
        let is_forall = matches!(recursor_type.view(), ExprView::ForallE { .. });
        if !(is_forall && pos < ri.num_args) {
            break;
        }
        if pos == first_index_pos {
            for index in indices {
                recursor = Expr::app(recursor, index.clone());
                recursor_type = get_type_body(m, mvar_id, recursor_type, index)?;
            }
            recursor = Expr::app(recursor, major.clone());
            recursor_type = get_type_body(m, mvar_id, recursor_type, major)?;
            consumed_major = true;
            pos += 1 + indices.len();
            continue;
        }
        // A minor premise.
        let tag = get_tag(m, mvar_id)?;
        if minor_idx >= ri.num_minors {
            return throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(MSG_ILL_FORMED.get()));
        }
        let ExprView::ForallE {
            binder_name,
            binder_type,
            binder_info,
            ..
        } = recursor_type.view()
        else {
            unreachable!("a forall");
        };
        let d = calls::head_beta(binder_type.clone());
        let tag2 = if ri.num_minors == 1 {
            tag
        } else {
            calls::name_append(&tag, &calls::erase_macro_scopes(binder_name))
        };
        if binder_info == BinderInfo::InstImplicit && given_names.is_empty() {
            match calls::synth_instance_q(m, d.clone())? {
                Some(inst) => {
                    recursor = Expr::app(recursor, inst.clone());
                    recursor_type = get_type_body(m, mvar_id, recursor_type.clone(), &inst)?;
                    pos += 1;
                    minor_idx += 1;
                    continue;
                }
                None => {
                    let mvar = mk_fresh_expr_synthetic_opaque_mvar(m, d, tag2)?;
                    recursor = Expr::app(recursor, mvar.clone());
                    recursor_type = get_type_body(m, mvar_id, recursor_type.clone(), &mvar)?;
                    subgoals.push(InductionSubgoal::mk(
                        mvar_id_of(&mvar),
                        LArray::new(),
                        fvar_subst::empty(),
                    ));
                    pos += 1;
                    minor_idx += 1;
                    continue;
                }
            }
        }
        let arity = get_target_arity(&d);
        if arity < initial_arity {
            return throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(MSG_ILL_FORMED.get()));
        }
        let nparams = arity - initial_arity;
        let nextra = reverted.len() - indices.len() - 1;
        let minor_given = given_names
            .get(minor_idx)
            .cloned()
            .unwrap_or_else(|| AltVarNames::mk(false, List::nil()));
        let mvar = mk_fresh_expr_synthetic_opaque_mvar(m, d, tag2)?;
        recursor = Expr::app(recursor, mvar.clone());
        recursor_type = get_type_body(m, mvar_id, recursor_type.clone(), &mvar)?;
        let major_fvar = fvar_id_of(major);
        trace(m, TRACE_INDUCTION.get(), || {
            m!(
                "name of major premise: ",
                lean_types::lean::expr::FVarIdApi::name(&major_fvar).clone()
            )
        })?;
        let g = clear::try_clear(m, &mvar_id_of(&mvar), &major_fvar)?;
        let (fields, g) = intro::intro_n(
            m,
            &g,
            nparams,
            minor_given.var_names().clone(),
            !minor_given.explicit(),
        )?;
        let (extra, g) = intro::intro_np(m, &g, nextra)?;
        let mut subst = base_subst.clone();
        for (i, r) in reverted.iter().enumerate() {
            if i < indices.len() + 1 {
                continue;
            }
            let new_fvar = extra[i - indices.len() - 1].clone();
            subst = fvar_subst::insert(subst, r.clone(), Expr::fvar(new_fvar));
        }
        let fields: Vec<Expr> = fields.into_iter().map(Expr::fvar).collect();
        subgoals.push(InductionSubgoal::mk(g, LArray::from_vec(fields), subst));
        pos += 1;
        minor_idx += 1;
    }
    if !consumed_major {
        return throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(MSG_ILL_FORMED.get()));
    }
    calls::assign(m, mvar_id, recursor);
    let n = subgoals.len();
    trace(m, TRACE_INDUCTION.get(), || {
        m!("finalize loop is done, ", n, " subgoals")
    })?;
    Ok(subgoals)
}

fn throw_unexpected_major_type<T>(
    m: &mut MetaM<'_>,
    tactic_name: &Name,
    mvar_id: &MVarId,
    major_type: &Expr,
) -> MetaResult<T> {
    let msg = m!("unexpected major premise type", indent_expr(major_type));
    throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg))
}

/// `getMajorTypeIndices mvarId tacticName recursorInfo majorType`: the index arguments of the
/// major premise's type, each a free variable occurring once and not in earlier arguments.
pub fn get_major_type_indices(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    tactic_name: &Name,
    info: &RecursorInfo,
    major_type: &Expr,
) -> MetaResult<Vec<Expr>> {
    let (_, args) = app_fn_args(major_type);
    let indices_pos: Vec<usize> = info.view().indices_pos.iter().map(small).collect();
    let mut out = Vec::new();
    for &idx_pos in &indices_pos {
        if idx_pos >= args.len() {
            let msg = m!("major premise type is ill-formed", indent_expr(major_type));
            return throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg));
        }
        let idx = args[idx_pos].clone();
        let ExprView::Fvar { fvar_id: idx_fvar } = idx.view() else {
            let msg = m!(
                "major premise type index ",
                idx.clone(),
                " is not a variable",
                indent_expr(major_type)
            );
            return throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg));
        };
        let idx_fvar = idx_fvar.clone();
        for (i, arg) in args.iter().enumerate() {
            if i != idx_pos && calls::expr_eqv(arg, &idx) {
                let msg = m!(
                    "'",
                    idx.clone(),
                    "' is an index in major premise, but it occurs more than once",
                    indent_expr(major_type)
                );
                return throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg));
            }
            if i < idx_pos && calls::expr_depends_on(m, arg, &idx_fvar)? {
                let msg = m!(
                    "'",
                    idx.clone(),
                    "' is an index in major premise, but it occurs in previous arguments",
                    indent_expr(major_type)
                );
                return throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg));
            }
            if i > idx_pos && indices_pos.contains(&i) {
                if let ExprView::Fvar { fvar_id: arg_fvar } = arg.view() {
                    let idx_decl = m.get_fvar_decl(&idx_fvar)?;
                    if calls::local_decl_depends_on(m, &idx_decl, arg_fvar)? {
                        let msg = m!(
                            "'",
                            idx.clone(),
                            "' is an index in major premise, but it depends on index occurring at position #",
                            i + 1
                        );
                        return throw_tactic_ex(m, tactic_name, mvar_id, Some(&msg));
                    }
                }
            }
        }
        out.push(idx);
    }
    Ok(out)
}

/// `mkRecursorAppPrefix mvarId tacticName majorFVarId recursorInfo indices`: the recursor applied
/// to its universe levels, parameters and motive (the target abstracted over the indices and,
/// for dependent elimination, the major premise).
pub fn mk_recursor_app_prefix(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    tactic_name: &Name,
    major_fvar_id: &FVarId,
    info: &RecursorInfo,
    indices: &[Expr],
) -> MetaResult<Expr> {
    let ri = RecInfo::of(info);
    let major = Expr::fvar(major_fvar_id.clone());
    let target = get_type(m, mvar_id)?;
    let target_level = calls::get_level(m, target.clone())?;
    let target_level = crate::meta::meta_basic::exports::normalize_level(m, target_level)?;
    let major_decl = m.get_fvar_decl(major_fvar_id)?;
    let major_decl_type = decl_type(&major_decl);
    let Some(major_type) =
        crate::meta::whnf::exports::whnf_until(m, major_decl_type.clone(), &ri.type_name)?
            .get()
            .cloned()
    else {
        return throw_unexpected_major_type(m, tactic_name, mvar_id, &major_decl_type);
    };
    let (f, args) = app_fn_args(&major_type);
    let ExprView::Const { us, .. } = f.view() else {
        return throw_tactic_ex(m, tactic_name, mvar_id, Some(MSG_NOT_C.get()));
    };
    let fn_levels: Vec<_> = us.iter().cloned().collect();
    let mut levels = Vec::new();
    let mut found_target_level = false;
    for p in ri.univ_level_pos.iter() {
        match p.view() {
            RecursorUnivLevelPosView::Motive => {
                levels.push(target_level.clone());
                found_target_level = true;
            }
            RecursorUnivLevelPosView::MajorType { idx } => {
                let idx = small(idx);
                if idx >= fn_levels.len() {
                    return throw_tactic_ex(m, tactic_name, mvar_id, Some(MSG_ILL_FORMED.get()));
                }
                levels.push(fn_levels[idx].clone());
            }
            _ => unreachable!(),
        }
    }
    if !found_target_level && !calls::level_is_zero(&target_level) {
        let msg = m!(
            "recursor `",
            ri.recursor_name.clone(),
            "` can only eliminate into `Prop`"
        );
        let msg = mk_tactic_ex_msg(tactic_name, mvar_id, &msg);
        let msg = crate::data::vocab::message::tag_with_error_name(
            msg,
            ERR_PROP_REC_LARGE_ELIM.get().clone(),
        );
        return throw_error(m, msg);
    }
    let recursor = Expr::r#const(ri.recursor_name.clone(), List::from_vec(levels));
    let recursor = add_rec_params(m, mvar_id, &args, &ri.params_pos, recursor)?;
    let motive = if ri.dep_elim {
        let major_ty = m.infer_type(major.clone())?;
        // `motive.abstractM #[major]`: `MetavarContext.abstractRange`, whose `elimMVarDeps`
        // replaces a metavariable whose context holds `major` by a fresh one applied to it.
        let body = crate::meta::binding::exports::abstract_m(
            m,
            target,
            &LArray::from_vec(vec![major.clone()]),
        )?;
        Expr::lam(NAME_X.get().clone(), major_ty, body, BinderInfo::Default)
    } else {
        target
    };
    let motive = calls::mk_lambda_fvars(m, indices, motive)?;
    Ok(Expr::app(recursor, motive))
}

fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

/// `mvarId.induction majorFVarId recursorName givenNames`.
pub fn induction(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    major_fvar_id: &FVarId,
    recursor_name: &Name,
    given_names: &[AltVarNames],
) -> MetaResult<Vec<InductionSubgoal>> {
    m.with_mvar_context(mvar_id, |m| {
        trace(m, TRACE_INDUCTION.get(), || {
            m!("initial\n", MessageData::of_goal(mvar_id.clone()))
        })?;
        check_not_assigned(m, mvar_id, NAME_INDUCTION.get())?;
        let major_decl = m.get_fvar_decl(major_fvar_id)?;
        let major_decl_type = decl_type(&major_decl);
        let info = crate::meta::recursor_info::exports::mk_recursor_info(
            m,
            recursor_name.clone(),
            lean_types::Option::none(),
        )?;
        let ri = RecInfo::of(&info);
        let Some(major_type) =
            crate::meta::whnf::exports::whnf_until(m, major_decl_type.clone(), &ri.type_name)?
                .get()
                .cloned()
        else {
            return throw_unexpected_major_type(m, NAME_INDUCTION.get(), mvar_id, &major_decl_type);
        };
        let (_, args) = app_fn_args(&major_type);
        for p in ri.params_pos.iter() {
            if let Some(p) = p.get() {
                if small(p) >= args.len() {
                    let msg = m!("major premise type is ill-formed", indent_expr(&major_type));
                    return throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(&msg));
                }
            }
        }
        let indices = get_major_type_indices(m, mvar_id, NAME_INDUCTION.get(), &info, &major_type)?;
        let target = get_type(m, mvar_id)?;
        if !ri.dep_elim && calls::expr_depends_on(m, &target, major_fvar_id)? {
            let msg = m!(
                "recursor '",
                recursor_name.clone(),
                "' does not support dependent elimination, but conclusion depends on major premise"
            );
            return throw_tactic_ex(m, NAME_INDUCTION.get(), mvar_id, Some(&msg));
        }
        // Revert the indices and the major premise (keeping their order), then reintroduce them.
        let mut to_revert: Vec<FVarId> = indices.iter().map(fvar_id_of).collect();
        to_revert.push(major_fvar_id.clone());
        let (reverted, g) = revert::revert(m, mvar_id, &to_revert, true, false)?;
        let (indices2, g) = intro::intro_np(m, &g, indices.len())?;
        let (major2, g) = intro::intro1p(m, &g)?;
        let mut base_subst = fvar_subst::insert(
            fvar_subst::empty(),
            major_fvar_id.clone(),
            Expr::fvar(major2.clone()),
        );
        for (i, index) in indices.iter().enumerate() {
            base_subst = fvar_subst::insert(
                base_subst,
                fvar_id_of(index),
                Expr::fvar(indices2[i].clone()),
            );
        }
        trace(m, TRACE_INDUCTION.get(), || {
            m!("after revert&intro\n", MessageData::of_goal(g.clone()))
        })?;
        let indices: Vec<Expr> = indices2.into_iter().map(Expr::fvar).collect();
        let major = Expr::fvar(major2.clone());
        m.with_mvar_context(&g, |m| {
            let recursor =
                mk_recursor_app_prefix(m, &g, NAME_INDUCTION.get(), &major2, &info, &indices)?;
            finalize(
                m,
                &g,
                given_names,
                &info,
                &reverted,
                &major,
                &indices,
                &base_subst,
                recursor,
            )
        })
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getMajorTypeIndices", boxed)]
    pub fn get_major_type_indices(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        tactic_name: Name,
        info: RecursorInfo,
        major_type: Expr,
    ) -> MetaResult<LArray<Expr>> {
        let r = super::get_major_type_indices(m, &mvar_id, &tactic_name, &info, &major_type)?;
        Ok(LArray::from_vec(r))
    }

    #[lean_obj::lean_export("Lean.Meta.mkRecursorAppPrefix", boxed)]
    pub fn mk_recursor_app_prefix(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        tactic_name: Name,
        major_fvar_id: FVarId,
        info: RecursorInfo,
        indices: &LArray<Expr>,
    ) -> MetaResult<Expr> {
        let indices: Vec<Expr> = indices.iter().cloned().collect();
        super::mk_recursor_app_prefix(m, &mvar_id, &tactic_name, &major_fvar_id, &info, &indices)
    }

    #[lean_obj::lean_export("Lean.MVarId.induction", boxed)]
    pub fn induction(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        major_fvar_id: FVarId,
        recursor_name: Name,
        given_names: LArray<AltVarNames>,
    ) -> MetaResult<LArray<InductionSubgoal>> {
        let given: Vec<AltVarNames> = given_names.iter().cloned().collect();
        let r = super::induction(m, &mvar_id, &major_fvar_id, &recursor_name, &given)?;
        Ok(LArray::from_vec(r))
    }
}
