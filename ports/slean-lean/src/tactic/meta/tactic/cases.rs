//! `Lean.Meta.Tactic.Cases` (`Lean/Meta/Tactic/Cases.lean`): `cases` (index generalization,
//! `casesOn` through `induction`, unification of the index equations), `casesRec`, `casesAnd`,
//! `substEqs`, `byCases` and `byCasesDec`.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::expr_util::{app_fn_args, mk_app_n};
use crate::tactic::meta::tactic::fvar_subst;
use crate::tactic::meta::tactic::induction::induction;
use crate::tactic::meta::tactic::unify_eq::unify_eq_q;
use crate::tactic::meta::tactic::util::{
    check_not_assigned, ensure_at_most_one, exactly_one, get_tag, get_type,
    mk_fresh_expr_synthetic_opaque_mvar, saturate, throw_error, throw_nested_tactic_ex,
    throw_tactic_ex,
};
use crate::tactic::meta::tactic::{clear, intro};
use crate::tactic::names;
use lean_obj::{LArray, LeanStatic, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::level::Level;
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::cases::{
    ByCasesSubgoal, ByCasesSubgoalApi, CasesSubgoal, CasesSubgoalApi, GeneralizeIndicesSubgoal,
    GeneralizeIndicesSubgoalApi,
};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::lean::meta::tactic::induction::{
    AltVarNames, InductionSubgoal, InductionSubgoalApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_CASES: LeanStatic<Name> = LeanStatic::new();
static NAME_GENERALIZE_TARGETS: LeanStatic<Name> = LeanStatic::new();
static NAME_GENERALIZE_INDICES: LeanStatic<Name> = LeanStatic::new();
static NAME_BY_CASES: LeanStatic<Name> = LeanStatic::new();
static NAME_H: LeanStatic<Name> = LeanStatic::new();
static NAME_X: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ: LeanStatic<Name> = LeanStatic::new();
static NAME_EQ_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_HEQ_REFL: LeanStatic<Name> = LeanStatic::new();
static NAME_AND: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_CASES_AUX_ON: LeanStatic<Name> = LeanStatic::new();
static NAME_NAT_HAS_NOT_BIT: LeanStatic<Name> = LeanStatic::new();
static NAME_IS_TRUE: LeanStatic<Name> = LeanStatic::new();
static NAME_IS_FALSE: LeanStatic<Name> = LeanStatic::new();
static NAME_CLASSICAL_BY_CASES: LeanStatic<Name> = LeanStatic::new();
static NAME_DITE: LeanStatic<Name> = LeanStatic::new();
static TRACE_CASES: LeanStatic<Name> = LeanStatic::new();
static MSG_IND_EXPECTED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_INDEXED_EXPECTED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_ILL_FORMED: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NOT_APPLICABLE: LeanStatic<MessageData> = LeanStatic::new();
static MSG_NOT_PROP: LeanStatic<MessageData> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_CASES.set(names::simple("cases"));
    NAME_GENERALIZE_TARGETS.set(names::simple("generalizeTargets"));
    NAME_GENERALIZE_INDICES.set(names::simple("generalizeIndices"));
    NAME_BY_CASES.set(names::simple("byCases"));
    NAME_H.set(names::simple("h"));
    NAME_X.set(names::simple("x"));
    NAME_EQ.set(names::simple("Eq"));
    NAME_HEQ.set(names::simple("HEq"));
    NAME_EQ_REFL.set(dotted(&["Eq", "refl"]));
    NAME_HEQ_REFL.set(dotted(&["HEq", "refl"]));
    NAME_AND.set(names::simple("And"));
    NAME_NAT.set(names::simple("Nat"));
    NAME_NAT_CASES_AUX_ON.set(dotted(&["Nat", "casesAuxOn"]));
    NAME_NAT_HAS_NOT_BIT.set(dotted(&["Lean", "HasNotBit"]));
    NAME_IS_TRUE.set(names::simple("isTrue"));
    NAME_IS_FALSE.set(names::simple("isFalse"));
    NAME_CLASSICAL_BY_CASES.set(dotted(&["Classical", "byCases"]));
    NAME_DITE.set(names::simple("dite"));
    TRACE_CASES.set(dotted(&["Meta", "Tactic", "cases"]));
    MSG_IND_EXPECTED.set(calls::string_to_message_data("inductive type expected"));
    MSG_INDEXED_EXPECTED.set(calls::string_to_message_data(
        "indexed inductive type expected",
    ));
    MSG_ILL_FORMED.set(calls::string_to_message_data(
        "ill-formed inductive datatype",
    ));
    MSG_NOT_APPLICABLE.set(calls::string_to_message_data(
        "not applicable to the given hypothesis",
    ));
    MSG_NOT_PROP.set(calls::string_to_message_data("Goal is not a proposition"));
}

fn small(n: &Nat) -> usize {
    n.to_small().unwrap_or(usize::MAX)
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

fn fvar_id_of(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => unreachable!("a free variable"),
    }
}

fn decl_parts(d: &LocalDecl) -> (FVarId, Name, Expr) {
    match d.view() {
        LocalDeclView::Cdecl {
            fvar_id,
            user_name,
            r#type,
            ..
        }
        | LocalDeclView::Ldecl {
            fvar_id,
            user_name,
            r#type,
            ..
        } => (fvar_id.clone(), user_name.clone(), r#type.clone()),
        _ => unreachable!(),
    }
}

fn whnf_d(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    m.with_transparency(TransparencyMode::Default, |m| m.whnf(e))
}

/// `matchConstInduct f`: the inductive and universe levels of a constant head `f`.
pub(crate) fn match_const_induct(
    m: &mut MetaM<'_>,
    f: &Expr,
) -> MetaResult<Option<(InductiveVal, List<Level>)>> {
    let ExprView::Const { decl_name, us } = f.view() else {
        return Ok(None);
    };
    let us = us.clone();
    // `matchConstInduct` (MonadEnv): `env.find?`, whatever the transparency.
    let info = crate::env::environment::find_q(m.env(), decl_name.clone(), false);
    Ok(match info.get().map(|i| i.view()) {
        Some(ConstantInfoView::InductInfo { val }) => Some((val.clone(), us)),
        _ => None,
    })
}

/// `getInductiveUniverseAndParams type`.
pub fn get_inductive_universe_and_params(
    m: &mut MetaM<'_>,
    ty: Expr,
) -> MetaResult<(List<Level>, Vec<Expr>)> {
    let ty = whnf_d(m, ty)?;
    let (f, args) = app_fn_args(&ty);
    let Some((val, us)) = match_const_induct(m, &f)? else {
        let msg = m!(
            "Failed to compile pattern matching: Expected an inductive type, but found",
            indent_expr(&ty)
        );
        return throw_error(m, msg);
    };
    let n = small(val.view().num_params).min(args.len());
    Ok((us, args[..n].to_vec()))
}

/// `mkEqAndProof lhs rhs`: `lhs = rhs` and `Eq.refl lhs`, or `HEq` when the types differ.
fn mk_eq_and_proof(m: &mut MetaM<'_>, lhs: Expr, rhs: Expr) -> MetaResult<(Expr, Expr)> {
    let lhs_type = m.infer_type(lhs.clone())?;
    let rhs_type = m.infer_type(rhs.clone())?;
    let u = calls::get_level(m, lhs_type.clone())?;
    let us = List::cons(u, List::nil());
    if m.is_def_eq(lhs_type.clone(), rhs_type.clone())? {
        let eq = Expr::r#const(NAME_EQ.get().clone(), us.clone());
        let refl = Expr::r#const(NAME_EQ_REFL.get().clone(), us);
        Ok((
            mk_app_n(eq, vec![lhs_type.clone(), lhs.clone(), rhs]),
            mk_app_n(refl, vec![lhs_type, lhs]),
        ))
    } else {
        let heq = Expr::r#const(NAME_HEQ.get().clone(), us.clone());
        let refl = Expr::r#const(NAME_HEQ_REFL.get().clone(), us);
        Ok((
            mk_app_n(heq, vec![lhs_type.clone(), lhs.clone(), rhs_type, rhs]),
            mk_app_n(refl, vec![lhs_type, lhs]),
        ))
    }
}

/// `withNewEqs targets targetsNew k`: `k` under local equations `h : targets[i] = targetsNew[i]`
/// (or `HEq`), given them and their reflexivity proofs.
pub fn with_new_eqs<R>(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    targets_new: &[Expr],
    k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    fn go<R>(
        m: &mut MetaM<'_>,
        i: usize,
        targets: &[Expr],
        targets_new: &[Expr],
        eqs: Vec<Expr>,
        refls: Vec<Expr>,
        k: &mut dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        if i < targets.len() {
            let tn = targets_new
                .get(i)
                .cloned()
                .unwrap_or_else(calls::default_expr);
            let (eq_type, refl) = mk_eq_and_proof(m, targets[i].clone(), tn)?;
            m.with_local_decl(
                NAME_H.get().clone(),
                BinderInfo::Default,
                eq_type,
                |m, eq| {
                    let mut eqs = eqs;
                    let mut refls = refls;
                    eqs.push(eq);
                    refls.push(refl);
                    go(m, i + 1, targets, targets_new, eqs, refls, k)
                },
            )
        } else {
            k(m, eqs, refls)
        }
    }
    go(m, 0, targets, targets_new, Vec::new(), Vec::new(), k)
}

/// `generalizeTargetsEq mvarId motiveType targets`.
pub fn generalize_targets_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    motive_type: Expr,
    targets: &[Expr],
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        check_not_assigned(m, mvar_id, NAME_GENERALIZE_TARGETS.get())?;
        let (type_new, eq_refls) =
            m.forall_telescope_reducing(motive_type, false, false, |m, targets_new, _| {
                if targets_new.len() < targets.len() {
                    let msg = m!(
                        "Invalid number of targets: ",
                        targets.len(),
                        " targets provided, but motive only takes ",
                        targets_new.len()
                    );
                    return throw_error(m, msg);
                }
                let atomic: Vec<Expr> = targets_new[..targets.len()].to_vec();
                with_new_eqs(m, targets, &atomic, &mut |m, eqs, refls| {
                    let ty = get_type(m, mvar_id)?;
                    let ty = calls::mk_forall_fvars(m, &eqs, ty)?;
                    let ty = calls::mk_forall_fvars(m, &atomic, ty)?;
                    Ok((ty, refls))
                })
            })?;
        let tag = get_tag(m, mvar_id)?;
        let mvar_new = mk_fresh_expr_synthetic_opaque_mvar(m, type_new, tag)?;
        let app = mk_app_n(mk_app_n(mvar_new.clone(), targets.to_vec()), eq_refls);
        calls::assign(m, mvar_id, app);
        Ok(mvar_id_of(&mvar_new))
    })
}

/// `generalizeIndices' mvarId e varName?`: the goal `j' : J, h' : I A j' ⊢ j == j' → e == h' → T`
/// for `e : I A j`.
pub fn generalize_indices_prime(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    e: &Expr,
    var_name: Option<Name>,
) -> MetaResult<GeneralizeIndicesSubgoal> {
    m.with_mvar_context(mvar_id, |m| {
        let lctx = m.lctx().clone();
        let local_insts = m.local_instances().clone();
        check_not_assigned(m, mvar_id, NAME_GENERALIZE_INDICES.get())?;
        let ty = m.infer_type(e.clone())?;
        let ty = whnf_d(m, ty)?;
        let (f, args) = app_fn_args(&ty);
        let Some((val, _)) = match_const_induct(m, &f)? else {
            return throw_tactic_ex(
                m,
                NAME_GENERALIZE_INDICES.get(),
                mvar_id,
                Some(MSG_IND_EXPECTED.get()),
            );
        };
        let num_indices = small(val.view().num_indices);
        let num_params = small(val.view().num_params);
        if num_indices == 0 {
            return throw_tactic_ex(
                m,
                NAME_GENERALIZE_INDICES.get(),
                mvar_id,
                Some(MSG_INDEXED_EXPECTED.get()),
            );
        }
        if args.len() != num_indices + num_params {
            return throw_tactic_ex(
                m,
                NAME_GENERALIZE_INDICES.get(),
                mvar_id,
                Some(MSG_ILL_FORMED.get()),
            );
        }
        let indices: Vec<Expr> = args[args.len() - num_indices..].to_vec();
        let ia = mk_app_n(f.clone(), args[..num_params].to_vec());
        let ia_type = m.infer_type(ia.clone())?;
        m.forall_telescope_reducing(ia_type, false, false, |m, new_indices, _| {
            let new_type = mk_app_n(ia.clone(), new_indices.to_vec());
            let var_name = match var_name.clone() {
                Some(n) => n,
                None => calls::mk_fresh_user_name(m, NAME_X.get().clone())?,
            };
            m.with_local_decl(var_name, BinderInfo::Default, new_type, |m, h2| {
                with_new_eqs(m, &indices, new_indices, &mut |m, new_eqs, new_refls| {
                    let (new_eq_type, new_refl) = mk_eq_and_proof(m, e.clone(), h2.clone())?;
                    let mut new_refls = new_refls;
                    new_refls.push(new_refl);
                    m.with_local_decl(
                        NAME_H.get().clone(),
                        BinderInfo::Default,
                        new_eq_type,
                        |m, new_eq| {
                            let mut new_eqs = new_eqs.clone();
                            new_eqs.push(new_eq);
                            let target = get_type(m, mvar_id)?;
                            let tag = get_tag(m, mvar_id)?;
                            let aux = calls::mk_forall_fvars(m, &new_eqs, target)?;
                            let aux = calls::mk_forall_fvars(m, std::slice::from_ref(&h2), aux)?;
                            let aux = calls::mk_forall_fvars(m, new_indices, aux)?;
                            let new_mvar = calls::mk_fresh_expr_mvar_at(
                                m,
                                lctx.clone(),
                                local_insts.clone(),
                                aux,
                                lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                                tag,
                            )?;
                            let app = mk_app_n(
                                Expr::app(mk_app_n(new_mvar.clone(), indices.clone()), e.clone()),
                                new_refls.clone(),
                            );
                            calls::assign(m, mvar_id, app);
                            let (indices_fvar_ids, g) =
                                intro::intro_np(m, &mvar_id_of(&new_mvar), new_indices.len())?;
                            let (fvar_id, g) = intro::intro1p(m, &g)?;
                            Ok(GeneralizeIndicesSubgoal::mk(
                                g,
                                LArray::from_vec(indices_fvar_ids),
                                fvar_id,
                                Nat::small(new_eqs.len()),
                            ))
                        },
                    )
                })
            })
        })
    })
}

/// `generalizeIndices mvarId fvarId`.
pub fn generalize_indices(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
) -> MetaResult<GeneralizeIndicesSubgoal> {
    m.with_mvar_context(mvar_id, |m| {
        let d = m.get_fvar_decl(fvar_id)?;
        let (f, user_name, _) = decl_parts(&d);
        generalize_indices_prime(m, mvar_id, &Expr::fvar(f), Some(user_name))
    })
}

/// `Cases.Context`.
struct Context {
    inductive_val: InductiveVal,
    major_decl: LocalDecl,
    major_type_indices: Vec<Expr>,
}

/// `mkCasesContext? majorFVarId`.
fn mk_cases_context_q(m: &mut MetaM<'_>, major_fvar_id: &FVarId) -> MetaResult<Option<Context>> {
    let env = m.env();
    let contains = |n: &Name| crate::env::environment::contains(env.clone(), n.clone(), true);
    if !contains(NAME_EQ.get()) || !contains(NAME_HEQ.get()) {
        return Ok(None);
    }
    let major_decl = m.get_fvar_decl(major_fvar_id)?;
    let (_, _, ty) = decl_parts(&major_decl);
    let major_type = m.whnf(ty)?;
    let (f, args) = app_fn_args(&major_type);
    let Some((ival, _)) = match_const_induct(m, &f)? else {
        return Ok(None);
    };
    let num_indices = small(ival.view().num_indices);
    let num_params = small(ival.view().num_params);
    if args.len() != num_indices + num_params {
        return Ok(None);
    }
    let ival_name = ival.view().to_constant_val.view().name.clone();
    if !contains(&crate::core::aux_recursor::mk_cases_on_name(ival_name)) {
        return Ok(None);
    }
    let indices = args[args.len() - num_indices..].to_vec();
    Ok(Some(Context {
        inductive_val: ival,
        major_decl,
        major_type_indices: indices,
    }))
}

/// `hasIndepIndices ctx`: no indices, or distinct free variables nothing else depends on.
fn has_indep_indices(m: &mut MetaM<'_>, ctx: &Context) -> MetaResult<bool> {
    let idx = &ctx.major_type_indices;
    if idx.is_empty() {
        return Ok(true);
    }
    if idx
        .iter()
        .any(|i| !matches!(i.view(), ExprView::Fvar { .. }))
    {
        return Ok(false);
    }
    for i in 0..idx.len() {
        for j in 0..i {
            if calls::expr_eqv(&idx[i], &idx[j]) {
                return Ok(false);
            }
        }
    }
    let index_fvars: Vec<FVarId> = idx.iter().map(fvar_id_of).collect();
    let (major_fvar, _, _) = decl_parts(&ctx.major_decl);
    let lctx = m.lctx().clone();
    for d in calls::lctx_decls(&lctx) {
        let (f, _, _) = decl_parts(&d);
        if f == major_fvar || index_fvars.contains(&f) {
            continue;
        }
        // `findLocalDeclDependsOn decl (fun fvarId => indices.all (· != fvarId))`.
        if !calls::find_local_decl_depends_on(m, &d, &|g: &FVarId| !index_fvars.contains(g))? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn subgoal_parts(s: &CasesSubgoal) -> (InductionSubgoal, Option<Name>) {
    (
        s.to_induction_subgoal().clone(),
        s.ctor_name().get().cloned(),
    )
}

/// `elimAuxIndices s₁ s₂`: the auxiliary index variables cleared when possible.
fn elim_aux_indices(
    m: &mut MetaM<'_>,
    s1: &GeneralizeIndicesSubgoal,
    s2: Vec<CasesSubgoal>,
) -> MetaResult<Vec<CasesSubgoal>> {
    let indices: Vec<FVarId> = s1.indices_f_var_ids().iter().cloned().collect();
    let mut out = Vec::new();
    for s in s2 {
        let mut s = s;
        for index in &indices {
            let (ind, ctor) = subgoal_parts(&s);
            let subst = ind.subst().clone();
            if let ExprView::Fvar { fvar_id: index2 } = fvar_subst::get(&subst, index).view() {
                let index2 = index2.clone();
                let saved = m.save_state()?;
                let r = lean_obj::except::try_catch(
                    m,
                    |m| clear::clear(m, ind.mvar_id(), &index2).map(Some),
                    |m, _| {
                        m.restore(&saved)?;
                        Ok(None)
                    },
                )?;
                if let Some(g) = r {
                    let ind = InductionSubgoal::mk(
                        g,
                        ind.fields().clone(),
                        fvar_subst::erase(&subst, index),
                    );
                    s = CasesSubgoal::mk(ind, lopt(ctor));
                }
            }
        }
        out.push(s);
    }
    Ok(out)
}

fn lopt<T: lean_obj::Value>(o: Option<T>) -> lean_types::Option<T> {
    match o {
        Some(v) => lean_types::Option::some(v),
        None => lean_types::Option::none(),
    }
}

/// `toCasesSubgoals s ctorNames majorFVarId us params`.
fn to_cases_subgoals(
    s: Vec<InductionSubgoal>,
    ctor_names: &[Name],
    major_fvar_id: &FVarId,
    us: &List<Level>,
    params: &[Expr],
) -> Vec<CasesSubgoal> {
    s.into_iter()
        .enumerate()
        .map(|(i, s)| {
            if i < ctor_names.len() {
                let ctor = ctor_names[i].clone();
                let fields: Vec<Expr> = s.fields().iter().cloned().collect();
                let app = mk_app_n(
                    mk_app_n(Expr::r#const(ctor.clone(), us.clone()), params.to_vec()),
                    fields,
                );
                let subst = fvar_subst::insert(
                    fvar_subst::erase(s.subst(), major_fvar_id),
                    major_fvar_id.clone(),
                    app,
                );
                let ind = InductionSubgoal::mk(s.mvar_id().clone(), s.fields().clone(), subst);
                CasesSubgoal::mk(ind, lean_types::Option::some(ctor))
            } else {
                CasesSubgoal::mk(s, lean_types::Option::none())
            }
        })
        .collect()
}

/// `unifyEqs? numEqs mvarId subst caseName?`: `unifyEq?` on each introduced equation; `none` when
/// the goal was closed.
pub fn unify_eqs_q(
    m: &mut MetaM<'_>,
    num_eqs: usize,
    mvar_id: &MVarId,
    subst: FVarSubst,
    case_name: Option<&Name>,
) -> MetaResult<Option<(MVarId, FVarSubst)>> {
    unify_eqs_q_with(m, num_eqs, mvar_id, subst, case_name, false)
}

/// `Cases.unifyEqs?` with Lean v4.38 `invertBijections` parameter.
pub fn unify_eqs_q_with(
    m: &mut MetaM<'_>,
    num_eqs: usize,
    mvar_id: &MVarId,
    subst: FVarSubst,
    case_name: Option<&Name>,
    invert_bijections: bool,
) -> MetaResult<Option<(MVarId, FVarSubst)>> {
    m.with_inc_rec_depth(|m| {
        if num_eqs == 0 {
            return Ok(Some((mvar_id.clone(), subst)));
        }
        let (eq_fvar, g) = intro::intro1(m, mvar_id)?;
        let mut acyclic = |m: &mut MetaM<'_>, g: &MVarId, h: Expr| {
            crate::tactic::meta::tactic::acyclic::exports::acyclic(m, g.clone(), h)
        };
        let r = crate::meta::meta_tactic::unify_eq::unify_eq_q_with(
            m,
            &g,
            &eq_fvar,
            subst,
            &mut acyclic,
            case_name,
            invert_bijections,
        )?;
        match r {
            Some(r) => {
                use lean_types::lean::meta::tactic::unify_eq::UnifyEqResultApi;
                let n = num_eqs - 1 + small(r.num_new_eqs());
                unify_eqs_q_with(
                    m,
                    n,
                    r.mvar_id(),
                    r.subst().clone(),
                    case_name,
                    invert_bijections,
                )
            }
            None => Ok(None),
        }
    })
}

/// `unifyCasesEqs numEqs subgoals`.
fn unify_cases_eqs(
    m: &mut MetaM<'_>,
    num_eqs: usize,
    subgoals: Vec<CasesSubgoal>,
) -> MetaResult<Vec<CasesSubgoal>> {
    let mut out = Vec::new();
    for s in subgoals {
        let (ind, ctor) = subgoal_parts(&s);
        match unify_eqs_q_with(
            m,
            num_eqs,
            ind.mvar_id(),
            ind.subst().clone(),
            ctor.as_ref(),
            true,
        )? {
            None => {}
            Some((g, subst)) => {
                let fields: Vec<Expr> = ind
                    .fields()
                    .iter()
                    .map(|f| fvar_subst::apply(&subst, f))
                    .collect();
                let ind = InductionSubgoal::mk(g, LArray::from_vec(fields), subst);
                out.push(CasesSubgoal::mk(ind, lopt(ctor)));
            }
        }
    }
    Ok(out)
}

/// `inductionCasesOn mvarId majorFVarId givenNames ctx useNatCasesAuxOn interestingCtors?`.
fn induction_cases_on(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    major_fvar_id: &FVarId,
    given_names: &[AltVarNames],
    ctx: &Context,
    use_nat_cases_aux_on: bool,
    interesting_ctors: Option<&[Name]>,
) -> MetaResult<Vec<CasesSubgoal>> {
    m.with_mvar_context(mvar_id, |m| {
        let major_type = m.infer_type(Expr::fvar(major_fvar_id.clone()))?;
        let (us, params) = get_inductive_universe_and_params(m, major_type)?;
        let ival = ctx.inductive_val.view();
        let ind_name = ival.to_constant_val.view().name.clone();
        let ctors: Vec<Name> = ival.ctors.iter().cloned().collect();
        if let Some(interesting) = interesting_ctors {
            let env = m.env();
            let has_ne = crate::env::environment::contains(
                env.clone(),
                NAME_NAT_HAS_NOT_BIT.get().clone(),
                true,
            );
            let has_ctor_idx = crate::env::environment::contains(
                env,
                crate::meta_match::constructions::ctor_idx::exports::mk_ctor_idx_name(
                    ind_name.clone(),
                ),
                true,
            );
            if has_ne && has_ctor_idx && !interesting.is_empty() && interesting.len() < ctors.len()
            {
                let cases_on =
                    crate::meta_match::constructions::sparse_cases_on::exports::mk_sparse_cases_on(
                        m,
                        ind_name.clone(),
                        LArray::from_vec(interesting.to_vec()),
                    )?;
                let s = induction(m, mvar_id, major_fvar_id, &cases_on, given_names)?;
                return Ok(to_cases_subgoals(
                    s,
                    interesting,
                    major_fvar_id,
                    &us,
                    &params,
                ));
            }
        }
        let cases_on = if use_nat_cases_aux_on
            && calls::name_beq(&ind_name, NAME_NAT.get())
            && crate::env::environment::contains(m.env(), NAME_NAT_CASES_AUX_ON.get().clone(), true)
        {
            NAME_NAT_CASES_AUX_ON.get().clone()
        } else {
            crate::core::aux_recursor::mk_cases_on_name(ind_name)
        };
        let s = induction(m, mvar_id, major_fvar_id, &cases_on, given_names)?;
        Ok(to_cases_subgoals(s, &ctors, major_fvar_id, &us, &params))
    })
}

/// `Cases.cases mvarId majorFVarId givenNames useNatCasesAuxOn interestingCtors?`.
pub fn cases(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    major_fvar_id: &FVarId,
    given_names: &[AltVarNames],
    use_nat_cases_aux_on: bool,
    interesting_ctors: Option<&[Name]>,
) -> MetaResult<Vec<CasesSubgoal>> {
    lean_obj::except::try_catch(
        m,
        |m| {
            m.with_mvar_context(mvar_id, |m| {
                check_not_assigned(m, mvar_id, NAME_CASES.get())?;
                let Some(ctx) = mk_cases_context_q(m, major_fvar_id)? else {
                    return throw_tactic_ex(
                        m,
                        NAME_CASES.get(),
                        mvar_id,
                        Some(MSG_NOT_APPLICABLE.get()),
                    );
                };
                if has_indep_indices(m, &ctx)? {
                    return induction_cases_on(
                        m,
                        mvar_id,
                        major_fvar_id,
                        given_names,
                        &ctx,
                        use_nat_cases_aux_on,
                        interesting_ctors,
                    );
                }
                let s1 = generalize_indices(m, mvar_id, major_fvar_id)?;
                trace(m, TRACE_CASES.get(), || {
                    m!(
                        "after generalizeIndices\n",
                        <MessageData as lean_types::lean::message::MessageDataApi>::of_goal(
                            s1.mvar_id().clone()
                        )
                    )
                })?;
                let s2 = induction_cases_on(
                    m,
                    s1.mvar_id(),
                    s1.fvar_id(),
                    given_names,
                    &ctx,
                    false,
                    interesting_ctors,
                )?;
                let s2 = elim_aux_indices(m, &s1, s2)?;
                unify_cases_eqs(m, small(s1.num_eqs()), s2)
            })
        },
        |m, ex| throw_nested_tactic_ex(m, NAME_CASES.get(), &ex),
    )
}

/// `mvarId.casesRec p`: `cases` on every hypothesis satisfying `p`, recursively.
pub fn cases_rec(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    p: &mut dyn FnMut(&mut MetaM<'_>, &LocalDecl) -> MetaResult<bool>,
) -> MetaResult<List<MVarId>> {
    saturate(m, mvar_id.clone(), &mut |m: &mut MetaM<'_>, g: &MVarId| {
        m.with_mvar_context(g, |m| {
            let lctx = m.lctx().clone();
            for d in calls::lctx_decls(&lctx) {
                if p(m, &d)? {
                    let (f, _, _) = decl_parts(&d);
                    let saved = m.save_state()?;
                    let r = lean_obj::except::try_catch(
                        m,
                        |m| {
                            let r = cases(m, g, &f, &[], false, None)?;
                            let ids: Vec<MVarId> = r
                                .iter()
                                .map(|s| s.to_induction_subgoal().mvar_id().clone())
                                .collect();
                            Ok(Some(List::from_vec(ids)))
                        },
                        |m, _| {
                            m.restore(&saved)?;
                            Ok(None)
                        },
                    )?;
                    if r.is_some() {
                        return Ok(r);
                    }
                }
            }
            Ok(None)
        })
    })
}

/// `mvarId.casesAnd`: `cases` on every `p ∧ q` hypothesis.
pub fn cases_and(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let ids = cases_rec(m, mvar_id, &mut |m, d| {
        let (_, _, ty) = decl_parts(d);
        let ty = m.instantiate_mvars(ty);
        let (f, args) = app_fn_args(&ty);
        Ok(args.len() == 2
            && matches!(f.view(), ExprView::Const { decl_name, .. } if calls::name_beq(decl_name, NAME_AND.get())))
    })?;
    exactly_one(m, &ids, None)
}

/// `mvarId.substEqs`: `cases` on every equation hypothesis.
pub fn subst_eqs(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<MVarId>> {
    let ids = cases_rec(m, mvar_id, &mut |m, d| {
        let (_, _, ty) = decl_parts(d);
        let ty = m.instantiate_mvars(ty);
        Ok(calls::expr_eq_q(&ty).is_some() || calls::expr_heq_q(&ty).is_some())
    })?;
    ensure_at_most_one(m, &ids, None)
}

/// `mkByCasesSubgoal p hName goalType tag`.
fn mk_by_cases_subgoal(
    m: &mut MetaM<'_>,
    p: Expr,
    h_name: &Name,
    goal_type: &Expr,
    tag: Name,
) -> MetaResult<(Expr, ByCasesSubgoal)> {
    m.with_local_decl(h_name.clone(), BinderInfo::Default, p, |m, hyp| {
        let new_goal = mk_fresh_expr_synthetic_opaque_mvar(m, goal_type.clone(), tag.clone())?;
        let lam = calls::mk_lambda_fvars(m, std::slice::from_ref(&hyp), new_goal.clone())?;
        Ok((
            lam,
            ByCasesSubgoal::mk(mvar_id_of(&new_goal), fvar_id_of(&hyp)),
        ))
    })
}

/// `mvarId.byCases p hName`: the goal split on `h : p` and `h : ¬p` (`Classical.byCases`).
#[allow(unreachable_code)]
pub fn by_cases(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    p: Expr,
    h_name: &Name,
) -> MetaResult<(ByCasesSubgoal, ByCasesSubgoal)> {
    // spec 036 FR4: held on <= v4.34 (it differs there): Rust callers reach the compiled original.

    m.with_mvar_context(mvar_id, |m| {
        let goal_type = get_type(m, mvar_id)?;
        let goal_tag = get_tag(m, mvar_id)?;
        if !calls::is_prop(m, goal_type.clone())? {
            return throw_tactic_ex(m, NAME_BY_CASES.get(), mvar_id, Some(MSG_NOT_PROP.get()));
        }
        let (then_part, then_sub) = mk_by_cases_subgoal(
            m,
            p.clone(),
            h_name,
            &goal_type,
            calls::name_append(&goal_tag, NAME_IS_TRUE.get()),
        )?;
        let (else_part, else_sub) = mk_by_cases_subgoal(
            m,
            crate::data::vocab::expr3::mk_not(p.clone()),
            h_name,
            &goal_type,
            calls::name_append(&goal_tag, NAME_IS_FALSE.get()),
        )?;
        let c = Expr::r#const(NAME_CLASSICAL_BY_CASES.get().clone(), List::nil());
        calls::assign(
            m,
            mvar_id,
            mk_app_n(c, vec![p, goal_type, then_part, else_part]),
        );
        Ok((then_sub, else_sub))
    })
}

/// `mvarId.byCasesDec p dec hName`: the goal split on `h : p` and `h : ¬p` (`dite`).
#[allow(unreachable_code)]
pub fn by_cases_dec(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    p: Expr,
    dec: Expr,
    h_name: &Name,
) -> MetaResult<(ByCasesSubgoal, ByCasesSubgoal)> {
    // spec 036 FR4: held on <= v4.34 (it differs there): Rust callers reach the compiled original.

    m.with_mvar_context(mvar_id, |m| {
        let goal_type = get_type(m, mvar_id)?;
        let goal_tag = get_tag(m, mvar_id)?;
        let goal_level = calls::get_level(m, goal_type.clone())?;
        let (then_part, then_sub) = mk_by_cases_subgoal(
            m,
            p.clone(),
            h_name,
            &goal_type,
            calls::name_append(&goal_tag, NAME_IS_TRUE.get()),
        )?;
        let (else_part, else_sub) = mk_by_cases_subgoal(
            m,
            crate::data::vocab::expr3::mk_not(p.clone()),
            h_name,
            &goal_type,
            calls::name_append(&goal_tag, NAME_IS_FALSE.get()),
        )?;
        let c = Expr::r#const(NAME_DITE.get().clone(), List::cons(goal_level, List::nil()));
        calls::assign(
            m,
            mvar_id,
            mk_app_n(c, vec![goal_type, p, dec, then_part, else_part]),
        );
        Ok((then_sub, else_sub))
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    use lean_types::{Option as LOption, Prod};

    /// `mkEqAndProof lhs rhs` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Tactic.Cases.0.Lean.Meta.mkEqAndProof", boxed)]
    pub fn mk_eq_and_proof(
        m: &mut MetaM<'_>,
        lhs: Expr,
        rhs: Expr,
    ) -> MetaResult<Prod<Expr, Expr>> {
        crate::tactic::init_ports();
        let (a, b) = super::mk_eq_and_proof(m, lhs, rhs)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Meta.withNewEqs", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn with_new_eqs(
        m: &mut MetaM<'_>,
        targets: LArray<Expr>,
        targets_new: LArray<Expr>,
        k: Obj,
    ) -> MetaResult<Obj> {
        crate::tactic::init_ports();
        let k = Closure::from_obj(k);
        let ts: Vec<Expr> = targets.iter().cloned().collect();
        let tns: Vec<Expr> = targets_new.iter().cloned().collect();
        super::with_new_eqs(m, &ts, &tns, &mut |m, a, b| {
            k.call(
                m,
                vec![
                    LArray::from_vec(a).into_obj(),
                    LArray::from_vec(b).into_obj(),
                ],
            )
            .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Meta.getInductiveUniverseAndParams", boxed)]
    pub fn get_inductive_universe_and_params(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<Prod<List<Level>, LArray<Expr>>> {
        crate::tactic::init_ports();
        let (us, ps) = super::get_inductive_universe_and_params(m, ty)?;
        Ok(Prod::new(us, LArray::from_vec(ps)))
    }

    #[lean_obj::lean_export("Lean.Meta.generalizeTargetsEq", boxed)]
    pub fn generalize_targets_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        motive_type: Expr,
        targets: LArray<Expr>,
    ) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        let targets: Vec<Expr> = targets.iter().cloned().collect();
        super::generalize_targets_eq(m, &mvar_id, motive_type, &targets)
    }

    #[lean_obj::lean_export("Lean.Meta.generalizeIndices'", boxed)]
    pub fn generalize_indices_prime(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        e: Expr,
        var_name: LOption<Name>,
    ) -> MetaResult<GeneralizeIndicesSubgoal> {
        crate::tactic::init_ports();
        super::generalize_indices_prime(m, &mvar_id, &e, var_name.get().cloned())
    }

    #[lean_obj::lean_export("Lean.Meta.generalizeIndices", boxed)]
    pub fn generalize_indices(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
    ) -> MetaResult<GeneralizeIndicesSubgoal> {
        crate::tactic::init_ports();
        super::generalize_indices(m, &mvar_id, &fvar_id)
    }

    pub fn unify_eqs_q(
        m: &mut MetaM<'_>,
        num_eqs: Nat,
        mvar_id: MVarId,
        subst: FVarSubst,
        case_name: LOption<Name>,
    ) -> MetaResult<LOption<Prod<MVarId, FVarSubst>>> {
        unify_eqs_q_export(m, num_eqs, mvar_id, subst, case_name, false)
    }

    #[lean_obj::lean_export("Lean.Meta.Cases.unifyEqs?", owned_slots = [2], boxed)]
    pub fn unify_eqs_q_export(
        m: &mut MetaM<'_>,
        num_eqs: Nat,
        mvar_id: MVarId,
        subst: FVarSubst,
        case_name: LOption<Name>,
        invert_bijections: bool,
    ) -> MetaResult<LOption<Prod<MVarId, FVarSubst>>> {
        crate::tactic::init_ports();
        let r = super::unify_eqs_q_with(
            m,
            small(&num_eqs),
            &mvar_id,
            subst,
            case_name.get(),
            invert_bijections,
        )?;
        Ok(lopt(r.map(|(g, s)| Prod::new(g, s))))
    }

    #[lean_obj::lean_export("Lean.Meta.Cases.cases", boxed)]
    pub fn cases(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        major_fvar_id: FVarId,
        given_names: LArray<AltVarNames>,
        use_nat_cases_aux_on: bool,
        interesting_ctors: LOption<LArray<Name>>,
        _use_new_eq: bool,
    ) -> MetaResult<LArray<CasesSubgoal>> {
        crate::tactic::init_ports();
        let given: Vec<AltVarNames> = given_names.iter().cloned().collect();
        let interesting: Option<Vec<Name>> =
            interesting_ctors.get().map(|a| a.iter().cloned().collect());
        let r = super::cases(
            m,
            &mvar_id,
            &major_fvar_id,
            &given,
            use_nat_cases_aux_on,
            interesting.as_deref(),
        )?;
        Ok(LArray::from_vec(r))
    }

    pub fn mvar_cases(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        major_fvar_id: FVarId,
        given_names: LArray<AltVarNames>,
        use_nat_cases_aux_on: bool,
        interesting_ctors: LOption<LArray<Name>>,
    ) -> MetaResult<LArray<CasesSubgoal>> {
        cases(
            m,
            mvar_id,
            major_fvar_id,
            given_names,
            use_nat_cases_aux_on,
            interesting_ctors,
            false,
        )
    }

    #[lean_obj::lean_export("Lean.MVarId.cases", boxed)]
    pub fn mvar_cases_export(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        major_fvar_id: FVarId,
        given_names: LArray<AltVarNames>,
        use_nat_cases_aux_on: bool,
        interesting_ctors: LOption<LArray<Name>>,
        use_new_eq: bool,
    ) -> MetaResult<LArray<CasesSubgoal>> {
        cases(
            m,
            mvar_id,
            major_fvar_id,
            given_names,
            use_nat_cases_aux_on,
            interesting_ctors,
            use_new_eq,
        )
    }

    #[lean_obj::lean_export("Lean.MVarId.casesRec", boxed)]
    pub fn cases_rec(m: &mut MetaM<'_>, mvar_id: MVarId, p: Obj) -> MetaResult<List<MVarId>> {
        crate::tactic::init_ports();
        let p = Closure::from_obj(p);
        super::cases_rec(m, &mvar_id, &mut |m, d| {
            let r = p
                .call(m, vec![d.clone().into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?;
            Ok(r.unbox() == Some(1))
        })
    }

    #[lean_obj::lean_export("Lean.MVarId.casesAnd", boxed)]
    pub fn cases_and(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        crate::tactic::init_ports();
        super::cases_and(m, &mvar_id)
    }

    #[lean_obj::lean_export("Lean.MVarId.substEqs", boxed)]
    pub fn subst_eqs(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
        crate::tactic::init_ports();
        Ok(lopt(super::subst_eqs(m, &mvar_id)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.byCases", boxed)]
    pub fn by_cases(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        p: Expr,
        h_name: Name,
    ) -> MetaResult<Prod<ByCasesSubgoal, ByCasesSubgoal>> {
        crate::tactic::init_ports();
        let (a, b) = super::by_cases(m, &mvar_id, p, &h_name)?;
        Ok(Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.MVarId.byCasesDec", boxed)]
    pub fn by_cases_dec(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        p: Expr,
        dec: Expr,
        h_name: Name,
    ) -> MetaResult<Prod<ByCasesSubgoal, ByCasesSubgoal>> {
        crate::tactic::init_ports();
        let (a, b) = super::by_cases_dec(m, &mvar_id, p, dec, &h_name)?;
        Ok(Prod::new(a, b))
    }
}
