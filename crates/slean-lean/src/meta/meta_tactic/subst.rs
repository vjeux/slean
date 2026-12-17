//! `Lean.Meta.Tactic.Subst` (`Lean/Meta/Tactic/Subst.lean`): eliminating a variable by an
//! equation (`substCore`, `substVar`, `substEq`, `subst`, `introSubstEq`, `substVars`, the `?`
//! and `try` forms) and `heqToEq`.

use crate::core::rt::message::indent_expr;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::meta::meta_tactic::calls;
use crate::meta::meta_tactic::fvar_subst;
use crate::meta::meta_tactic::names;
use crate::meta::meta_tactic::{assert, clear, intro, revert};
use crate::meta::tactic_util::{
    check_not_assigned, get_tag, get_type, get_type_prime, mk_fresh_expr_synthetic_opaque_mvar,
    throw_error, throw_tactic_ex,
};
use lean_obj::LeanStatic;
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDeclKind, LocalDeclView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::tactic::f_var_subst::FVarSubst;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

static NAME_SUBST: LeanStatic<Name> = LeanStatic::new();
static NAME_INTRO_SUBST_EQ: LeanStatic<Name> = LeanStatic::new();
static NAME_H_AUX: LeanStatic<Name> = LeanStatic::new();
static TRACE_SUBST: LeanStatic<Name> = LeanStatic::new();
static EQ_NDREC: LeanStatic<Name> = LeanStatic::new();
static EQ_NDREC_SYMM: LeanStatic<Name> = LeanStatic::new();
static HEQ_HOMO_NDREC: LeanStatic<Name> = LeanStatic::new();
static HEQ_HOMO_NDREC_SYMM: LeanStatic<Name> = LeanStatic::new();
static MSG_NOT_EQ: LeanStatic<MessageData> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    NAME_SUBST.set(names::simple("subst"));
    NAME_INTRO_SUBST_EQ.set(names::simple("introSubstEq"));
    NAME_H_AUX.set(names::simple("_h"));
    TRACE_SUBST.set(dotted(&["Meta", "Tactic", "subst"]));
    EQ_NDREC.set(dotted(&["Eq", "ndrec"]));
    EQ_NDREC_SYMM.set(dotted(&["Eq", "ndrec_symm"]));
    HEQ_HOMO_NDREC.set(dotted(&["HEq", "homo_ndrec"]));
    HEQ_HOMO_NDREC_SYMM.set(dotted(&["HEq", "homo_ndrec_symm"]));
    MSG_NOT_EQ.set(calls::string_to_message_data(
        "argument must be an equality proof",
    ));
}

fn fvar_of(e: &Expr) -> Option<FVarId> {
    match e.view() {
        ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
        _ => None,
    }
}

/// `e.replaceFVar x v`: `(e.abstract #[x]).instantiate1 v`.
fn replace_fvar(e: &Expr, x: &Expr, v: &Expr) -> Expr {
    calls::instantiate1(&calls::abstract_(e, std::slice::from_ref(x)), v)
}

/// `substCore mvarId hFVarId symm fvarSubst clearH tryToSkip`: eliminates the variable on one
/// side of the equation `hFVarId` (the left one, or the right one when `symm`), reverting what
/// depends on it; the substitution of the old free variables, and the new goal.
pub fn subst_core(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    h_fvar_id: &FVarId,
    symm: bool,
    fvar_subst: FVarSubst,
    clear_h: bool,
    try_to_skip: bool,
) -> MetaResult<(FVarSubst, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let tag = get_tag(m, mvar_id)?;
        check_not_assigned(m, mvar_id, NAME_SUBST.get())?;
        let h_fvar_id_original = h_fvar_id.clone();
        let h_local_decl = m.get_fvar_decl(h_fvar_id)?;
        let h_type = decl_type(&h_local_decl);
        let Some((_, lhs, rhs)) = calls::match_eq(m, h_type.clone())? else {
            return throw_tactic_ex(m, NAME_SUBST.get(), mvar_id, Some(MSG_NOT_EQ.get()));
        };
        let a = m.instantiate_mvars(if symm { rhs.clone() } else { lhs.clone() });
        let b = m.instantiate_mvars(if symm { lhs } else { rhs });
        let Some(a_fvar_id) = fvar_of(&a) else {
            let eq_msg = if symm { "(t = x)" } else { "(x = t)" };
            let msg = m!(
                "invalid equality proof, it is not of the form ",
                eq_msg,
                indent_expr(&h_type),
                "\nafter WHNF, variable expected, but obtained",
                indent_expr(&a)
            );
            return throw_tactic_ex(m, NAME_SUBST.get(), mvar_id, Some(&msg));
        };
        let a_fvar_id_original = a_fvar_id.clone();
        trace(m, TRACE_SUBST.get(), || {
            m!(
                "substituting ",
                a.clone(),
                " (id: ",
                lean_types::lean::expr::FVarIdApi::name(&a_fvar_id).clone(),
                ") with ",
                b.clone()
            )
        })?;
        if calls::expr_depends_on(m, &b, &a_fvar_id)? {
            let msg = m!("'", a.clone(), "' occurs at", indent_expr(&b));
            return throw_tactic_ex(m, NAME_SUBST.get(), mvar_id, Some(&msg));
        }
        let (vars, mvar_id) = revert::revert(
            m,
            mvar_id,
            &[a_fvar_id.clone(), h_fvar_id.clone()],
            true,
            false,
        )?;
        trace(m, TRACE_SUBST.get(), || {
            m!("after revert ", MessageData::of_goal(mvar_id.clone()))
        })?;
        let (two_vars, mvar_id) = intro::intro_np(m, &mvar_id, 2)?;
        trace(m, TRACE_SUBST.get(), || {
            m!("after intro2 ", MessageData::of_goal(mvar_id.clone()))
        })?;
        trace(m, TRACE_SUBST.get(), || {
            let names: Vec<Name> = vars
                .iter()
                .map(|v| lean_types::lean::expr::FVarIdApi::name(v).clone())
                .collect();
            m!("reverted variables ", calls::message_of_name_array(&names))
        })?;
        let a_fvar_id = two_vars[0].clone();
        let a = Expr::fvar(a_fvar_id.clone());
        let h_fvar_id = two_vars[1].clone();
        let h = Expr::fvar(h_fvar_id.clone());
        // Skip when neither another variable nor the target depends on the equation.
        let skip = if !try_to_skip || vars.len() != 2 {
            false
        } else {
            let mvar_type = get_type(m, &mvar_id)?;
            !(calls::expr_depends_on(m, &mvar_type, &a_fvar_id)?
                || calls::expr_depends_on(m, &mvar_type, &h_fvar_id)?)
        };
        if skip {
            if clear_h {
                let mvar_id = clear::clear(m, &mvar_id, &h_fvar_id)?;
                let mvar_id = clear::clear(m, &mvar_id, &a_fvar_id)?;
                return Ok((fvar_subst, mvar_id));
            }
            return Ok((fvar_subst, mvar_id));
        }
        m.with_mvar_context(&mvar_id, |m| {
            let mvar_decl = m.get_mvar_decl(&mvar_id)?;
            let ty = lean_types::lean::metavar_context::MetavarDeclApi::r#type(&mvar_decl).clone();
            let h_local_decl = m.get_fvar_decl(&h_fvar_id)?;
            let Some((_, lhs, rhs)) = calls::match_eq(m, decl_type(&h_local_decl))? else {
                unreachable!("the equation's type after reverting");
            };
            let b = m.instantiate_mvars(if symm { lhs } else { rhs });
            let dep_elim = calls::expr_depends_on(m, &ty, &h_fvar_id)?;
            let cont = |m: &mut MetaM<'_>,
                        motive: Expr,
                        new_type: Expr|
             -> MetaResult<(FVarSubst, MVarId)> {
                let major = if symm {
                    h.clone()
                } else {
                    calls::mk_eq_symm(m, h.clone())?
                };
                let new_mvar = mk_fresh_expr_synthetic_opaque_mvar(m, new_type, tag.clone())?;
                let minor = new_mvar.clone();
                let new_val = if dep_elim {
                    calls::mk_eq_rec(m, motive, minor, major)?
                } else {
                    calls::mk_eq_nd_rec(m, motive, minor, major)?
                };
                calls::assign(m, &mvar_id, new_val);
                let g = mvar_id_of(&new_mvar);
                let g = if clear_h {
                    let g = clear::clear(m, &g, &h_fvar_id)?;
                    clear::clear(m, &g, &a_fvar_id)?
                } else {
                    g
                };
                let (new_fvars, g) = intro::intro_np(m, &g, vars.len() - 2)?;
                trace(m, TRACE_SUBST.get(), || {
                    m!(
                        "after intro rest ",
                        vars.len() - 2,
                        " ",
                        MessageData::of_goal(g.clone())
                    )
                })?;
                let mut s = fvar_subst.clone();
                for (i, new_fvar) in new_fvars.iter().enumerate() {
                    s = fvar_subst::insert(s, vars[i + 2].clone(), Expr::fvar(new_fvar.clone()));
                }
                let a_val = if clear_h {
                    b.clone()
                } else {
                    Expr::fvar(a_fvar_id.clone())
                };
                let s = fvar_subst::insert(s, a_fvar_id_original.clone(), a_val);
                let s = fvar_subst::insert(
                    s,
                    h_fvar_id_original.clone(),
                    Expr::fvar(h_fvar_id.clone()),
                );
                Ok((s, g))
            };
            if dep_elim {
                let new_type = replace_fvar(&ty, &a, &b);
                let refl_b = calls::mk_eq_refl(m, b.clone())?;
                let new_type = replace_fvar(&new_type, &h, &refl_b);
                if symm {
                    let motive = calls::mk_lambda_fvars(m, &[a.clone(), h.clone()], ty.clone())?;
                    cont(m, motive, new_type)
                } else {
                    // `type` depends on `h : a = b`: abstract over a new `hAux : b = a` instead,
                    // with `h` replaced by `hAux.symm` (definitionally equal by proof
                    // irrelevance), for a type-correct motive.
                    let h_aux_type = calls::mk_eq(m, b.clone(), a.clone())?;
                    let motive = m.with_local_decl(
                        NAME_H_AUX.get().clone(),
                        lean_types::lean::expr::BinderInfo::Default,
                        h_aux_type,
                        |m, h_aux| {
                            let h_aux_symm = calls::mk_eq_symm(m, h_aux.clone())?;
                            let new_type = replace_fvar(&ty, &h, &h_aux_symm);
                            calls::mk_lambda_fvars(m, &[a.clone(), h_aux], new_type)
                        },
                    )?;
                    cont(m, motive, new_type)
                }
            } else {
                let motive = calls::mk_lambda_fvars(m, &[a.clone()], ty.clone())?;
                let new_type = replace_fvar(&ty, &a, &b);
                cont(m, motive, new_type)
            }
        })
    })
}

fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

fn decl_user_name(d: &lean_types::lean::local_context::LocalDecl) -> Name {
    match d.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!(),
    }
}

fn decl_is_implementation_detail(d: &lean_types::lean::local_context::LocalDecl) -> bool {
    match d.view() {
        LocalDeclView::Cdecl { kind, .. } | LocalDeclView::Ldecl { kind, .. } => {
            kind != LocalDeclKind::Default
        }
        _ => unreachable!(),
    }
}

/// `localDecl.isLet` (a `let`, not a `have`).
fn decl_is_let(d: &lean_types::lean::local_context::LocalDecl) -> bool {
    matches!(d.view(), LocalDeclView::Ldecl { nondep: false, .. })
}

fn mvar_id_of(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => unreachable!("a metavariable"),
    }
}

/// `heqToEq mvarId fvarId tryToClear`: `h : @HEq α a α b` becomes `h : a = b`; otherwise the
/// hypothesis and goal unchanged.
pub fn heq_to_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    try_to_clear: bool,
) -> MetaResult<(FVarId, MVarId)> {
    m.with_mvar_context(mvar_id, |m| {
        let decl = m.get_fvar_decl(fvar_id)?;
        let ty = m.whnf(decl_type(&decl))?;
        let Some((alpha, a, beta, b)) = calls::expr_heq_q(&ty) else {
            return Ok((fvar_id.clone(), mvar_id.clone()));
        };
        if !m.is_def_eq(alpha, beta)? {
            return Ok((fvar_id.clone(), mvar_id.clone()));
        }
        let pr = calls::mk_eq_of_heq(m, Expr::fvar(fvar_id.clone()))?;
        let eq = calls::mk_eq(m, a, b)?;
        let mut g = assert::assert(m, mvar_id, decl_user_name(&decl), eq, pr)?;
        if try_to_clear {
            g = clear::try_clear(m, &g, fvar_id)?;
        }
        intro::intro1p(m, &g)
    })
}

/// `substVar mvarId x`: `substCore` on an equation `x = rhs` or `lhs = x` of the context.
pub fn subst_var(m: &mut MetaM<'_>, mvar_id: &MVarId, x: &FVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let local_decl = m.get_fvar_decl(x)?;
        if decl_is_let(&local_decl) {
            let msg = m!(
                "variable '",
                Expr::fvar(x.clone()),
                "' is a let-declaration"
            );
            return throw_tactic_ex(m, NAME_SUBST.get(), mvar_id, Some(&msg));
        }
        let lctx = m.lctx();
        let mut found = None;
        for d in calls::lctx_decls(&lctx) {
            if decl_is_implementation_detail(&d) {
                continue;
            }
            let Some((_, lhs, rhs)) = calls::match_eq(m, decl_type(&d))? else {
                continue;
            };
            let lhs = m.instantiate_mvars(lhs);
            let rhs = m.instantiate_mvars(rhs);
            let d_fvar = decl_fvar_id(&d);
            if fvar_of(&rhs).as_ref() == Some(x) && !calls::expr_depends_on(m, &lhs, x)? {
                found = Some((d_fvar, true));
                break;
            }
            if fvar_of(&lhs).as_ref() == Some(x) && !calls::expr_depends_on(m, &rhs, x)? {
                found = Some((d_fvar, false));
                break;
            }
        }
        let Some((fvar_id, symm)) = found else {
            let msg = m!(
                "did not find equation for eliminating '",
                Expr::fvar(x.clone()),
                "'"
            );
            return throw_tactic_ex(m, NAME_SUBST.get(), mvar_id, Some(&msg));
        };
        Ok(subst_core(m, mvar_id, &fvar_id, symm, fvar_subst::empty(), true, true)?.1)
    })
}

/// `substEq mvarId hFVarId fvarSubst`: eliminates the free variable on either side of the
/// equation (or `HEq` made an equation), after weak-head normalizing the sides.
pub fn subst_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    h_fvar_id: &FVarId,
    fvar_subst: FVarSubst,
) -> MetaResult<(FVarSubst, MVarId)> {
    let (h_fvar_id, mvar_id) = heq_to_eq(m, mvar_id, h_fvar_id, true)?;
    m.with_mvar_context(&mvar_id, |m| {
        let local_decl = m.get_fvar_decl(&h_fvar_id)?;
        let local_type = decl_type(&local_decl);
        let error = |m: &mut MetaM<'_>| -> MetaResult<(FVarSubst, MVarId)> {
            let msg = m!(
                "invalid equality proof, it is not of the form (x = t) or (t = x)",
                indent_expr(&local_type)
            );
            throw_tactic_ex(m, NAME_SUBST.get(), &mvar_id, Some(&msg))
        };
        let Some((_, lhs, rhs)) = calls::match_eq(m, local_type.clone())? else {
            return error(m);
        };
        let subst_reduced =
            |m: &mut MetaM<'_>, new_type: Expr, symm: bool, fvar_subst: FVarSubst| {
                let g = assert::assert(
                    m,
                    &mvar_id,
                    decl_user_name(&local_decl),
                    new_type,
                    Expr::fvar(h_fvar_id.clone()),
                )?;
                let (h2, g) = intro::intro1p(m, &g)?;
                let g = clear::clear(m, &g, &h_fvar_id)?;
                subst_core(m, &g, &h2, symm, fvar_subst, true, true)
            };
        let rhs2 = m.whnf(rhs.clone())?;
        if fvar_of(&rhs2).is_some() {
            if !calls::expr_eqv(&rhs, &rhs2) {
                let ty = calls::mk_eq(m, lhs, rhs2)?;
                return subst_reduced(m, ty, true, fvar_subst);
            }
            return subst_core(m, &mvar_id, &h_fvar_id, true, fvar_subst, true, true);
        }
        let lhs2 = m.whnf(lhs.clone())?;
        if fvar_of(&lhs2).is_some() {
            if !calls::expr_eqv(&lhs, &lhs2) {
                let ty = calls::mk_eq(m, lhs2, rhs)?;
                return subst_reduced(m, ty, false, fvar_subst);
            }
            return subst_core(m, &mvar_id, &h_fvar_id, false, fvar_subst, true, true);
        }
        error(m)
    })
}

/// `subst mvarId h`: `h` an equation (or `HEq`) to eliminate by, or a variable to eliminate.
pub fn subst(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &FVarId) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = decl_type(&m.get_fvar_decl(h)?);
        if calls::match_eq(m, ty.clone())?.is_some() {
            return Ok(subst_eq(m, mvar_id, h, fvar_subst::empty())?.1);
        }
        if calls::match_heq(m, ty)?.is_some() {
            let (h2, g2) = heq_to_eq(m, mvar_id, h, true)?;
            if &g2 == mvar_id {
                return subst_var(m, mvar_id, h);
            }
            return subst(m, &g2, &h2);
        }
        subst_var(m, mvar_id, h)
    })
}

/// `introSubstEq mvarId substLHS`: from `(a = b) → goal[b]`, the goal `goal[a]` with `b` cleared
/// (no equation introduced when `b` has no forward dependencies), else `intro` and `substEq`.
pub fn intro_subst_eq(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    subst_lhs: bool,
) -> MetaResult<(FVarSubst, MVarId)> {
    check_not_assigned(m, mvar_id, NAME_INTRO_SUBST_EQ.get())?;
    lean_obj::except::try_catch(
        m,
        |m| {
            calls::commit_if_no_ex(m, |m| {
                m.with_mvar_context(mvar_id, |m| intro_subst_eq_fast(m, mvar_id, subst_lhs))
            })
        },
        |m, e| {
            trace(m, TRACE_SUBST.get(), || {
                m!(
                    "introSubstEq falling back to intro\n",
                    calls::exception_to_message_data(&e),
                    "\n",
                    MessageData::of_goal(mvar_id.clone())
                )
            })?;
            if m.get_expr_mvar_assignment(mvar_id).is_some() {
                return throw_error(
                    m,
                    calls::string_to_message_data("introSubstEq: now assigned?"),
                );
            }
            let (h, g) = intro::intro1(m, mvar_id)?;
            subst_eq(m, &g, &h, fvar_subst::empty())
        },
    )
}

fn intro_subst_eq_fast(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    subst_lhs: bool,
) -> MetaResult<(FVarSubst, MVarId)> {
    let goal_type = get_type_prime(m, mvar_id)?;
    let Some((heq, body)) = calls::expr_arrow_q(&goal_type) else {
        return throw_error(m, calls::string_to_message_data("not an arrow type"));
    };
    let (alpha, a, b, ndrec) = if let Some((alpha, a, b)) = calls::expr_eq_q(&heq) {
        if subst_lhs {
            (alpha, b, a, EQ_NDREC_SYMM.get().clone())
        } else {
            (alpha, a, b, EQ_NDREC.get().clone())
        }
    } else if let Some((alpha, a, beta, b)) = calls::expr_heq_q(&heq) {
        if !m.is_def_eq(alpha.clone(), beta)? {
            return throw_error(
                m,
                calls::string_to_message_data("hetereogenenous equality isn't homogeneous"),
            );
        }
        if subst_lhs {
            (alpha, b, a, HEQ_HOMO_NDREC_SYMM.get().clone())
        } else {
            (alpha, a, b, HEQ_HOMO_NDREC.get().clone())
        }
    } else {
        return throw_error(m, calls::string_to_message_data("not an equality"));
    };
    let Some(b_fvar) = fvar_of(&b) else {
        return throw_error(
            m,
            calls::string_to_message_data("equality rhs not a free variable"),
        );
    };
    let (reverted, g) = revert::revert(m, mvar_id, std::slice::from_ref(&b_fvar), false, false)?;
    if reverted.len() != 1 {
        let msg = m!("variable ", b.clone(), " has forward dependencies");
        return throw_error(m, msg);
    }
    let motive = calls::mk_lambda_fvars(m, std::slice::from_ref(&b), body)?;
    let goal = calls::beta(motive.clone(), std::slice::from_ref(&a));
    let tag = get_tag(m, &g)?;
    let e = mk_fresh_expr_synthetic_opaque_mvar(m, goal.clone(), tag)?;
    let u1 = calls::get_level(m, goal)?;
    let u2 = calls::get_level(m, alpha.clone())?;
    let c = Expr::r#const(ndrec, List::cons(u1, List::cons(u2, List::nil())));
    calls::assign(
        m,
        &g,
        crate::meta::meta_tactic::expr_util::mk_app_n(c, vec![alpha, a.clone(), motive, e.clone()]),
    );
    let s = fvar_subst::insert(fvar_subst::empty(), b_fvar, a);
    Ok((s, mvar_id_of(&e)))
}

/// `observing? x` in `MetaM`.
fn observing<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<Option<T>> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(
        m,
        |m| x(m).map(Some),
        |m, _| {
            m.restore(&s)?;
            Ok(None)
        },
    )
}

/// `substVar? mvarId hFVarId`.
pub fn subst_var_q(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &FVarId) -> MetaResult<Option<MVarId>> {
    observing(m, |m| subst_var(m, mvar_id, h))
}

/// `subst? mvarId hFVarId`.
pub fn subst_q(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &FVarId) -> MetaResult<Option<MVarId>> {
    observing(m, |m| subst(m, mvar_id, h))
}

/// `substCore? mvarId hFVarId symm fvarSubst clearH tryToSkip`.
pub fn subst_core_q(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    h: &FVarId,
    symm: bool,
    fvar_subst: FVarSubst,
    clear_h: bool,
    try_to_skip: bool,
) -> MetaResult<Option<(FVarSubst, MVarId)>> {
    observing(m, |m| {
        subst_core(m, mvar_id, h, symm, fvar_subst, clear_h, try_to_skip)
    })
}

/// `trySubstVar mvarId hFVarId`.
pub fn try_subst_var(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &FVarId) -> MetaResult<MVarId> {
    Ok(subst_var_q(m, mvar_id, h)?.unwrap_or_else(|| mvar_id.clone()))
}

/// `trySubst mvarId hFVarId`.
pub fn try_subst(m: &mut MetaM<'_>, mvar_id: &MVarId, h: &FVarId) -> MetaResult<MVarId> {
    Ok(subst_q(m, mvar_id, h)?.unwrap_or_else(|| mvar_id.clone()))
}

/// `substSomeVar? mvarId`: the first declaration `subst?` eliminates.
pub fn subst_some_var_q(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<Option<MVarId>> {
    m.with_mvar_context(mvar_id, |m| {
        let lctx = m.lctx();
        for d in calls::lctx_decls(&lctx) {
            let f = decl_fvar_id(&d);
            if let Some(g) = subst_q(m, mvar_id, &f)? {
                return Ok(Some(g));
            }
        }
        Ok(None)
    })
}

/// `substVars mvarId`: `substSomeVar?` until nothing is eliminated.
pub fn subst_vars(m: &mut MetaM<'_>, mvar_id: &MVarId) -> MetaResult<MVarId> {
    let mut g = mvar_id.clone();
    while let Some(g2) = subst_some_var_q(m, &g)? {
        g = g2;
    }
    Ok(g)
}

fn decl_fvar_id(d: &lean_types::lean::local_context::LocalDecl) -> FVarId {
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            fvar_id.clone()
        }
        _ => unreachable!(),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;
    use lean_types::{Option as LOption, Prod};

    fn lopt<T: lean_obj::Value>(o: Option<T>) -> LOption<T> {
        match o {
            Some(v) => LOption::some(v),
            None => LOption::none(),
        }
    }

    fn pair(r: (FVarSubst, MVarId)) -> Prod<FVarSubst, MVarId> {
        Prod::new(r.0, r.1)
    }

    #[lean_obj::lean_export("Lean.Meta.substCore", boxed)]
    pub fn subst_core(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h_fvar_id: FVarId,
        symm: bool,
        fvar_subst: FVarSubst,
        clear_h: bool,
        try_to_skip: bool,
    ) -> MetaResult<Prod<FVarSubst, MVarId>> {
        super::subst_core(
            m,
            &mvar_id,
            &h_fvar_id,
            symm,
            fvar_subst,
            clear_h,
            try_to_skip,
        )
        .map(pair)
    }

    #[lean_obj::lean_export("Lean.Meta.heqToEq", boxed)]
    pub fn heq_to_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        try_to_clear: bool,
    ) -> MetaResult<Prod<FVarId, MVarId>> {
        let (f, g) = super::heq_to_eq(m, &mvar_id, &fvar_id, try_to_clear)?;
        Ok(Prod::new(f, g))
    }

    #[lean_obj::lean_export("Lean.Meta.substVar", boxed)]
    pub fn subst_var(m: &mut MetaM<'_>, mvar_id: MVarId, x: FVarId) -> MetaResult<MVarId> {
        super::subst_var(m, &mvar_id, &x)
    }

    #[lean_obj::lean_export("Lean.Meta.substEq", boxed)]
    pub fn subst_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h_fvar_id: FVarId,
        fvar_subst: FVarSubst,
    ) -> MetaResult<Prod<FVarSubst, MVarId>> {
        super::subst_eq(m, &mvar_id, &h_fvar_id, fvar_subst).map(pair)
    }

    #[lean_obj::lean_export("Lean.Meta.subst", boxed)]
    pub fn subst(m: &mut MetaM<'_>, mvar_id: MVarId, h: FVarId) -> MetaResult<MVarId> {
        super::subst(m, &mvar_id, &h)
    }

    #[lean_obj::lean_export("Lean.Meta.introSubstEq", boxed)]
    pub fn intro_subst_eq(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        subst_lhs: bool,
    ) -> MetaResult<Prod<FVarSubst, MVarId>> {
        super::intro_subst_eq(m, &mvar_id, subst_lhs).map(pair)
    }

    #[lean_obj::lean_export("Lean.Meta.substVar?", boxed)]
    pub fn subst_var_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h: FVarId,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(lopt(super::subst_var_q(m, &mvar_id, &h)?))
    }

    #[lean_obj::lean_export("Lean.Meta.subst?", boxed)]
    pub fn subst_q(m: &mut MetaM<'_>, mvar_id: MVarId, h: FVarId) -> MetaResult<LOption<MVarId>> {
        Ok(lopt(super::subst_q(m, &mvar_id, &h)?))
    }

    #[lean_obj::lean_export("Lean.Meta.substCore?", boxed)]
    pub fn subst_core_q(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        h: FVarId,
        symm: bool,
        fvar_subst: FVarSubst,
        clear_h: bool,
        try_to_skip: bool,
    ) -> MetaResult<LOption<Prod<FVarSubst, MVarId>>> {
        let r = super::subst_core_q(m, &mvar_id, &h, symm, fvar_subst, clear_h, try_to_skip)?;
        Ok(lopt(r.map(pair)))
    }

    #[lean_obj::lean_export("Lean.Meta.trySubstVar", boxed)]
    pub fn try_subst_var(m: &mut MetaM<'_>, mvar_id: MVarId, h: FVarId) -> MetaResult<MVarId> {
        super::try_subst_var(m, &mvar_id, &h)
    }

    #[lean_obj::lean_export("Lean.Meta.trySubst", boxed)]
    pub fn try_subst(m: &mut MetaM<'_>, mvar_id: MVarId, h: FVarId) -> MetaResult<MVarId> {
        super::try_subst(m, &mvar_id, &h)
    }

    #[lean_obj::lean_export("Lean.Meta.substSomeVar?", boxed)]
    pub fn subst_some_var_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
        Ok(lopt(super::subst_some_var_q(m, &mvar_id)?))
    }

    #[lean_obj::lean_export("Lean.Meta.substVars", boxed)]
    pub fn subst_vars(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
        super::subst_vars(m, &mvar_id)
    }
}
