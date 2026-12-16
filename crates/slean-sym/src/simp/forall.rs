//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Forall.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): simplifying `∀` telescopes (by a custom congruence theorem
//! for all binders at once, `mkForallCongrFor`), arrows and arrow telescopes (through `Arrow`,
//! keeping proofs linear), and propositional domains of `∀` and `∃`.
//!
//! `simpArrowTelescope` and `simpForall'` take Rust closures; their compiled entries wrap the
//! compiled ones they are given. Safe code over lean-types handles, calling compiled Lean
//! through lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::abstract_s::mk_lambda_fvars_s;
use crate::alpha_share_builder::{
    mk_app_s, mk_bvar_s, mk_const_s, mk_forall_s, mk_lambda_s, mk_sort_s, update_forall_s,
};
use crate::expr_match::safe::{app_of, spine};
use crate::infer_type::get_level;
use crate::instantiate_s::instantiate_s;
use crate::name;
use crate::simp::lambda::{mk_forall_fvars, mk_lambda_fvars};
use crate::simp::result::result_get_result_expr;
use crate::simp::simp_m::{
    Res, meta, mk_app_n, mk_const, mk_rfl_result, mk_rfl_result_cd, result_is_context_dependent,
    simp, sym, with_fresh_transient_cache, with_local_decl_s,
};
use crate::sym_m::{get_true_expr, is_false_expr, is_true_expr, share_common};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{MetaM, SimpM, SymM};
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;

slean_version::if_ge_4_36! {
    name! {
        FORALL_PROP_CONGR_DOM = "forall_prop_congr_dom",
        FORALL_PROP_DOMAIN_CONGR = "forall_prop_domain_congr",
    }
}

name! {
    EQ = "Eq",
    EQ_REFL = "Eq.refl",
    EQ_TRANS = "Eq.trans",
    EQ_NDREC = "Eq.ndrec",
    EQ_SUBSTR = "Eq.substr",
    QUOT = "Quot",
    QUOT_LIFT = "Quot.lift",
    QUOT_SOUND = "Quot.sound",
    QUOT_MK = "Quot.mk",
    CONGR_ARG = "congrArg",
    ARROW = "Lean.Arrow",
    EXISTS = "Exists",
    FALSE_ARROW = "Lean.false_arrow",
    FALSE_ARROW_CONGR = "Lean.false_arrow_congr",
    ARROW_TRUE = "Lean.arrow_true",
    ARROW_TRUE_CONGR = "Lean.arrow_true_congr",
    TRUE_ARROW = "Lean.true_arrow",
    TRUE_ARROW_CONGR_LEFT = "Lean.true_arrow_congr_left",
    TRUE_ARROW_CONGR_RIGHT = "Lean.true_arrow_congr_right",
    TRUE_ARROW_CONGR = "Lean.true_arrow_congr",
    ARROW_CONGR_LEFT = "Lean.arrow_congr_left",
    ARROW_CONGR_RIGHT = "Lean.arrow_congr_right",
    ARROW_CONGR = "Lean.arrow_congr",
    IMPLIES_CONGR_LEFT = "implies_congr_left",
    IMPLIES_CONGR_RIGHT = "implies_congr_right",
    IMPLIES_CONGR = "implies_congr",
    EXISTS_PROP_CONGR_DOM = "exists_prop_congr_dom",
    N_P = "p",
    N_Q = "q",
    N_H = "h",
    N_P2 = "p'",
    N_X = "x",
}

/// The universe `0` and `1`.
fn lzero() -> Level {
    Level::zero()
}
fn lone() -> Level {
    Level::succ(Level::zero())
}

/// `mkLambda n .default t b`.
fn lam(n: &Name, t: &Expr, b: Expr) -> Expr {
    Expr::lam(n.clone(), t.clone(), b, BinderInfo::Default)
}

/// `mkForallCongrFor xs` (private): for `xs` the free variables `(x₁ : α₁) … (xₙ : αₙ)`,
/// `∀ p q, (∀ x₁ … xₙ, p x₁ … xₙ = q x₁ … xₙ) → (∀ x₁ … xₙ, p x₁ … xₙ) = (∀ x₁ … xₙ, q x₁ … xₙ)`
/// with its proof (`mkFunextFor`'s, then `Eq.ndrec`).
pub fn mk_forall_congr_for(m: &mut MetaM<'_>, xs: &LArray<Expr>) -> Res<Expr> {
    let prop = Expr::sort(lzero());
    let ty = mk_forall_fvars(m, xs, prop.clone())?;
    let w = slean_meta::infer_type::get_level(m, &ty)?;
    let xs_v: Vec<Expr> = xs.iter().cloned().collect();
    m.with_local_decl(
        N_P.get().clone(),
        BinderInfo::Default,
        ty.clone(),
        |m, p| {
            m.with_local_decl(
                N_Q.get().clone(),
                BinderInfo::Default,
                ty.clone(),
                |m, q| {
                    let eq = mk_app_n(
                        mk_const(EQ.get(), vec![lone()]),
                        vec![
                            prop.clone(),
                            mk_app_n(p.clone(), xs_v.clone()),
                            mk_app_n(q.clone(), xs_v.clone()),
                        ],
                    );
                    let h_ty = mk_forall_fvars(m, xs, eq.clone())?;
                    m.with_local_decl(N_H.get().clone(), BinderInfo::Default, h_ty, |m, h| {
                        let all_eq = mk_forall_fvars(m, xs, eq)?;
                        let eqv = mk_lambda_fvars(
                            m,
                            &LArray::from_vec(vec![p.clone(), q.clone()]),
                            all_eq,
                        )?;
                        let quot_eqv = mk_app_n(
                            mk_const(QUOT.get(), vec![w.clone()]),
                            vec![ty.clone(), eqv.clone()],
                        );
                        m.with_local_decl(
                            N_P2.get().clone(),
                            BinderInfo::Default,
                            quot_eqv.clone(),
                            |m, p2| {
                                let bvar = |i: u64| Expr::bvar(Nat::from_u64(i));
                                let lift = mk_app_n(
                                    mk_const(QUOT_LIFT.get(), vec![w.clone(), lone()]),
                                    vec![
                                        ty.clone(),
                                        eqv.clone(),
                                        prop.clone(),
                                        lam(N_P.get(), &ty, mk_app_n(bvar(0), xs_v.clone())),
                                        lam(
                                            N_P.get(),
                                            &ty,
                                            lam(
                                                N_Q.get(),
                                                &ty,
                                                lam(
                                                    N_H.get(),
                                                    &mk_app_n(eqv.clone(), vec![bvar(1), bvar(0)]),
                                                    mk_app_n(bvar(0), xs_v.clone()),
                                                ),
                                            ),
                                        ),
                                        p2.clone(),
                                    ],
                                );
                                let mut binders = vec![p2.clone()];
                                binders.extend(xs_v.iter().cloned());
                                let extfun_app =
                                    mk_lambda_fvars(m, &LArray::from_vec(binders), lift)?;
                                let quot_sound = mk_app_n(
                                    mk_const(QUOT_SOUND.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), p.clone(), q.clone(), h.clone()],
                                );
                                let quot_mk_p = mk_app_n(
                                    mk_const(QUOT_MK.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), p.clone()],
                                );
                                let quot_mk_q = mk_app_n(
                                    mk_const(QUOT_MK.get(), vec![w.clone()]),
                                    vec![ty.clone(), eqv.clone(), q.clone()],
                                );
                                let p_eq_q = mk_app_n(
                                    mk_const(CONGR_ARG.get(), vec![w.clone(), w.clone()]),
                                    vec![
                                        quot_eqv,
                                        ty.clone(),
                                        quot_mk_p,
                                        quot_mk_q,
                                        extfun_app,
                                        quot_sound,
                                    ],
                                );
                                let lhs =
                                    mk_forall_fvars(m, xs, mk_app_n(p.clone(), xs_v.clone()))?;
                                let rhs =
                                    mk_forall_fvars(m, xs, mk_app_n(q.clone(), xs_v.clone()))?;
                                let motive = mk_lambda_fvars(
                                    m,
                                    &LArray::from_vec(vec![q.clone()]),
                                    mk_app_n(
                                        mk_const(EQ.get(), vec![lone()]),
                                        vec![prop.clone(), lhs.clone(), rhs],
                                    ),
                                )?;
                                let rfl = mk_app_n(
                                    mk_const(EQ_REFL.get(), vec![lone()]),
                                    vec![prop.clone(), lhs],
                                );
                                let result = mk_app_n(
                                    mk_const(EQ_NDREC.get(), vec![lzero(), w.clone()]),
                                    vec![ty.clone(), p.clone(), motive, rfl, q.clone(), p_eq_q],
                                );
                                mk_lambda_fvars(
                                    m,
                                    &LArray::from_vec(vec![p.clone(), q.clone(), h.clone()]),
                                    result,
                                )
                            },
                        )
                    })
                },
            )
        },
    )
}

/// `ArrowInfo` (private): a binder of an arrow telescope.
#[derive(Clone)]
pub struct ArrowInfo {
    pub binder_name: Name,
    pub binder_info: BinderInfo,
    pub u: Level,
    pub v: Level,
}

/// `ToArrowResult` (private).
pub struct ToArrowResult {
    pub arrow: Expr,
    pub infos: Vec<ArrowInfo>,
    pub v: Level,
}

/// `toArrow e` (private): the leading non-dependent arrows of `e` as `Arrow` applications.
pub fn to_arrow(s: &mut SymM<'_>, e: &Expr) -> Res<ToArrowResult> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
        && !slean_data::vocab::expr::has_loose_bvars(body)
    {
        let (n, alpha) = (binder_name.clone(), binder_type.clone());
        let ToArrowResult { arrow, infos, v } = to_arrow(s, body)?;
        let u = get_level(s, alpha.clone())?;
        let c = mk_const_s(
            s,
            ARROW.get().clone(),
            lean_types::List::cons(
                u.clone(),
                lean_types::List::cons(v.clone(), lean_types::List::nil()),
            ),
        )?;
        let f = mk_app_s(s, c, alpha)?;
        let arrow = mk_app_s(s, f, arrow)?;
        let info = ArrowInfo {
            binder_name: n,
            binder_info,
            u: u.clone(),
            v: v.clone(),
        };
        let mut all = vec![info];
        all.extend(infos);
        return Ok(ToArrowResult {
            arrow,
            v: slean_data::vocab::level::mk_level_imax_prime(u, v),
            infos: all,
        });
    }
    let v = get_level(s, e.clone())?;
    Ok(ToArrowResult {
        arrow: e.clone(),
        infos: Vec::new(),
        v,
    })
}

/// `toForall e infos` (private): the `Arrow` applications of `e` back to arrows.
pub fn to_forall(s: &mut SymM<'_>, e: &Expr, infos: &[ArrowInfo]) -> Res<Expr> {
    let Some((info, infos)) = infos.split_first() else {
        return Ok(e.clone());
    };
    let (f, args) = spine(e);
    let Some([alpha, beta]) = app_of(&f, &args, ARROW.get(), 2) else {
        return Ok(e.clone());
    };
    let (alpha, beta) = (alpha.clone(), beta.clone());
    let b = to_forall(s, &beta, infos)?;
    mk_forall_s(s, info.binder_name.clone(), info.binder_info, alpha, b)
}

/// The levels of a constant (`f.constLevels!`) as a vector.
fn const_levels(f: &Expr) -> Vec<Level> {
    slean_data::vocab::expr::const_levels_bang(f)
        .iter()
        .cloned()
        .collect()
}

/// `mkAppS₂ f a b`.
fn mk_app_s2(s: &mut SymM<'_>, f: Expr, a: Expr, b: Expr) -> Res<Expr> {
    let fa = mk_app_s(s, f, a)?;
    mk_app_s(s, fa, b)
}

/// `simpArrows e infos simpBody` (private): an `Arrow` telescope simplified premise by
/// premise, with the `False`/`True` telescope rules; the remaining infos when the telescope
/// survives.
pub fn simp_arrows(
    d: &mut SimpM<'_>,
    e: &Expr,
    infos: &[ArrowInfo],
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
) -> Res<(SResult, Vec<ArrowInfo>)> {
    let Some((info, infos2)) = infos.split_first() else {
        return Ok((simp_body(d, e.clone())?, Vec::new()));
    };
    let (f, args) = spine(e);
    let Some([p, q]) = app_of(&f, &args, ARROW.get(), 2) else {
        return Ok((simp_body(d, e.clone())?, infos.to_vec()));
    };
    let (p, q) = (p.clone(), q.clone());
    let p_r = simp(d, p.clone())?;
    if is_false_expr(sym(d), &result_get_result_expr(&p, &p_r))?
        && slean_data::vocab::level::is_zero(&info.v)
    {
        return Ok(match p_r.view() {
            ResultView::Rfl {
                context_dependent, ..
            } => {
                let t = get_true_expr(sym(d))?;
                (
                    SResult::step(
                        t,
                        Expr::app(mk_const(FALSE_ARROW.get(), vec![]), q),
                        false,
                        context_dependent,
                    ),
                    Vec::new(),
                )
            }
            ResultView::Step {
                proof: h,
                context_dependent,
                ..
            } => {
                let t = get_true_expr(sym(d))?;
                (
                    SResult::step(
                        t,
                        mk_app_n(
                            mk_const(FALSE_ARROW_CONGR.get(), vec![]),
                            vec![p, q, h.clone()],
                        ),
                        false,
                        context_dependent,
                    ),
                    Vec::new(),
                )
            }
            ResultView::_Phantom(..) => unreachable!(),
        });
    }
    let (q_r, infos2) = simp_arrows(d, &q, infos2, simp_body)?;
    if is_true_expr(sym(d), &result_get_result_expr(&q, &q_r))? {
        let cd = result_is_context_dependent(&p_r) || result_is_context_dependent(&q_r);
        let t = get_true_expr(sym(d))?;
        return Ok(match q_r.view() {
            ResultView::Rfl { .. } => (
                SResult::step(
                    t,
                    Expr::app(mk_const(ARROW_TRUE.get(), vec![info.u.clone()]), p),
                    false,
                    cd,
                ),
                Vec::new(),
            ),
            ResultView::Step { proof: h, .. } => (
                SResult::step(
                    t,
                    mk_app_n(
                        mk_const(ARROW_TRUE_CONGR.get(), vec![info.u.clone()]),
                        vec![p, q, h.clone()],
                    ),
                    false,
                    cd,
                ),
                Vec::new(),
            ),
            ResultView::_Phantom(..) => unreachable!(),
        });
    }
    let v_zero = slean_data::vocab::level::is_zero(&info.v);
    let with_info = |infos2: Vec<ArrowInfo>| {
        let mut v = vec![info.clone()];
        v.extend(infos2);
        v
    };
    match (p_r.view(), q_r.view()) {
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => {
            let cd = cd1 || cd2;
            if is_true_expr(sym(d), &p)? && v_zero {
                Ok((
                    SResult::step(
                        q.clone(),
                        Expr::app(mk_const(TRUE_ARROW.get(), vec![]), q),
                        false,
                        cd,
                    ),
                    infos2,
                ))
            } else {
                Ok((mk_rfl_result_cd(cd), infos.to_vec()))
            }
        }
        (
            ResultView::Step {
                e_prime: p2,
                proof: h,
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => {
            let cd = cd1 || cd2;
            if is_true_expr(sym(d), p2)? && v_zero {
                Ok((
                    SResult::step(
                        q.clone(),
                        mk_app_n(
                            mk_const(TRUE_ARROW_CONGR_LEFT.get(), vec![]),
                            vec![p, q, h.clone()],
                        ),
                        false,
                        cd,
                    ),
                    infos2,
                ))
            } else {
                let e2 = mk_app_s2(sym(d), f.clone(), p2.clone(), q.clone())?;
                let proof = mk_app_n(
                    mk_const(ARROW_CONGR_LEFT.get(), const_levels(&f)),
                    vec![p, p2.clone(), q, h.clone()],
                );
                Ok((SResult::step(e2, proof, false, cd), with_info(infos2)))
            }
        }
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: q2,
                proof: h,
                context_dependent: cd2,
                ..
            },
        ) => {
            let cd = cd1 || cd2;
            if is_true_expr(sym(d), &p)? && v_zero {
                Ok((
                    SResult::step(
                        q2.clone(),
                        mk_app_n(
                            mk_const(TRUE_ARROW_CONGR_RIGHT.get(), vec![]),
                            vec![q, q2.clone(), h.clone()],
                        ),
                        false,
                        cd,
                    ),
                    infos2,
                ))
            } else {
                let e2 = mk_app_s2(sym(d), f.clone(), p.clone(), q2.clone())?;
                let proof = mk_app_n(
                    mk_const(ARROW_CONGR_RIGHT.get(), const_levels(&f)),
                    vec![p, q, q2.clone(), h.clone()],
                );
                Ok((SResult::step(e2, proof, false, cd), with_info(infos2)))
            }
        }
        (
            ResultView::Step {
                e_prime: p2,
                proof: h1,
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: q2,
                proof: h2,
                context_dependent: cd2,
                ..
            },
        ) => {
            if is_true_expr(sym(d), p2)? && v_zero {
                Ok((
                    SResult::step(
                        q2.clone(),
                        mk_app_n(
                            mk_const(TRUE_ARROW_CONGR.get(), vec![]),
                            vec![p, q, q2.clone(), h1.clone(), h2.clone()],
                        ),
                        false,
                        cd1 || cd2,
                    ),
                    infos2,
                ))
            } else {
                let e2 = mk_app_s2(sym(d), f.clone(), p2.clone(), q2.clone())?;
                let proof = mk_app_n(
                    mk_const(ARROW_CONGR.get(), const_levels(&f)),
                    vec![p, p2.clone(), q, q2.clone(), h1.clone(), h2.clone()],
                );
                Ok((
                    SResult::step(e2, proof, false, cd1 || cd2),
                    with_info(infos2),
                ))
            }
        }
        _ => unreachable!(),
    }
}

/// `simpArrowTelescope simpBody e`: a telescope of non-dependent arrows simplified through
/// `Arrow`; the result is final.
pub fn simp_arrow_telescope(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    if !slean_data::vocab::expr::is_arrow(e) {
        return Ok(SResult::rfl(false, false));
    }
    let ToArrowResult { arrow, infos, v } = to_arrow(sym(d), e)?;
    let (r, infos) = simp_arrows(d, &arrow, &infos, simp_body)?;
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(mk_rfl_result(true, context_dependent)),
        ResultView::Step {
            e_prime: arrow2,
            proof: h,
            context_dependent,
            ..
        } => {
            let e2 = to_forall(sym(d), arrow2, &infos)?;
            let alpha = Expr::sort(v.clone());
            let v1 = Level::succ(v);
            let refl = |x: &Expr| {
                mk_app_n(
                    mk_const(EQ_REFL.get(), vec![v1.clone()]),
                    vec![alpha.clone(), x.clone()],
                )
            };
            let h = mk_app_n(
                mk_const(EQ_TRANS.get(), vec![v1.clone()]),
                vec![
                    alpha.clone(),
                    e.clone(),
                    arrow.clone(),
                    arrow2.clone(),
                    refl(&arrow),
                    h.clone(),
                ],
            );
            let h = mk_app_n(
                mk_const(EQ_TRANS.get(), vec![v1.clone()]),
                vec![
                    alpha.clone(),
                    e.clone(),
                    arrow2.clone(),
                    e2.clone(),
                    h,
                    refl(&e2),
                ],
            );
            Ok(SResult::step(e2, h, true, context_dependent))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `e.bindingDomain!` / `e.bindingBody!` of an arrow.
fn binding_parts(e: &Expr) -> (Expr, Expr) {
    match e.view() {
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => (binder_type.clone(), body.clone()),
        _ => {
            crate::sym_m::lean_panic(
                "PANIC at Lean.Expr.bindingDomain! Lean.Expr:1031:22: binding expected",
            );
            crate::sym_m::lean_panic(
                "PANIC at Lean.Expr.bindingBody! Lean.Expr:1036:22: binding expected",
            );
            (Expr::bvar(Nat::small(0)), Expr::bvar(Nat::small(0)))
        }
    }
}

/// `simpArrow e`: an arrow `p → q` with both sides simplified.
pub fn simp_arrow(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let (p, q) = binding_parts(&e);
    let pr = simp(d, p.clone())?;
    let qr = simp(d, q.clone())?;
    match (pr.view(), qr.view()) {
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => Ok(mk_rfl_result_cd(cd1 || cd2)),
        (
            ResultView::Step {
                e_prime: p2,
                proof: h,
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => {
            let u = get_level(sym(d), p.clone())?;
            let v = get_level(sym(d), q.clone())?;
            let e2 = update_forall_s(sym(d), &e, p2.clone(), q.clone())?;
            let proof = mk_app_n(
                mk_const(IMPLIES_CONGR_LEFT.get(), vec![u, v]),
                vec![p, p2.clone(), q, h.clone()],
            );
            Ok(SResult::step(e2, proof, false, cd1 || cd2))
        }
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: q2,
                proof: h,
                context_dependent: cd2,
                ..
            },
        ) => {
            let u = get_level(sym(d), p.clone())?;
            let v = get_level(sym(d), q.clone())?;
            let e2 = update_forall_s(sym(d), &e, p.clone(), q2.clone())?;
            let proof = mk_app_n(
                mk_const(IMPLIES_CONGR_RIGHT.get(), vec![u, v]),
                vec![p, q, q2.clone(), h.clone()],
            );
            Ok(SResult::step(e2, proof, false, cd1 || cd2))
        }
        (
            ResultView::Step {
                e_prime: p2,
                proof: h1,
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: q2,
                proof: h2,
                context_dependent: cd2,
                ..
            },
        ) => {
            let u = get_level(sym(d), p.clone())?;
            let v = get_level(sym(d), q.clone())?;
            let e2 = update_forall_s(sym(d), &e, p2.clone(), q2.clone())?;
            let proof = mk_app_n(
                mk_const(IMPLIES_CONGR.get(), vec![u, v]),
                vec![p, p2.clone(), q, q2.clone(), h1.clone(), h2.clone()],
            );
            Ok(SResult::step(e2, proof, false, cd1 || cd2))
        }
        _ => unreachable!(),
    }
}

/// `mkPropDomainCastS p₁ p₂ h a` (private): `h.substr a : p₁` for `h : p₁ = p₂`, `a : p₂`.
pub fn mk_prop_domain_cast_s(s: &mut SymM<'_>, p1: Expr, p2: Expr, h: Expr, a: Expr) -> Res<Expr> {
    let prop = mk_sort_s(s, lzero())?;
    let h = share_common(s, h)?;
    let c = mk_const_s(
        s,
        EQ_SUBSTR.get().clone(),
        lean_types::List::cons(lone(), lean_types::List::nil()),
    )?;
    let b0 = mk_bvar_s(s, Nat::small(0))?;
    let motive = mk_lambda_s(s, N_X.get().clone(), BinderInfo::Default, prop.clone(), b0)?;
    let mut r = c;
    for x in [prop, motive, p2, p1, h, a] {
        r = mk_app_s(s, r, x)?;
    }
    Ok(r)
}

/// `simpForall' simpArrow simpBody e`.
pub fn simp_forall_prime(
    d: &mut SimpM<'_>,
    simp_arrow_fn: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    if slean_data::vocab::expr::is_arrow(e) {
        simp_arrow_fn(d, e.clone())
    } else if slean_meta::infer_type::is_prop(meta(d), e)? {
        slean_version::if_else_ge_4_36!({
            forall_go(d, simp_body, Vec::new(), e.clone(), false)
        } else {
            simp_forall_prime_v435(d, simp_body, e)
        })
    } else {
        Ok(SResult::rfl(false, false))
    }
}

slean_version::if_lt_4_36! {
/// `simpForall'`'s propositional case as v4.35 writes it (spec 036 FR4): the whole dependent
/// telescope opened at once (`forallBoundedTelescope e (getForallTelescopeSize e.bindingBody! 1)`),
/// its body simplified under a fresh transient cache; no domain is simplified.
fn simp_forall_prime_v435(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
) -> Res<SResult> {
    let (_, mut cur) = binding_parts(e);
    let mut n = 1;
    while let ExprView::ForallE { body, .. } = cur.view() {
        if !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0)) {
            break;
        }
        n += 1;
        let b = body.clone();
        cur = b;
    }
    crate::simp::simp_m::forall_bounded_telescope(d, e, n, |d, xs, b| {
        with_fresh_transient_cache(d, |d| {
            let b = share_common(sym(d), b)?;
            let r = simp_body(d, b.clone())?;
            mk_congr(d, &xs, &b, &r, false)
        })
    })
}
}

slean_version::if_ge_4_36! {
/// `simpForall'.under xs k`: `k` with a fresh transient cache under binders.
fn under<R>(d: &mut SimpM<'_>, xs: &[Expr], k: impl FnOnce(&mut SimpM<'_>) -> Res<R>) -> Res<R> {
    if xs.is_empty() {
        k(d)
    } else {
        with_fresh_transient_cache(d, k)
    }
}

/// `simpForall'.close xs e`.
fn close(d: &mut SimpM<'_>, xs: &[Expr], e: &Expr) -> Res<Expr> {
    // v4.37 calls `instantiateRevS` unconditionally (it returns a closed term as is), spec 036 FR4.
    if slean_version::if_else_ge_4_37!({ true } else { slean_data::vocab::expr::has_loose_bvars(e) })
    {
        crate::instantiate_s::instantiate_rev_s(sym(d), e, &LArray::from_vec(xs.to_vec()))
    } else {
        Ok(e.clone())
    }
}

/// `simpForall'.go xs e cd`.
fn forall_go(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    xs: Vec<Expr>,
    e: Expr,
    cd: bool,
) -> Res<SResult> {
    if let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
        && slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0))
    {
        let (n, b) = (binder_name.clone(), body.clone());
        let dom = close(d, &xs, binder_type)?;
        let mut cd = cd;
        if slean_meta::infer_type::is_prop(meta(d), &dom)? {
            let r = under(d, &xs, |d| simp(d, dom.clone()))?;
            match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => cd = cd || context_dependent,
                ResultView::Step {
                    e_prime: d2,
                    proof: h,
                    context_dependent,
                    ..
                } => {
                    let e = close(d, &xs, &e)?;
                    let r2 = simp_prop_domain(d, simp_body, &e, d2.clone(), h.clone())?;
                    return mk_congr(d, &xs, &e, &r2, cd || context_dependent);
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        return with_local_decl_s(d, n, binder_info, dom, |d, x| {
            let mut xs = xs;
            xs.push(x);
            forall_go(d, simp_body, xs, b, cd)
        });
    }
    let b = close(d, &xs, &e)?;
    let r = under(d, &xs, |d| simp_body(d, b.clone()))?;
    mk_congr(d, &xs, &b, &r, cd)
}
}

/// `simpForall'.mkCongr xs b r cd₀`: the result `r` for the body `b` of the telescope `xs`
/// as one for `∀ xs, b`.
fn mk_congr(d: &mut SimpM<'_>, xs: &[Expr], b: &Expr, r: &SResult, cd0: bool) -> Res<SResult> {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(mk_rfl_result_cd(cd0 || context_dependent)),
        ResultView::Step {
            e_prime: b2,
            proof: h,
            done,
            context_dependent,
        } => {
            let cd = cd0 || context_dependent;
            if xs.is_empty() {
                return Ok(SResult::step(b2.clone(), h.clone(), done, cd));
            }
            let xs = LArray::from_vec(xs.to_vec());
            let h = mk_lambda_fvars(meta(d), &xs, h.clone())?;
            let all = mk_forall_fvars(meta(d), &xs, b2.clone())?;
            let e2 = share_common(sym(d), all)?;
            let hcongr = mk_forall_congr_for(meta(d), &xs)?;
            let lb = mk_lambda_fvars(meta(d), &xs, b.clone())?;
            let lb2 = mk_lambda_fvars(meta(d), &xs, b2.clone())?;
            Ok(SResult::step(
                e2,
                mk_app_n(hcongr, vec![lb, lb2, h]),
                false,
                cd,
            ))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

slean_version::if_ge_4_36! {
/// `simpForall'.simpPropDomain e p₂ h`: `∀ a : p₁, q a` with `h : p₁ = p₂`, the body
/// simplified under `a : p₂` with `a` cast back.
fn simp_prop_domain(
    d: &mut SimpM<'_>,
    simp_body: &mut dyn FnMut(&mut SimpM<'_>, Expr) -> Res<SResult>,
    e: &Expr,
    p2: Expr,
    h: Expr,
) -> Res<SResult> {
    let ExprView::ForallE {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = e.view()
    else {
        return crate::simp::simp_m::panic_default(
            d,
            "PANIC at _private.Lean.Meta.Sym.Simp.Forall.0.Lean.Meta.Sym.Simp.simpForall'.simpPropDomain Lean.Meta.Sym.Simp.Forall:284:37: unreachable code has been reached",
        );
    };
    let (n, p1, body) = (binder_name.clone(), binder_type.clone(), body.clone());
    let q1 = Expr::lam(n.clone(), p1.clone(), body.clone(), binder_info);
    with_local_decl_s(d, n, binder_info, p2.clone(), |d, a| {
        with_fresh_transient_cache(d, |d| {
            let h2 = mk_prop_domain_cast_s(sym(d), p1.clone(), p2.clone(), h.clone(), a.clone())?;
            let b = instantiate_s(sym(d), &body, &LArray::from_vec(vec![h2]))?;
            let r = simp_body(d, b.clone())?;
            let xa = LArray::from_vec(vec![a.clone()]);
            match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => {
                    let e2 = crate::abstract_s::mk_forall_fvars_s(sym(d), &xa, &b)?;
                    let proof = mk_app_n(
                        mk_const(FORALL_PROP_CONGR_DOM.get(), vec![]),
                        vec![p1.clone(), p2.clone(), h.clone(), q1.clone()],
                    );
                    Ok(SResult::step(e2, proof, false, context_dependent))
                }
                ResultView::Step {
                    e_prime: b2,
                    proof: hb,
                    context_dependent,
                    ..
                } => {
                    let hb = mk_lambda_fvars(meta(d), &xa, hb.clone())?;
                    let q2 = mk_lambda_fvars(meta(d), &xa, b2.clone())?;
                    let e2 = crate::abstract_s::mk_forall_fvars_s(sym(d), &xa, b2)?;
                    let proof = mk_app_n(
                        mk_const(FORALL_PROP_DOMAIN_CONGR.get(), vec![]),
                        vec![p1.clone(), p2.clone(), q1.clone(), q2, h.clone(), hb],
                    );
                    Ok(SResult::step(e2, proof, false, context_dependent))
                }
                ResultView::_Phantom(..) => unreachable!(),
            }
        })
    })
}
}

/// `simpExistsPropDomain e`: the propositional domain of `∃ a : p₁, q a` simplified, the body
/// left for the simplifier to visit.
pub fn simp_exists_prop_domain(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let (ex, args) = spine(&e);
    let Some([_, fn_]) = app_of(&ex, &args, EXISTS.get(), 2) else {
        return Ok(SResult::rfl(false, false));
    };
    let fn_ = fn_.clone();
    let ExprView::Lam {
        binder_name,
        binder_type,
        body,
        binder_info,
    } = fn_.view()
    else {
        return Ok(SResult::rfl(false, false));
    };
    let (n, p1, body) = (binder_name.clone(), binder_type.clone(), body.clone());
    if !slean_meta::infer_type::is_prop(meta(d), &p1)? {
        return Ok(SResult::rfl(false, false));
    }
    let r = simp(d, p1.clone())?;
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(mk_rfl_result_cd(context_dependent)),
        ResultView::Step {
            e_prime: p2,
            proof: h,
            context_dependent,
            ..
        } => {
            let (p2, h) = (p2.clone(), h.clone());
            let fn2 = with_local_decl_s(d, n, binder_info, p2.clone(), |d, a| {
                let h2 =
                    mk_prop_domain_cast_s(sym(d), p1.clone(), p2.clone(), h.clone(), a.clone())?;
                let b = instantiate_s(sym(d), &body, &LArray::from_vec(vec![h2]))?;
                mk_lambda_fvars_s(sym(d), &LArray::from_vec(vec![a]), &b)
            })?;
            let e2 = mk_app_s2(sym(d), ex.clone(), p2.clone(), fn2)?;
            let proof = mk_app_n(
                mk_const(EXISTS_PROP_CONGR_DOM.get(), vec![]),
                vec![p1, p2, h, fn_.clone()],
            );
            Ok(SResult::step(e2, proof, false, context_dependent))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `simpForall e` (`simpForall' simpArrow simp`).
pub fn simp_forall(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    simp_forall_prime(d, &mut simp_arrow, &mut |d, b| simp(d, b), &e)
}

/// `mkForallCongrFor xs` (the compiled signature's argument forms).
pub fn entry_mk_forall_congr_for(m: &mut MetaM<'_>, xs: LArray<Expr>) -> Res<Expr> {
    mk_forall_congr_for(m, &xs)
}

/// `simpArrowTelescope simpBody e` for a compiled `simpBody`.
pub fn entry_simp_arrow_telescope(
    d: &mut SimpM<'_>,
    simp_body: lean_obj::Obj,
    e: Expr,
) -> Res<SResult> {
    let c = simp_body;
    simp_arrow_telescope(
        d,
        &mut |d, b| crate::simp::simp_m::call_simproc(d, &c, b),
        &e,
    )
}

/// `simpForall' simpArrow simpBody e` for compiled `simpArrow` and `simpBody`.
pub fn entry_simp_forall_prime(
    d: &mut SimpM<'_>,
    simp_arrow: lean_obj::Obj,
    simp_body: lean_obj::Obj,
    e: Expr,
) -> Res<SResult> {
    let (a, b) = (simp_arrow, simp_body);
    simp_forall_prime(
        d,
        &mut |d, x| crate::simp::simp_m::call_simproc(d, &a, x),
        &mut |d, x| crate::simp::simp_m::call_simproc(d, &b, x),
        &e,
    )
}
