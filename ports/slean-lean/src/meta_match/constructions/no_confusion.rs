//! `Lean.Meta.Constructions.NoConfusion` (`Lean/Meta/Constructions/NoConfusion.lean`):
//! `noConfusionType`, `noConfusion` and the per-constructor `noConfusion` lemmas.

use super::*;
use crate::core::rt::message::of_name;
use crate::core::rt::options::get_bool;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use crate::meta::basic::LocalDeclExt;
use lean_obj::{LArray, LString};
use lean_types::lean::aux_recursor::{NoConfusionInfo, NoConfusionInfoApi};
use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi, InductiveValApi};
use lean_types::lean::expr::{BinderInfo, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::ContextApi;
use lean_types::lean::metavar_context::MetavarKind;

names! {
    MK_NO_CONFUSION = "Meta.mkNoConfusion";
    EQ = "Eq";
    NAT = "Nat";
    DITE = "dite";
    NAT_DEC_EQ = "Nat.decEq";
    NOT = "Not";
    EQ_PROP_INTRO = "Eq.propIntro";
    NO_CONFUSION_ENUM = "noConfusionEnum";
    NO_CONFUSION_TYPE_ENUM = "noConfusionTypeEnum";
    H = "h";
    P = "P";
    K = "k";
    X = "x";
    pub(crate) Y = "y";
    pub(crate) V = "v";
    pub(crate) PP = "p";
    EQN = "eq";
}

fn levels(lps: &List<Name>) -> Vec<Level> {
    vec_of(lps).into_iter().map(Level::param).collect()
}

fn concat(parts: &[&[Expr]]) -> Vec<Expr> {
    parts.iter().flat_map(|p| p.iter().cloned()).collect()
}

fn beta(f: Expr, args: &[Expr]) -> Expr {
    crate::data::vocab::expr2::beta(f, larray(args))
}

/// `withPrimedNames xs k`: `k` with a `'` appended to the user names of `xs`.
pub fn with_primed_names<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let ctx = m.context().clone();
    let mut lctx = ctx.lctx().clone();
    for decl in lctx_decls(ctx.lctx()) {
        if xs.contains(&mk_fvar(decl.fvar_id())) {
            let n = slean_init::core_data::init::meta::defs::name_append_after(
                local_decl_user_name(&decl),
                LString::new("'"),
            );
            lctx = crate::data::vocab::local_context::lctx_set_user_name(
                lctx,
                decl.fvar_id().clone(),
                n,
            );
        }
    }
    m.with_meta_ctx(&ctx.with_lctx(lctx), k)
}

/// `withImplicitBinderInfos bs k`.
pub fn with_implicit_binder_infos<T>(
    m: &mut MetaM<'_>,
    bs: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let ctx = m.context().clone();
    let mut lctx = ctx.lctx().clone();
    for b in bs {
        lctx = crate::data::vocab::local_context::lctx_set_binder_info(
            lctx,
            fvar_id_of(b),
            BinderInfo::Implicit,
        );
    }
    m.with_meta_ctx(&ctx.with_lctx(lctx), k)
}

fn binding_domain(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => default_expr(),
    }
}

fn fvar_user_name(m: &mut MetaM<'_>, x: &Expr) -> R<Name> {
    let d = m.get_fvar_local_decl(x)?;
    Ok(local_decl_user_name(&d))
}

/// `mkNoConfusionCtorArg ctorName P`: `fun xs1 fields1 xs2 fields2 => (f1 = f2 → …) → P` over the
/// non-proof fields.
pub fn mk_no_confusion_ctor_arg(m: &mut MetaM<'_>, ctor_name: &Name, p: &Expr) -> R<Expr> {
    let ctor_info = get_const_info_ctor(m, ctor_name)?;
    let ty = ctor_info.to_constant_val().r#type().clone();
    let np = small(ctor_info.num_params());
    m.forall_telescope_reducing_aux(ty.clone(), Some(np), false, false, |m, xs1, t1| {
        let xs1 = xs1.to_vec();
        m.forall_telescope_reducing(t1, false, false, |m, fields1, _| {
            let fields1 = fields1.to_vec();
            m.forall_telescope_reducing_aux(ty.clone(), Some(np), false, false, |m, xs2, t2| {
                let xs2 = xs2.to_vec();
                with_primed_names(m, &xs2, |m| {
                    m.forall_telescope_reducing(t2, false, false, |m, fields2, _| {
                        let fields2 = fields2.to_vec();
                        with_primed_names(m, &fields2, |m| {
                            let mut t = p.clone();
                            for (f1, f2) in fields1.iter().rev().zip(fields2.iter().rev()) {
                                if crate::meta::infer_type::exports::is_proof(m, f1.clone())? {
                                    continue;
                                }
                                let name =
                                    slean_init::core_data::init::meta::defs::name_append_after(
                                        fvar_user_name(m, f1)?,
                                        LString::new("_eq"),
                                    );
                                let eq = mk_eq_heq(m, f1.clone(), f2.clone())?;
                                t = Expr::forall_e(name, eq, t, BinderInfo::Default);
                            }
                            mk_lambda_fvars(m, &concat(&[&xs1, &fields1, &xs2, &fields2]), t)
                        })
                    })
                })
            })
        })
    })
}

/// `mkNoConfusionTypeName indName`.
pub fn mk_no_confusion_type_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), LString::new("noConfusionType"))
}

fn linear_option(m: &MetaM<'_>) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::constructions::no_confusion::LINEAR_NO_CONFUSION_TYPE
            .get(),
    );
    get_bool(m.options(), &name, default)
}

/// `canUseLinear indName`.
pub fn can_use_linear(m: &mut MetaM<'_>, ind_name: &Name) -> R<bool> {
    if !linear_option(m) {
        return Ok(false);
    }
    if !has_const(m, EQ_PROP_INTRO.get()) {
        return Ok(false);
    }
    if !has_const(m, &super::ctor_elim_name(ind_name)) {
        return Ok(false);
    }
    Ok(true)
}

/// `mkIfNatEq P e1 e2 then else`: `if h : e1 = e2 then then h else else h`.
pub fn mk_if_nat_eq(
    m: &mut MetaM<'_>,
    p: &Expr,
    e1: &Expr,
    e2: &Expr,
    then_: impl FnOnce(&mut MetaM<'_>, Expr) -> R<Expr>,
    else_: impl FnOnce(&mut MetaM<'_>, Expr) -> R<Expr>,
) -> R<Expr> {
    let one = Level::succ(Level::zero());
    let heq = mk_app_n(
        mk_const(EQ.get().clone(), list(vec![one])),
        &[mk_const0(NAT.get()), e1.clone(), e2.clone()],
    );
    let u = get_level(m, p)?;
    let e = mk_app_n(
        mk_const(DITE.get().clone(), list(vec![u])),
        &[
            p.clone(),
            heq.clone(),
            mk_app_n(mk_const0(NAT_DEC_EQ.get()), &[e1.clone(), e2.clone()]),
        ],
    );
    let t = with_local_decl_d(m, H.get().clone(), heq.clone(), |m, h| {
        let b = then_(m, h.clone())?;
        mk_lambda_fvars(m, &[h], b)
    })?;
    let e = Expr::app(e, t);
    let not_heq = Expr::app(mk_const0(NOT.get()), heq);
    let f = with_local_decl_d(m, H.get().clone(), not_heq, |m, h| {
        let b = else_(m, h.clone())?;
        mk_lambda_fvars(m, &[h], b)
    })?;
    Ok(Expr::app(e, f))
}

fn split_cases_on_levels(m: &mut MetaM<'_>, cases_on_lps: &List<Name>) -> R<(Level, Vec<Level>)> {
    let lv = levels(cases_on_lps);
    match lv.split_first() {
        Some((v, us)) => Ok((v.clone(), us.to_vec())),
        None => throw_error(m, m!("unexpected universe levels on `casesOn`")),
    }
}

fn cons_level(v: Level, us: &[Level]) -> List<Level> {
    let mut l = vec![v];
    l.extend(us.iter().cloned());
    list(l)
}

/// `mkNoConfusionType indName`: declares `indName.noConfusionType`.
pub fn mk_no_confusion_type(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let decl_name = mk_no_confusion_type_name(ind_name);
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkNoConfusionType",
            "Lean.Meta.Constructions.NoConfusion",
            74,
            60,
        );
    };
    let use_linear = info.ctors().len() > 2
        && linear_option(m)
        && has_const(m, &super::ctor_elim_name(ind_name));
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let (v, us) = split_cases_on_levels(m, cases_on_info.level_params())?;
    let e0 = mk_const(
        cases_on_name.clone(),
        cons_level(Level::succ(v.clone()), &us),
    );
    let t = infer_type(m, &e0)?;
    let p_type = Expr::sort(v.clone());
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ctors = vec_of(info.ctors());
    let e = with_local_decl_d(m, P.get().clone(), p_type.clone(), |m, p| {
        m.forall_telescope_reducing_aux(t.clone(), Some(np), false, false, |m, xs1, t1| {
            let xs1 = xs1.to_vec();
            m.forall_telescope_reducing_aux(t.clone(), Some(np), false, false, |m, xs2, t2| {
                let xs2 = xs2.to_vec();
                with_primed_names(m, &xs2, |m| {
                    let e = mk_app_n(e0.clone(), &xs1);
                    let d1 = binding_domain(&whnf_d(m, &t1)?);
                    let motive1 = m.forall_telescope(d1, false, |m, ys, _| mk_lambda_fvars(m, ys, p_type.clone()))?;
                    let t1 = crate::meta::basic_misc::exports::instantiate_forall(m, t1.clone(), &larray(std::slice::from_ref(&motive1)))?;
                    let e = Expr::app(e, motive1.clone());
                    let d2 = binding_domain(&whnf_d(m, &t2)?);
                    let motive2 = m.forall_telescope(d2, false, |m, ys, _| mk_lambda_fvars(m, ys, p_type.clone()))?;
                    let t2 = crate::meta::basic_misc::exports::instantiate_forall(m, t2.clone(), &larray(std::slice::from_ref(&motive2)))?;
                    m.forall_telescope_reducing_aux(t1, Some(ni + 1), false, false, |m, ysx1, t1| {
                        let ysx1 = ysx1.to_vec();
                        m.forall_telescope_reducing_aux(t2.clone(), Some(ni + 1), false, false, |m, ysx2, _| {
                            let ysx2 = ysx2.to_vec();
                            with_primed_names(m, &ysx2, |m| {
                                let e = mk_app_n(e.clone(), &ysx1);
                                let alt_types = vec_of_array(&crate::meta::infer_type::exports::arrow_domains_n(m, nat(info.ctors().len()), t1.clone())?);
                                let mut alts = Vec::new();
                                for (i, alt_type) in alt_types.iter().enumerate() {
                                    let alt = m.forall_telescope(alt_type.clone(), false, |m, zs1, _| {
                                        let zs1 = zs1.to_vec();
                                        let con_name = ctors.get(i).cloned().unwrap_or_else(crate::meta_match::names::anonymous);
                                        if use_linear {
                                            let ctor_idx_app = mk_app_n(
                                                mk_const(super::ctor_idx_name(ind_name), list(us.clone())),
                                                &concat(&[&xs2, &ysx2]),
                                            );
                                            let alt = mk_if_nat_eq(
                                                m,
                                                &p_type,
                                                &ctor_idx_app,
                                                &Expr::lit(lean_types::lean::expr::Literal::nat_val(nat(i))),
                                                |m, h| {
                                                    let with_name = super::constructor_elim_name(ind_name, &con_name);
                                                    let e = mk_const(with_name, cons_level(Level::succ(v.clone()), &us));
                                                    let e = mk_app_n(e, &concat(&[&xs2, std::slice::from_ref(&motive2), &ysx2, &[h]]));
                                                    let et = infer_type(m, &e)?;
                                                    let d = binding_domain(&whnf(m, &et)?);
                                                    let arg = m.forall_telescope_reducing(d, false, false, |m, zs2, _| {
                                                        let zs2 = zs2.to_vec();
                                                        let k = mk_no_confusion_ctor_arg(m, &con_name, &p)?;
                                                        let k = beta(k, &concat(&[&xs1, &zs1, &xs2, &zs2]));
                                                        let t = mk_arrow(m, k, p.clone())?;
                                                        mk_lambda_fvars(m, &zs2, t)
                                                    })?;
                                                    Ok(Expr::app(e, arg))
                                                },
                                                |_, _| Ok(p.clone()),
                                            )?;
                                            mk_lambda_fvars(m, &zs1, alt)
                                        } else {
                                            let alt = mk_const(cases_on_name.clone(), cons_level(Level::succ(v.clone()), &us));
                                            let alt = mk_app_n(alt, &concat(&[&xs2, std::slice::from_ref(&motive2), &ysx2]));
                                            let t2 = infer_type(m, &alt)?;
                                            let alt_types2 = vec_of_array(&crate::meta::infer_type::exports::arrow_domains_n(m, nat(info.ctors().len()), t2)?);
                                            let mut alts2 = Vec::new();
                                            for (j, alt_type2) in alt_types2.iter().enumerate() {
                                                alts2.push(m.forall_telescope(alt_type2.clone(), false, |m, zs2, _| {
                                                    if i == j {
                                                        let k = mk_no_confusion_ctor_arg(m, &con_name, &p)?;
                                                        let k = beta(k, &concat(&[&xs1, &zs1, &xs2, zs2]));
                                                        let t = mk_arrow(m, k, p.clone())?;
                                                        mk_lambda_fvars(m, zs2, t)
                                                    } else {
                                                        mk_lambda_fvars(m, zs2, p.clone())
                                                    }
                                                })?);
                                            }
                                            let alt = mk_app_n(alt, &alts2);
                                            mk_lambda_fvars(m, &zs1, alt)
                                        }
                                    })?;
                                    alts.push(alt);
                                }
                                let e = mk_app_n(e, &alts);
                                mk_lambda_fvars(m, &concat(&[std::slice::from_ref(&p), &xs1, &ysx1, &xs2, &ysx2]), e)
                            })
                        })
                    })
                })
            })
        })
    })?;
    let ty = infer_type(m, &e)?;
    let dv = mk_definition_val_inferring_unsafe(
        m,
        decl_name.clone(),
        cases_on_info.level_params().clone(),
        ty,
        e,
        ReducibilityHints::abbrev(),
    );
    add_decl(m, Declaration::defn_decl(dv))?;
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
    });
    add_protected(m, &decl_name);
    set_reducible_attribute(m, &decl_name);
    Ok(())
}

fn eq_name(xs_len: usize, eqs_len: usize) -> Name {
    if xs_len > 1 {
        append_index_after(EQN.get(), eqs_len + 1)
    } else {
        EQN.get().clone()
    }
}

/// `withEqTelescope xs ys k`.
fn with_eq_telescope<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    ys: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    with_eq_telescope_go(m, xs.len(), xs, ys, Vec::new(), Box::new(k))
}

/// `withEqTelescope.go`: an equality hypothesis per remaining pair.
fn with_eq_telescope_go<T>(
    m: &mut MetaM<'_>,
    n: usize,
    xs: &[Expr],
    ys: &[Expr],
    eqs: Vec<Expr>,
    k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T> + '_>,
) -> R<T> {
    match (xs.split_first(), ys.split_first()) {
        (Some((x, xs2)), Some((y, ys2))) => {
            let eq = mk_eq_heq(m, x.clone(), y.clone())?;
            let name = eq_name(n, eqs.len());
            with_local_decl_d(m, name, eq, |m, v| {
                let mut eqs = eqs;
                eqs.push(v);
                with_eq_telescope_go(m, n, xs2, ys2, eqs, k)
            })
        }
        _ => k(m, eqs),
    }
}

/// `withNeededEqTelescope xs ys k`: like `withEqTelescope`, with `rfl` for the leading
/// definitionally equal pairs.
fn with_needed_eq_telescope<T>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    ys: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<T>,
) -> R<T> {
    with_needed_eq_telescope_go(m, xs.len(), xs, ys, Vec::new(), Vec::new(), Box::new(k))
}

/// `withNeededEqTelescope.go`.
#[allow(clippy::type_complexity)]
fn with_needed_eq_telescope_go<T>(
    m: &mut MetaM<'_>,
    n: usize,
    xs: &[Expr],
    ys: &[Expr],
    vs: Vec<Expr>,
    eqs: Vec<Expr>,
    k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<T> + '_>,
) -> R<T> {
    match (xs.split_first(), ys.split_first()) {
        (Some((x, xs2)), Some((y, ys2))) => {
            // `if !xs'.isEmpty && (← isDefEq x y)`: the `isDefEq` runs first, always.
            let defeq = is_def_eq(m, x, y)?;
            if !xs2.is_empty() && defeq {
                let eq = mk_eq_refl(m, x.clone())?;
                let mut eqs = eqs;
                eqs.push(eq);
                with_needed_eq_telescope_go(m, n, xs2, ys2, vs, eqs, k)
            } else {
                let eq = mk_eq_heq(m, x.clone(), y.clone())?;
                let name = eq_name(n, eqs.len());
                with_local_decl_d(m, name, eq, |m, v| {
                    let mut vs = vs;
                    vs.push(v.clone());
                    let mut eqs = eqs;
                    eqs.push(v);
                    with_needed_eq_telescope_go(m, n, xs2, ys2, vs, eqs, k)
                })
            }
        }
        _ => k(m, vs, eqs),
    }
}

fn expr_list(es: &[Expr]) -> lean_types::lean::message::MessageData {
    of_expr_list(es)
}

/// `mkEqNDRecTelescope motive e xs ys`.
pub fn mk_eq_nd_rec_telescope(
    m: &mut MetaM<'_>,
    motive: &Expr,
    e: &Expr,
    xs: &[Expr],
    ys: &[Expr],
) -> R<Expr> {
    trace(m, MK_NO_CONFUSION.get(), || {
        m!(
            "mkEqNDRecTelescope: ",
            e,
            ", xs = ",
            expr_list(xs),
            ", ys = ",
            expr_list(ys)
        )
    })?;
    if xs.len() != ys.len() {
        return crate::meta::imports::panic_meta(
            m,
            "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkEqNDRecTelescope",
            "Lean.Meta.Constructions.NoConfusion",
            192,
            2,
            "assertion violation: xs.size == ys.size\n  ",
        );
    }
    with_eq_telescope(m, xs, ys, |m, eqs| {
        let result = mk_fresh_expr_mvar(
            m,
            Some(beta(motive.clone(), ys)),
            MetavarKind::Natural,
            crate::meta_match::names::anonymous(),
        )?;
        let mut mvar_id = mvar_id_of(&result);
        let mut subst = subst_empty();
        for eq in &eqs {
            let eq = subst_get(&subst, &fvar_id_of(eq));
            m.with_mvar_context(&mvar_id, |m| {
                trace(m, MK_NO_CONFUSION.get(), || m!("substituting ", eq))
            })?;
            let r = crate::meta::meta_tactic::subst::exports::subst_eq(
                m,
                mvar_id.clone(),
                fvar_id_of(&eq),
                subst.clone(),
            )?;
            subst = r.fst().clone();
            mvar_id = r.snd().clone();
        }
        let e = expr_apply_fvar_subst(&subst, e);
        m.with_mvar_context(&mvar_id, |m| {
            trace_m(m, MK_NO_CONFUSION.get(), |m| {
                let t = infer_type(m, &e)?;
                Ok(m!("assigning ", e, " : ", t, " to\n", of_goal(&mvar_id)))
            })
        })?;
        assign(m, &mvar_id, e);
        let r = instantiate_mvars(m, result);
        mk_lambda_fvars(m, &eqs, r)
    })
}

/// `mkNoConfusionCoreImp indName`: declares `indName.noConfusion`.
pub fn mk_no_confusion_core_imp(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let decl_name = Name::str(ind_name.clone(), LString::new("noConfusion"));
    let no_confusion_type_name = mk_no_confusion_type_name(ind_name);
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkNoConfusionCoreImp",
            "Lean.Meta.Constructions.NoConfusion",
            213,
            60,
        );
    };
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let (v, us) = split_cases_on_levels(m, cases_on_info.level_params())?;
    trace(m, MK_NO_CONFUSION.get(), || {
        m!("mkNoConfusionCoreImp for ", decl_name)
    })?;
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ty0 = infer_type(
        m,
        &mk_const(no_confusion_type_name.clone(), cons_level(v.clone(), &us)),
    )?;
    let ctors = vec_of(info.ctors());
    let e = m.forall_telescope_reducing_aux(ty0, Some(1), false, false, |m, xs, t| {
        let p = xs.first().cloned().unwrap_or_else(default_expr);
        m.forall_telescope_reducing_aux(t, Some(np + ni + 1), false, false, |m, xs1, t| {
            let xs1 = xs1.to_vec();
            m.forall_telescope_reducing_aux(t, Some(np + ni + 1), false, false, |m, xs2, _| {
                let xs2 = xs2.to_vec();
                let mut bs = concat(&[&xs1, &xs2]);
                bs.push(p.clone());
                with_implicit_binder_infos(m, &bs, |m| {
                    let params1 = xs1[..np.min(xs1.len())].to_vec();
                    let ysx1 = xs1[np.min(xs1.len())..].to_vec();
                    let target1 = mk_app_n(
                        mk_const(no_confusion_type_name.clone(), cons_level(v.clone(), &us)),
                        &concat(&[std::slice::from_ref(&p), &xs1, &xs1]),
                    );
                    let motive1 = mk_lambda_fvars(m, &ysx1, target1)?;
                    let mut alts = Vec::new();
                    for ctor in &ctors {
                        let ctor_type = infer_type(
                            m,
                            &mk_app_n(mk_const(ctor.clone(), list(us.clone())), &params1),
                        )?;
                        alts.push(m.forall_telescope_reducing(
                            ctor_type,
                            false,
                            false,
                            |m, fs1, _| {
                                let fs1 = fs1.to_vec();
                                let k_type = mk_no_confusion_ctor_arg(m, ctor, &p)?;
                                let k_type =
                                    beta(k_type, &concat(&[&params1, &fs1, &params1, &fs1]));
                                with_local_decl_d(m, K.get().clone(), k_type.clone(), |m, k| {
                                    let mut e = k.clone();
                                    let n = crate::data::vocab::expr::get_num_head_foralls(&k_type);
                                    let eqns = vec_of_array(
                                        &crate::meta::infer_type::exports::arrow_domains_n(
                                            m,
                                            n,
                                            k_type.clone(),
                                        )?,
                                    );
                                    for eqn in &eqns {
                                        if let Some(r) =
                                            crate::data::util::recognizers::eq_q(eqn).get()
                                        {
                                            let x = r.snd().fst().clone();
                                            e = Expr::app(e, mk_eq_refl(m, x)?);
                                        } else if let Some(r) =
                                            crate::data::util::recognizers::heq_q(eqn).get()
                                        {
                                            let x = r.snd().fst().clone();
                                            e = Expr::app(e, mk_heq_refl(m, x)?);
                                        } else {
                                            return throw_error(
                                                m,
                                                m!(
                                                    "unexpected equation ",
                                                    eqn,
                                                    " in `mkNoConfusionCtorArg` for ",
                                                    ctor
                                                ),
                                            );
                                        }
                                    }
                                    let mut zs = fs1.clone();
                                    zs.push(k);
                                    mk_lambda_fvars(m, &zs, e)
                                })
                            },
                        )?);
                    }
                    let e = mk_app_n(
                        mk_const(cases_on_name.clone(), cons_level(v.clone(), &us)),
                        &concat(&[&params1, std::slice::from_ref(&motive1), &ysx1, &alts]),
                    );
                    let target2 = mk_app_n(
                        mk_const(no_confusion_type_name.clone(), cons_level(v.clone(), &us)),
                        &concat(&[std::slice::from_ref(&p), &xs1, &xs2]),
                    );
                    let motive2 = mk_lambda_fvars(m, &xs2, target2)?;
                    let e = mk_eq_nd_rec_telescope(m, &motive2, &e, &xs1, &xs2)?;
                    mk_lambda_fvars(m, &concat(&[std::slice::from_ref(&p), &xs1, &xs2]), e)
                })
            })
        })
    })?;
    let ty = infer_type(m, &e)?;
    let dv = mk_definition_val_inferring_unsafe(
        m,
        decl_name.clone(),
        cases_on_info.level_params().clone(),
        ty,
        e,
        ReducibilityHints::abbrev(),
    );
    add_decl(m, Declaration::defn_decl(dv))?;
    set_reducible_attribute(m, &decl_name);
    let arity = 1 + 3 * (np + ni + 1);
    let lhs_pos = 1 + np + ni;
    let rhs_pos = 1 + 2 * np + 2 * ni + 1;
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::core::aux_recursor::mark_no_confusion(
            env,
            n,
            NoConfusionInfo::regular(nat(arity), nat(lhs_pos), nat(rhs_pos)),
        )
    });
    add_protected(m, &decl_name);
    Ok(())
}

fn whnf_forall(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    crate::meta::meta_basic::exports::whnf_forall(m, e.clone())
}

/// `mkNoConfusionCtors declName`: the per-constructor `ctor.noConfusion` lemmas.
pub fn mk_no_confusion_ctors(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
        return Ok(());
    };
    if !super::cases_on::is_large_eliminating(m, decl_name)? {
        return Ok(());
    }
    if crate::meta::infer_type::exports::is_prop_former_type(
        m,
        ind_val.to_constant_val().r#type().clone(),
    )? {
        return Ok(());
    }
    let rec_info = crate::core::rt::monad_env::get_const_info(
        m,
        crate::data::vocab::declaration::mk_rec_name(decl_name.clone()),
    )?;
    let rec_cval = crate::data::vocab::declaration::to_constant_val(&rec_info);
    let no_confusion_name = Name::str(decl_name.clone(), LString::new("noConfusion"));
    let lv = levels(rec_cval.level_params());
    let Some((v, us)) = lv.split_first() else {
        return throw_error(
            m,
            m!("unexpected number of level parameters in ", rec_cval.name()),
        );
    };
    let (v, us) = (v.clone(), us.to_vec());
    let ni = small(ind_val.num_indices());
    for ctor in vec_of(ind_val.ctors()) {
        let ctor_info = get_const_info_ctor(m, &ctor)?;
        let nf = small(ctor_info.num_fields());
        if nf == 0 {
            continue;
        }
        let np = small(ctor_info.num_params());
        let cty = ctor_info.to_constant_val().r#type().clone();
        m.forall_telescope_reducing_aux(cty, Some(np), false, false, |m, xs, t| {
            let xs = xs.to_vec();
            with_local_decl_d(m, P.get().clone(), Expr::sort(v.clone()), |m, p| {
                m.forall_telescope_reducing_aux(t.clone(), Some(nf), false, false, |m, fields1, _| {
                    let fields1 = fields1.to_vec();
                    m.forall_telescope_reducing_aux(t.clone(), Some(nf), false, false, |m, fields2, _| {
                        let fields2 = fields2.to_vec();
                        with_primed_names(m, &fields2, |m| {
                            let bs = concat(&[&xs, std::slice::from_ref(&p), &fields1, &fields2]);
                            with_implicit_binder_infos(m, &bs, |m| {
                                let ctor1 = mk_app_n(mk_const(ctor.clone(), list(us.clone())), &concat(&[&xs, &fields1]));
                                let ctor2 = mk_app_n(mk_const(ctor.clone(), list(us.clone())), &concat(&[&xs, &fields2]));
                                let t1 = infer_type(m, &ctor1)?;
                                let is1 = vec_of_array(&crate::data::vocab::expr_odb::entries::get_app_args_n(whnf(m, &t1)?, nat(ni)));
                                let t2 = infer_type(m, &ctor2)?;
                                let is2 = vec_of_array(&crate::data::vocab::expr_odb::entries::get_app_args_n(whnf(m, &t2)?, nat(ni)));
                                let mut a = is1.clone();
                                a.push(ctor1.clone());
                                let mut b = is2.clone();
                                b.push(ctor2.clone());
                                with_needed_eq_telescope(m, &a, &b, |m, eqvs, eqs| {
                                    let k_type = mk_no_confusion_ctor_arg(m, &ctor, &p)?;
                                    let k_type = beta(k_type, &concat(&[&xs, &fields1, &xs, &fields2]));
                                    with_local_decl_d(m, K.get().clone(), k_type.clone(), |m, k| {
                                        let mut e = mk_const(no_confusion_name.clone(), cons_level(v.clone(), &us));
                                        e = mk_app_n(
                                            e,
                                            &concat(&[
                                                std::slice::from_ref(&p),
                                                &xs,
                                                &is1,
                                                std::slice::from_ref(&ctor1),
                                                &xs,
                                                &is2,
                                                std::slice::from_ref(&ctor2),
                                            ]),
                                        );
                                        for _ in 0..xs.len() {
                                            let et = infer_type(m, &e)?;
                                            let d = binding_domain(&whnf_forall(m, &et)?);
                                            let eq = whnf(m, &d)?;
                                            if let Some(r) = crate::data::util::recognizers::heq_q(&eq).get() {
                                                let i = r.snd().fst().clone();
                                                e = Expr::app(e, mk_heq_refl(m, i)?);
                                            } else if let Some(r) = crate::data::util::recognizers::eq_q(&eq).get() {
                                                let i = r.snd().fst().clone();
                                                e = Expr::app(e, mk_eq_refl(m, i)?);
                                            } else {
                                                let et = infer_type(m, &e)?;
                                                return throw_error(
                                                    m,
                                                    m!(
                                                        "mkNoConfusion: unexpected equality `",
                                                        eq,
                                                        "` as next argument to",
                                                        crate::data::vocab::message_inline::inline_expr(et)
                                                    ),
                                                );
                                            }
                                        }
                                        for eq in &eqs {
                                            let et = infer_type(m, &e)?;
                                            let needs_heq = crate::data::util::recognizers::is_heq(&binding_domain(&whnf_forall(m, &et)?));
                                            let eq_t = infer_type(m, eq)?;
                                            if needs_heq && crate::data::util::recognizers::is_eq(&eq_t) {
                                                e = Expr::app(e, crate::meta::app_builder::exports::mk_heq_of_eq(m, eq.clone())?);
                                            } else {
                                                e = Expr::app(e, eq.clone());
                                            }
                                        }
                                        e = Expr::app(e, k.clone());
                                        e = crate::meta::app_builder::exports::mk_expected_type_hint(m, e, p.clone())?;
                                        let mut zs = concat(&[&xs, std::slice::from_ref(&p), &fields1, &fields2, &eqvs]);
                                        zs.push(k);
                                        e = mk_lambda_fvars(m, &zs, e)?;
                                        let name = Name::str(ctor.clone(), LString::new("noConfusion"));
                                        let ty = infer_type(m, &e)?;
                                        let dv = mk_definition_val_inferring_unsafe(m, name.clone(), rec_cval.level_params().clone(), ty, e, ReducibilityHints::abbrev());
                                        add_decl(m, Declaration::defn_decl(dv))?;
                                        set_reducible_attribute(m, &name);
                                        let arity = np + 1 + 2 * nf + eqvs.len();
                                        let fields = crate::data::vocab::expr::get_num_head_foralls(&k_type);
                                        modify_env(m, |env| {
                                            crate::core::aux_recursor::mark_no_confusion(env, name, NoConfusionInfo::per_ctor(nat(arity), fields))
                                        });
                                        Ok(())
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })?;
    }
    Ok(())
}

/// `mkNoConfusionCore declName`.
pub fn mk_no_confusion_core(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
        return Ok(());
    };
    if !super::cases_on::is_large_eliminating(m, decl_name)? {
        return Ok(());
    }
    if crate::meta::infer_type::exports::is_prop_former_type(
        m,
        ind_val.to_constant_val().r#type().clone(),
    )? {
        return Ok(());
    }
    mk_no_confusion_type(m, decl_name)?;
    mk_no_confusion_core_imp(m, decl_name)?;
    mk_no_confusion_ctors(m, decl_name)
}

/// `isEnumType declName` (`Lean/MonadEnv.lean`) at `MetaM`.
pub fn is_enum_type(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (decl_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return Ok(false);
    };
    let ty = info.to_constant_val().r#type().clone();
    if !crate::data::vocab::expr::is_prop(&ty)
        && info.all().len() + small(info.num_nested()) == 1
        && small(info.num_indices()) == 0
        && small(info.num_params()) == 0
        && !info.ctors().is_nil()
        && !info.is_rec()
        && !info.is_unsafe()
    {
        for ctor_name in vec_of(info.ctors()) {
            let c = crate::core::rt::monad_env::get_const_info(m, (&ctor_name).clone())?;
            let ConstantInfoOwned::Ctor(cinfo) = c.view_owned() else {
                return Ok(false);
            };
            if small(cinfo.num_fields()) != 0 {
                return Ok(false);
            }
        }
        Ok(true)
    } else {
        Ok(false)
    }
}

/// `mkNoConfusionEnum.mkNoConfusionType enumName`.
fn mk_no_confusion_enum_type(m: &mut MetaM<'_>, enum_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (enum_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkNoConfusionEnum.mkNoConfusionType",
            "Lean.Meta.Constructions.NoConfusion",
            375,
            63,
        );
    };
    let lps = info.to_constant_val().level_params().clone();
    let us = list(levels(&lps));
    let v = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), V.get().clone())?;
    let enum_type = mk_const(enum_name.clone(), us.clone());
    let sort_v = Expr::sort(Level::param(v.clone()));
    let num_ctors = info.ctors().len();
    with_local_decl_d(m, P.get().clone(), sort_v.clone(), |m, p| {
        with_local_decl_d(m, X.get().clone(), enum_type.clone(), |m, x| {
            with_local_decl_d(m, Y.get().clone(), enum_type.clone(), |m, y| {
                let fvs = [p.clone(), x.clone(), y.clone()];
                let decl_type = mk_forall_fvars(m, &fvs, sort_v.clone())?;
                let decl_value = if num_ctors == 1 {
                    let a = mk_arrow(m, p.clone(), p.clone())?;
                    mk_lambda_fvars(m, &fvs, a)?
                } else {
                    let ctor_idx = mk_const(super::ctor_idx_name(enum_name), us.clone());
                    let a = mk_app_m(
                        m,
                        NO_CONFUSION_TYPE_ENUM.get(),
                        &[ctor_idx, p.clone(), x.clone(), y.clone()],
                    )?;
                    mk_lambda_fvars(m, &fvs, a)?
                };
                let decl_name = Name::str(enum_name.clone(), LString::new("noConfusionType"));
                let dv = DefinitionVal::mk(
                    ConstantVal::mk(
                        decl_name.clone(),
                        List::cons(v.clone(), lps.clone()),
                        decl_type,
                    ),
                    decl_value,
                    ReducibilityHints::abbrev(),
                    DefinitionSafety::Safe,
                    List::cons(decl_name.clone(), List::nil()),
                );
                add_decl(m, Declaration::defn_decl(dv))?;
                set_reducible_attribute(m, &decl_name);
                Ok(())
            })
        })
    })
}

/// `mkNoConfusionEnum.mkNoConfusion enumName`.
fn mk_no_confusion_enum_no_confusion(m: &mut MetaM<'_>, enum_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (enum_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkNoConfusionEnum.mkNoConfusion",
            "Lean.Meta.Constructions.NoConfusion",
            402,
            63,
        );
    };
    let lps = info.to_constant_val().level_params().clone();
    let us = list(levels(&lps));
    let v = crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), V.get().clone())?;
    let enum_type = mk_const(enum_name.clone(), us.clone());
    let sort_v = Expr::sort(Level::param(v.clone()));
    let ctor_idx = mk_const(super::ctor_idx_name(enum_name), us.clone());
    let no_confusion_type = mk_const(
        Name::str(enum_name.clone(), LString::new("noConfusionType")),
        List::cons(Level::param(v.clone()), us.clone()),
    );
    let num_ctors = info.ctors().len();
    m.with_local_decl(
        P.get().clone(),
        BinderInfo::Implicit,
        sort_v.clone(),
        |m, p| {
            m.with_local_decl(
                X.get().clone(),
                BinderInfo::Implicit,
                enum_type.clone(),
                |m, x| {
                    m.with_local_decl(
                        Y.get().clone(),
                        BinderInfo::Implicit,
                        enum_type.clone(),
                        |m, y| {
                            let h_type = mk_eq(m, x.clone(), y.clone())?;
                            with_local_decl_d(m, H.get().clone(), h_type, |m, h| {
                                let fvs = [p.clone(), x.clone(), y.clone(), h.clone()];
                                let decl_type = mk_forall_fvars(
                                    m,
                                    &fvs,
                                    mk_app_n(
                                        no_confusion_type.clone(),
                                        &[p.clone(), x.clone(), y.clone()],
                                    ),
                                )?;
                                let body = if num_ctors == 1 {
                                    with_local_decl_d(m, PP.get().clone(), p.clone(), |m, pp| {
                                        mk_lambda_fvars(m, std::slice::from_ref(&pp), pp.clone())
                                    })?
                                } else {
                                    let args = LArray::from_vec(vec![
                                        lean_types::Option::none(),
                                        lean_types::Option::some(ctor_idx.clone()),
                                        lean_types::Option::some(p.clone()),
                                        lean_types::Option::some(x.clone()),
                                        lean_types::Option::some(y.clone()),
                                        lean_types::Option::some(h.clone()),
                                    ]);
                                    crate::meta::app_builder::exports::mk_app_opt_m(
                                        m,
                                        NO_CONFUSION_ENUM.get().clone(),
                                        args,
                                    )?
                                };
                                let decl_value = mk_lambda_fvars(m, &fvs, body)?;
                                let decl_name =
                                    Name::str(enum_name.clone(), LString::new("noConfusion"));
                                let dv = DefinitionVal::mk(
                                    ConstantVal::mk(
                                        decl_name.clone(),
                                        List::cons(v.clone(), lps.clone()),
                                        decl_type,
                                    ),
                                    decl_value,
                                    ReducibilityHints::abbrev(),
                                    DefinitionSafety::Safe,
                                    List::cons(decl_name.clone(), List::nil()),
                                );
                                add_decl(m, Declaration::defn_decl(dv))?;
                                set_reducible_attribute(m, &decl_name);
                                let n = decl_name.clone();
                                modify_env(m, |env| {
                                    crate::core::aux_recursor::mark_no_confusion(
                                        env,
                                        n,
                                        NoConfusionInfo::regular(nat(4), nat(1), nat(2)),
                                    )
                                });
                                Ok(())
                            })
                        },
                    )
                },
            )
        },
    )
}

/// `mkNoConfusionEnum enumName`.
pub fn mk_no_confusion_enum(m: &mut MetaM<'_>, enum_name: &Name) -> R<()> {
    // spec 036 FR5: the `has_const(ctorIdx)` guard was added in v4.35.
    let has_ctor_idx = has_const(m, &super::ctor_idx_name(enum_name));
    if has_const(m, NO_CONFUSION_ENUM.get()) && has_ctor_idx {
        mk_no_confusion_enum_type(m, enum_name)?;
        mk_no_confusion_enum_no_confusion(m, enum_name)
    } else {
        mk_no_confusion_core(m, enum_name)
    }
}

/// `mkNoConfusion declName`.
pub fn mk_no_confusion(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    let msg_name = decl_name.clone();
    with_trace_node(
        m,
        MK_NO_CONFUSION.get(),
        default_trace_result,
        move |_, _| Ok(m!(of_name(&msg_name))),
        |m| {
            if is_enum_type(m, decl_name)? {
                mk_no_confusion_enum(m, decl_name)
            } else {
                mk_no_confusion_core(m, decl_name)
            }
        },
        true,
        "",
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionCtorArg",
        boxed
    )]
    pub fn mk_no_confusion_ctor_arg(m: &mut MetaM<'_>, ctor_name: Name, p: Expr) -> R<Expr> {
        super::mk_no_confusion_ctor_arg(m, &ctor_name, &p)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionTypeName"
    )]
    pub fn mk_no_confusion_type_name(ind_name: Name) -> Name {
        super::mk_no_confusion_type_name(&ind_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.canUseLinear",
        boxed
    )]
    pub fn can_use_linear(m: &mut MetaM<'_>, ind_name: Name) -> R<bool> {
        super::can_use_linear(m, &ind_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionType",
        boxed
    )]
    pub fn mk_no_confusion_type(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_no_confusion_type(m, &ind_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkEqNDRecTelescope",
        boxed
    )]
    pub fn mk_eq_nd_rec_telescope(
        m: &mut MetaM<'_>,
        motive: Expr,
        e: Expr,
        xs: LArray<Expr>,
        ys: LArray<Expr>,
    ) -> R<Expr> {
        super::mk_eq_nd_rec_telescope(m, &motive, &e, &vec_of_array(&xs), &vec_of_array(&ys))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionCoreImp",
        boxed
    )]
    pub fn mk_no_confusion_core_imp(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_no_confusion_core_imp(m, &ind_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionCtors",
        boxed
    )]
    pub fn mk_no_confusion_ctors(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_no_confusion_ctors(m, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionCore",
        boxed
    )]
    pub fn mk_no_confusion_core(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_no_confusion_core(m, &decl_name)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionEnum",
        boxed
    )]
    pub fn mk_no_confusion_enum(m: &mut MetaM<'_>, enum_name: Name) -> R<()> {
        super::mk_no_confusion_enum(m, &enum_name)
    }

    #[lean_obj::lean_export("Lean.mkNoConfusion", boxed)]
    pub fn mk_no_confusion(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::mk_no_confusion(m, &decl_name)
    }
}

/// More private helpers' compiled entries (Lean/Meta/Constructions/NoConfusion.lean): the
/// continuation-passing ones take the compiled continuation.
pub mod private_entries {
    use super::*;
    use lean_obj::{LArray, Obj, Value};

    fn call(m: &mut MetaM<'_>, k: Obj, args: Vec<Obj>) -> R<Obj> {
        lean_obj::closure::Closure::from_obj(k)
            .into_call(m, args)
            .map_err(Value::from_obj)
    }
    fn arr(xs: Vec<Expr>) -> Obj {
        LArray::from_vec(xs).into_obj()
    }
    fn vec_e(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }

    /// `mkIfNatEq P e1 e2 then else`, its branches compiled `Expr → MetaM Expr`s.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkIfNatEq", boxed)]
    pub fn mk_if_nat_eq_e(
        m: &mut MetaM<'_>,
        p: Expr,
        e1: Expr,
        e2: Expr,
        then_: Obj,
        else_: Obj,
    ) -> R<Expr> {
        super::mk_if_nat_eq(
            m,
            &p,
            &e1,
            &e2,
            |m, h| call(m, then_, vec![h.into_obj()]).map(Expr::from_obj),
            |m, h| call(m, else_, vec![h.into_obj()]).map(Expr::from_obj),
        )
    }
    /// `withEqTelescope xs ys k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.withEqTelescope", erased = [0], boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_eq_telescope_e(
        m: &mut MetaM<'_>,
        _inh: &lean_types::init::prelude::Inhabited<Obj>,
        xs: LArray<Expr>,
        ys: LArray<Expr>,
        k: Obj,
    ) -> R<Obj> {
        super::with_eq_telescope(m, &vec_e(&xs), &vec_e(&ys), move |m, eqs| {
            call(m, k, vec![arr(eqs)])
        })
    }
    /// `withEqTelescope.go xs k xs' ys' eqs`.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.withEqTelescope.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn with_eq_telescope_go_e(
        m: &mut MetaM<'_>,
        xs: LArray<Expr>,
        k: Obj,
        xs2: List<Expr>,
        ys2: List<Expr>,
        eqs: LArray<Expr>,
    ) -> R<Obj> {
        let (a, b) = (vec_of(&xs2), vec_of(&ys2));
        super::with_eq_telescope_go(
            m,
            xs.len(),
            &a,
            &b,
            vec_e(&eqs),
            Box::new(move |m, eqs| call(m, k, vec![arr(eqs)])),
        )
    }
    /// `withNeededEqTelescope xs ys k`.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.withNeededEqTelescope", erased = [0], boxed, red_arg(x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn with_needed_eq_telescope_e(
        m: &mut MetaM<'_>,
        _inh: &lean_types::init::prelude::Inhabited<Obj>,
        xs: LArray<Expr>,
        ys: LArray<Expr>,
        k: Obj,
    ) -> R<Obj> {
        super::with_needed_eq_telescope(m, &vec_e(&xs), &vec_e(&ys), move |m, vs, eqs| {
            call(m, k, vec![arr(vs), arr(eqs)])
        })
    }
    /// `withNeededEqTelescope.go xs k xs' ys' vs eqs`.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.NoConfusion.0.Lean.withNeededEqTelescope.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
    pub fn with_needed_eq_telescope_go_e(
        m: &mut MetaM<'_>,
        xs: LArray<Expr>,
        k: Obj,
        xs2: List<Expr>,
        ys2: List<Expr>,
        vs: LArray<Expr>,
        eqs: LArray<Expr>,
    ) -> R<Obj> {
        let (a, b) = (vec_of(&xs2), vec_of(&ys2));
        super::with_needed_eq_telescope_go(
            m,
            xs.len(),
            &a,
            &b,
            vec_e(&vs),
            vec_e(&eqs),
            Box::new(move |m, vs, eqs| call(m, k, vec![arr(vs), arr(eqs)])),
        )
    }
    /// `mkNoConfusionEnum.mkNoConfusionType enumName`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionEnum.mkNoConfusionType",
        boxed
    )]
    pub fn mk_no_confusion_enum_type_e(m: &mut MetaM<'_>, enum_name: Name) -> R<()> {
        super::mk_no_confusion_enum_type(m, &enum_name)
    }
    /// `mkNoConfusionEnum.mkNoConfusion enumName`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.NoConfusion.0.Lean.mkNoConfusionEnum.mkNoConfusion",
        boxed
    )]
    pub fn mk_no_confusion_enum_no_confusion_e(m: &mut MetaM<'_>, enum_name: Name) -> R<()> {
        super::mk_no_confusion_enum_no_confusion(m, &enum_name)
    }
}
