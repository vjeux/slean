//! `Lean.Meta.Constructions.CasesOnSameCtor` (`Lean/Meta/Constructions/CasesOnSameCtor.lean`):
//! `casesOn` on two values known to share a constructor (`T.casesOnSameCtor`), and its
//! heterogeneous helper.

use super::*;
use lean_obj::{LArray, LString, Nat};
use lean_types::lean::declaration::{ConstantValApi, ConstructorValApi, InductiveValApi};
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::expr::{BinderInfo, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, DiscrInfo, DiscrInfoApi, MatcherInfo, MatcherInfoApi,
};

crate::meta_match_name! {
    MOTIVE = "motive",
    H = "h",
    EQ = "Eq",
    NAT = "Nat",
    UNIT = "Unit",
    UNIT_UNIT = "Unit.unit",
    HET = "het",
}

fn raw_nat(i: usize) -> Expr {
    Expr::lit(lean_types::lean::expr::Literal::nat_val(nat(i)))
}

fn alt_name(ctor_name: &Name, i: usize) -> Name {
    use lean_types::init::prelude::NameView;
    match ctor_name.view() {
        NameView::Str { str, .. } => Name::str(crate::meta_match::names::anonymous(), str.clone()),
        _ => Name::str(
            crate::meta_match::names::anonymous(),
            LString::new(&format!("alt{}", i + 1)),
        ),
    }
}

fn levels(lps: &List<Name>) -> Vec<Level> {
    vec_of(lps).into_iter().map(Level::param).collect()
}

fn cons_level(v: &Level, us: &[Level]) -> List<Level> {
    let mut l = vec![v.clone()];
    l.extend(us.iter().cloned());
    list(l)
}

fn concat(parts: &[&[Expr]]) -> Vec<Expr> {
    parts.iter().flat_map(|p| p.iter().cloned()).collect()
}

/// `withLocalDeclsDND declInfos k`.
fn with_local_decls_dnd<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T>,
) -> R<T> {
    fn go<T>(
        m: &mut MetaM<'_>,
        decls: &[(Name, Expr)],
        acc: Vec<Expr>,
        k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>) -> R<T> + '_>,
    ) -> R<T> {
        match decls.split_first() {
            Some(((n, t), rest)) => with_local_decl_d(m, n.clone(), t.clone(), |m, x| {
                let mut acc = acc;
                acc.push(x);
                go(m, rest, acc, k)
            }),
            None => k(m, acc),
        }
    }
    go(m, decls, Vec::new(), Box::new(k))
}

/// `TagAttribute.setTag attr decl` (`Lean/Attributes.lean`) at `MetaM`.
pub fn set_tag(
    m: &mut MetaM<'_>,
    attr: &lean_types::lean::attributes::TagAttribute,
    decl: &Name,
) -> R<()> {
    use lean_types::lean::attributes::{AttributeImplApi, AttributeImplCoreApi, TagAttributeApi};
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let env = m.env().clone();
    let attr_name = attr.attr().to_attribute_impl_core().name().clone();
    if crate::env::environment::get_module_idx_for_q(&env, decl)
        .get()
        .is_some()
    {
        return throw_error(
            m,
            m!(
                "Cannot add attribute `[",
                attr_name,
                "]` to declaration `",
                of_const_name(decl),
                "` because it is in an imported module"
            ),
        );
    }
    let ext = attr.ext().clone();
    let env_ext = ext.to_env_extension().clone();
    let mode = env_ext.async_mode().clone();
    if !crate::env::environment::env_ext_async_may_modify(
        ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(&env_ext)),
        env.clone(),
        decl.clone(),
        &mode,
    ) {
        let async_prefix = match crate::env::environment::async_prefix_q(env.clone()).get() {
            Some(p) => m!(" `", p, "`"),
            None => format_nil(),
        };
        return throw_error(
            m,
            m!(
                "Cannot add attribute `[",
                attr_name,
                "]` to declaration `",
                of_const_name(decl),
                "` because it is not from the present async context",
                async_prefix
            ),
        );
    }
    let d = decl.clone();
    modify_env(m, |env| {
        crate::env::typed::persistent_ext_add_entry(
            ext,
            env,
            d.clone(),
            &mode,
            d,
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    Ok(())
}

fn elab_as_elim_set_tag(m: &mut MetaM<'_>, decl: &Name) -> R<()> {
    set_tag(
        m,
        crate::lean_globals::lean::elab::app::ELAB_AS_ELIM.get(),
        decl,
    )
}

/// `mkCasesOnSameCtorHet declName indName`.
pub fn mk_cases_on_same_ctor_het(m: &mut MetaM<'_>, decl_name: &Name, ind_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkCasesOnSameCtorHet",
            "Lean.Meta.Constructions.CasesOnSameCtor",
            30,
            60,
        );
    };
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let lv = levels(cases_on_info.level_params());
    let Some((v, us)) = lv.split_first() else {
        panic!("unexpected universe levels on `casesOn`")
    };
    let (v, us) = (v.clone(), us.to_vec());
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ctors = vec_of(info.ctors());
    let num_ctors = ctors.len();
    let e = m.forall_telescope_reducing_aux(cases_on_info.r#type().clone(), Some(np), false, false, |m, params, t| {
        let params = params.to_vec();
        m.forall_telescope_reducing_aux(t, Some(1), false, false, |m, _, t| {
            m.forall_telescope_reducing_aux(t.clone(), Some(ni + 1), false, false, |m, ism1, _| {
                let ism1 = ism1.to_vec();
                m.forall_telescope_reducing_aux(t.clone(), Some(ni + 1), false, false, |m, ism2, _| {
                    let ism2 = ism2.to_vec();
                    let motive_type = mk_forall_fvars(m, &concat(&[&ism1, &ism2]), Expr::sort(v.clone()))?;
                    m.with_local_decl(MOTIVE.get().clone(), BinderInfo::Implicit, motive_type, |m, motive| {
                        let mut alt_types = Vec::new();
                        for (i, ctor_name) in ctors.iter().enumerate() {
                            let ctor = mk_app_n(mk_const(ctor_name.clone(), list(us.clone())), &params);
                            let ctor_type = infer_type(m, &ctor)?;
                            let e = m.forall_telescope(ctor_type.clone(), false, |m, zs1, ctor_ret1| {
                                let zs1 = zs1.to_vec();
                                let ctor_app1 = mk_app_n(ctor.clone(), &zs1);
                                let ctor_ret1 = whnf(m, &ctor_ret1)?;
                                let mut is1 = get_app_args(&ctor_ret1)[np.min(get_app_args(&ctor_ret1).len())..].to_vec();
                                is1.push(ctor_app1);
                                m.forall_telescope(ctor_type.clone(), false, |m, zs2, ctor_ret2| {
                                    let ctor_app2 = mk_app_n(ctor.clone(), zs2);
                                    let ctor_ret2 = whnf(m, &ctor_ret2)?;
                                    let a2 = get_app_args(&ctor_ret2);
                                    let mut is2 = a2[np.min(a2.len())..].to_vec();
                                    is2.push(ctor_app2);
                                    let e = mk_app_n(motive.clone(), &concat(&[&is1, &is2]));
                                    mk_forall_fvars(m, &concat(&[&zs1, zs2]), e)
                                })
                            })?;
                            alt_types.push((alt_name(ctor_name, i), e));
                        }
                        with_local_decls_dnd(m, &alt_types, |m, alts| {
                            let ctor_idx = mk_const(ctor_idx_name(ind_name), list(us.clone()));
                            let ctor_app1 = mk_app_n(ctor_idx.clone(), &concat(&[&params, &ism1]));
                            let ctor_app2 = mk_app_n(ctor_idx.clone(), &concat(&[&params, &ism2]));
                            let heq_type = mk_eq(m, ctor_app1.clone(), ctor_app2.clone())?;
                            let heq_type2 = mk_eq(m, ctor_app2.clone(), ctor_app1.clone())?;
                            with_local_decl_d(m, H.get().clone(), heq_type, |m, heq| {
                                let body = mk_arrow(m, heq_type2.clone(), mk_app_n(motive.clone(), &concat(&[&ism1, &ism2])))?;
                                let motive1 = mk_lambda_fvars(m, &ism1, body)?;
                                let mut e = mk_const(cases_on_info.name().clone(), cons_level(&v, &us));
                                e = mk_app_n(e, &params);
                                e = Expr::app(e, motive1);
                                e = mk_app_n(e, &ism1);
                                let mut alts1 = Vec::new();
                                for (i, ctor_name) in ctors.iter().enumerate() {
                                    let ctor = mk_app_n(mk_const(ctor_name.clone(), list(us.clone())), &params);
                                    let ctor_type = infer_type(m, &ctor)?;
                                    alts1.push(m.forall_telescope(ctor_type.clone(), false, |m, zs1, ctor_ret1| {
                                        let zs1 = zs1.to_vec();
                                        let ctor_app1 = mk_app_n(ctor.clone(), &zs1);
                                        let ctor_ret1 = whnf(m, &ctor_ret1)?;
                                        let a1 = get_app_args(&ctor_ret1);
                                        let mut ism1b = a1[np.min(a1.len())..].to_vec();
                                        ism1b.push(ctor_app1);
                                        let one = Level::succ(Level::zero());
                                        let heq = mk_app_n(mk_const(EQ.get().clone(), list(vec![one])), &[mk_const0(NAT.get()), ctor_app2.clone(), raw_nat(i)]);
                                        with_local_decl_d(m, H.get().clone(), heq, |m, h| {
                                            let motive2 = mk_lambda_fvars(m, &ism2, mk_app_n(motive.clone(), &concat(&[&ism1b, &ism2])))?;
                                            let alt = m.forall_telescope(ctor_type.clone(), false, |m, zs2, _| {
                                                mk_lambda_fvars(m, zs2, mk_app_n(alts[i].clone(), &concat(&[&zs1, zs2])))
                                            })?;
                                            let e = if num_ctors == 1 {
                                                let cases_on = mk_const(crate::core::aux_recursor::mk_cases_on_name(ind_name.clone()), cons_level(&v, &us));
                                                mk_app_n(cases_on, &concat(&[&params, std::slice::from_ref(&motive2), &ism2, &[alt]]))
                                            } else {
                                                let cases_on = mk_const(constructor_elim_name(ind_name, ctor_name), cons_level(&v, &us));
                                                mk_app_n(cases_on, &concat(&[&params, std::slice::from_ref(&motive2), &ism2, &[h.clone(), alt]]))
                                            };
                                            let mut ys = zs1.clone();
                                            ys.push(h);
                                            mk_lambda_fvars(m, &ys, e)
                                        })
                                    })?);
                                }
                                let e = mk_app_n(e, &alts1);
                                let e = Expr::app(e, mk_eq_symm(m, heq.clone())?);
                                let fv = concat(&[&params, std::slice::from_ref(&motive), &ism1, &ism2, std::slice::from_ref(&heq), &alts]);
                                mk_lambda_fvars(m, &fv, e)
                            })
                        })
                    })
                })
            })
        })
    })?;
    let exporting = !is_private_name(decl_name);
    super::ctor_idx::with_exporting(m, exporting, |m| {
        let ty = infer_type(m, &e)?;
        let dv = mk_definition_val_inferring_unsafe(
            m,
            decl_name.clone(),
            cases_on_info.level_params().clone(),
            ty,
            e.clone(),
            ReducibilityHints::abbrev(),
        );
        add_decl(m, Declaration::defn_decl(dv))
    })?;
    let dn = decl_name.clone();
    modify_env(m, |env| {
        crate::meta_match::match_::matcher_info::env_entries::mark_matcher_like(env, dn)
    });
    mark_aux_recursor(m, decl_name);
    let dn = decl_name.clone();
    modify_env(m, |env| {
        crate::meta::completion_name::exports::add_to_completion_black_list(env, dn)
    });
    add_protected(m, decl_name);
    elab_as_elim_set_tag(m, decl_name)?;
    set_reducible_attribute(m, decl_name);
    Ok(())
}

/// `occursOrInType lctx e t` (`Lean/Meta/SameCtorUtils.lean`).
fn occurs_or_in_type(
    lctx: &lean_types::lean::local_context::LocalContext,
    e: &Expr,
    t: &Expr,
) -> bool {
    use lean_obj::Value;
    // The expression and the local context are the closure's captures (spec 003 FR13).
    let caps = vec![e.clone().into_obj(), lctx.clone().into_obj()];
    let p =
        lean_obj::closure::Closure::from_fn_with(caps, 1, |caps, mut args: Vec<lean_obj::Obj>| {
            let e2 = Expr::cast_ref(&caps[0]);
            let lctx = lean_types::lean::local_context::LocalContext::cast_ref(&caps[1]);
            let s = Expr::from_obj(args.pop().expect("one argument"));
            let r = match s.view() {
                ExprView::Fvar { fvar_id } => {
                    match crate::data::vocab::local_context::find_q(lctx.clone(), fvar_id.clone())
                        .get()
                    {
                        Some(decl) => {
                            use crate::meta::basic::LocalDeclExt;
                            s == *e2
                                || crate::data::util::find_expr::occurs(e2.clone(), decl.type_())
                        }
                        None => s == *e2,
                    }
                }
                _ => s == *e2,
            };
            lean_obj::Obj::boxed(r as usize)
        });
    crate::data::util::find_expr::find_q(&p.into_obj(), t)
        .get()
        .is_some()
}

/// `occursInCtorTypeMask ctorName`.
fn occurs_in_ctor_type_mask(m: &mut MetaM<'_>, ctor_name: &Name) -> R<Vec<bool>> {
    let ctor_info = get_const_info_ctor(m, ctor_name)?;
    let np = small(ctor_info.num_params());
    let nf = small(ctor_info.num_fields());
    m.forall_telescope_reducing_aux(
        ctor_info.to_constant_val().r#type().clone(),
        Some(np),
        false,
        false,
        |m, _, ctor_ret| {
            m.forall_telescope_reducing_aux(ctor_ret, Some(nf), false, false, |m, ys, ctor_ret| {
                let ctor_ret = whnf(m, &ctor_ret)?;
                let ctor_ret =
                    crate::meta::transform::exports::beta_reduce(m.inner_mut(), ctor_ret)?;
                let lctx = m.lctx().clone();
                Ok(ys
                    .iter()
                    .map(|y| occurs_or_in_type(&lctx, y, &ctor_ret))
                    .collect())
            })
        },
    )
}

/// `withSharedCtorIndices ctor k`: `k zs12 indices fields1 fields2`, with the fields that occur in
/// the constructor's type shared.
fn with_shared_ctor_indices<T>(
    m: &mut MetaM<'_>,
    ctor: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>, Vec<Expr>, Vec<Expr>) -> R<T>,
) -> R<T> {
    let ctor_type = infer_type(m, ctor)?;
    m.forall_telescope_reducing(ctor_type, false, false, |m, zs, ctor_ret| {
        let zs = zs.to_vec();
        let ctor_ret = whnf(m, &ctor_ret)?;
        let ctor_ret = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ctor_ret)?;
        let ind_name = const_name(get_app_fn(&ctor_ret))
            .cloned()
            .unwrap_or_else(crate::meta_match::names::anonymous);
        let ind_info = get_const_info_induct(m, &ind_name)?;
        let indices = vec_of_array(&crate::data::vocab::expr_odb::entries::get_app_args_n(
            ctor_ret,
            ind_info.num_indices().clone(),
        ));
        #[allow(clippy::type_complexity)]
        fn go<T>(
            m: &mut MetaM<'_>,
            ctor: &Expr,
            zs: &[Expr],
            indices: &[Expr],
            zs2: Vec<Expr>,
            mask: &[bool],
            todo: &[Expr],
            acc: Vec<Expr>,
            k: Box<
                dyn FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>, Vec<Expr>, Vec<Expr>) -> R<T> + '_,
            >,
        ) -> R<T> {
            match (mask.split_first(), todo.split_first()) {
                (Some((true, mask2)), Some((z, todo2))) => {
                    let mut zs2 = zs2;
                    zs2.push(z.clone());
                    go(m, ctor, zs, indices, zs2, mask2, todo2, acc, k)
                }
                (Some((false, mask2)), Some((_, todo2))) => {
                    let t0 = infer_type(m, &mk_app_n(ctor.clone(), &zs2))?;
                    let t = crate::meta::meta_basic::exports::whnf_forall(m, t0)?;
                    let n = slean_init::core_data::init::meta::defs::name_append_after(
                        crate::data::vocab::expr::binding_name_bang(&t),
                        LString::new("'"),
                    );
                    let d = match t.view() {
                        ExprView::ForallE { binder_type, .. } => binder_type.clone(),
                        _ => default_expr(),
                    };
                    with_local_decl_d(m, n, d, |m, z2| {
                        let mut zs2 = zs2;
                        zs2.push(z2.clone());
                        let mut acc = acc;
                        acc.push(z2);
                        go(m, ctor, zs, indices, zs2, mask2, todo2, acc, k)
                    })
                }
                _ => k(m, acc, indices.to_vec(), zs.to_vec(), zs2),
            }
        }
        let mask = occurs_in_ctor_type_mask(m, const_name(get_app_fn(ctor)).expect("constName!"))?;
        go(
            m,
            ctor,
            &zs,
            &indices,
            Vec::new(),
            &mask,
            &zs.clone(),
            zs.clone(),
            Box::new(k),
        )
    })
}

/// `withNewEqs targets targetsNew k` (`Lean/Meta/Tactic/Cases.lean`).
fn with_new_eqs<T>(
    m: &mut MetaM<'_>,
    targets: &[Expr],
    targets_new: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<T>,
) -> R<T> {
    #[allow(clippy::type_complexity)]
    fn lp<T>(
        m: &mut MetaM<'_>,
        targets: &[Expr],
        targets_new: &[Expr],
        i: usize,
        new_eqs: Vec<Expr>,
        new_refls: Vec<Expr>,
        k: Box<dyn FnOnce(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>) -> R<T> + '_>,
    ) -> R<T> {
        if i < targets.len() {
            let r = crate::tactic::meta::tactic::cases::exports::mk_eq_and_proof(
                m,
                targets[i].clone(),
                targets_new.get(i).cloned().unwrap_or_else(default_expr),
            )?;
            let (ty, refl) = (r.fst().clone(), r.snd().clone());
            with_local_decl_d(m, H.get().clone(), ty, |m, eq| {
                let mut a = new_eqs;
                a.push(eq);
                let mut b = new_refls;
                b.push(refl);
                lp(m, targets, targets_new, i + 1, a, b, k)
            })
        } else {
            k(m, new_eqs, new_refls)
        }
    }
    lp(
        m,
        targets,
        targets_new,
        0,
        Vec::new(),
        Vec::new(),
        Box::new(k),
    )
}

/// `mkCasesOnSameCtor declName indName`: `declName` eliminating two values of `indName` with
/// equal constructor indices, registered as a matcher.
pub fn mk_cases_on_same_ctor(m: &mut MetaM<'_>, decl_name: &Name, ind_name: &Name) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoOwned::Induct(info) = c.view_owned() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "Lean.mkCasesOnSameCtor",
            "Lean.Meta.Constructions.CasesOnSameCtor",
            136,
            60,
        );
    };
    let het = name_append(decl_name, HET.get());
    mk_cases_on_same_ctor_het(m, &het, ind_name)?;
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let lv = levels(cases_on_info.level_params());
    let Some((v, us)) = lv.split_first() else {
        panic!("unexpected universe levels on `casesOn`")
    };
    let (v, us) = (v.clone(), us.to_vec());
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ctors = vec_of(info.ctors());
    let num_ctors = ctors.len();
    m.forall_telescope_reducing_aux(cases_on_info.r#type().clone(), Some(np), false, false, |m, params, t| {
        let params = params.to_vec();
        let t0 = match t.view() {
            ExprView::ForallE { body, .. } => body.clone(),
            _ => default_expr(),
        };
        m.forall_telescope_reducing_aux(t0.clone(), Some(ni), false, false, |m, is_, t| {
            let is_ = is_.to_vec();
            m.forall_telescope_reducing_aux(t.clone(), Some(1), false, false, |m, x1, _| {
                let x1 = x1.first().cloned().unwrap_or_else(default_expr);
                m.forall_telescope_reducing_aux(t.clone(), Some(1), false, false, |m, x2, _| {
                    let x2 = x2.first().cloned().unwrap_or_else(default_expr);
                    let ctor_idx = mk_const(ctor_idx_name(ind_name), list(us.clone()));
                    let ctor_app1 = mk_app_n(ctor_idx.clone(), &concat(&[&params, &is_, std::slice::from_ref(&x1)]));
                    let ctor_app2 = mk_app_n(ctor_idx.clone(), &concat(&[&params, &is_, std::slice::from_ref(&x2)]));
                    let heq_type = mk_eq(m, ctor_app1, ctor_app2)?;
                    with_local_decl_d(m, H.get().clone(), heq_type, |m, heq| {
                        let motive_type = mk_forall_fvars(m, &concat(&[&is_, &[x1.clone(), x2.clone(), heq.clone()]]), Expr::sort(v.clone()))?;
                        m.with_local_decl(MOTIVE.get().clone(), BinderInfo::Implicit, motive_type, |m, motive| {
                            let mut alt_types = Vec::new();
                            let mut alt_infos = Vec::new();
                            for (i, ctor_name) in ctors.iter().enumerate() {
                                let ctor = mk_app_n(mk_const(ctor_name.clone(), list(us.clone())), &params);
                                let (nt, ai) = with_shared_ctor_indices(m, &ctor, |m, zs12, is2, fields1, fields2| {
                                    let ctor_app1 = mk_app_n(ctor.clone(), &fields1);
                                    let ctor_app2 = mk_app_n(ctor.clone(), &fields2);
                                    let rf = mk_eq_refl(m, crate::data::vocab::expr::mk_nat_lit(nat(i)))?;
                                    let e = mk_app_n(motive.clone(), &concat(&[&is2, &[ctor_app1, ctor_app2, rf]]));
                                    let e = mk_forall_fvars(m, &zs12, e)?;
                                    let e = if zs12.is_empty() { mk_arrow(m, mk_const0(UNIT.get()), e)? } else { e };
                                    let alt_info = AltParamInfo::mk(nat(zs12.len()), Nat::small(0), zs12.is_empty());
                                    Ok(((alt_name(ctor_name, i), e), alt_info))
                                })?;
                                alt_types.push(nt);
                                alt_infos.push(ai);
                            }
                            with_local_decls_dnd(m, &alt_types, |m, alts| {
                                m.forall_telescope_reducing_aux(t0.clone(), Some(ni + 1), false, false, |m, ism1p, _| {
                                    let ism1p = ism1p.to_vec();
                                    m.forall_telescope_reducing_aux(t0.clone(), Some(ni + 1), false, false, |m, ism2p, _| {
                                        let ism2p = ism2p.to_vec();
                                        let mut t1 = is_.clone();
                                        t1.push(x1.clone());
                                        let mut t2 = is_.clone();
                                        t2.push(x2.clone());
                                        let (motive2, new_refls) = with_new_eqs(m, &t1, &ism1p, |m, new_eqs1, new_refls1| {
                                            with_new_eqs(m, &t2, &ism2p, |m, new_eqs2, new_refls2| {
                                                let mo = mk_app_n(motive.clone(), &concat(&[&is_, &[x1.clone(), x2.clone(), heq.clone()]]));
                                                let mo = mk_forall_fvars(m, &concat(&[&new_eqs1, &new_eqs2]), mo)?;
                                                let mo = mk_lambda_fvars(m, &concat(&[&ism1p, &ism2p]), mo)?;
                                                Ok((mo, concat(&[&new_refls1, &new_refls2])))
                                            })
                                        })?;
                                        let mut cases_on2 = mk_const(het.clone(), cons_level(&v, &us));
                                        cases_on2 = mk_app_n(cases_on2, &params);
                                        cases_on2 = Expr::app(cases_on2, motive2);
                                        cases_on2 = mk_app_n(cases_on2, &concat(&[&is_, std::slice::from_ref(&x1), &is_, std::slice::from_ref(&x2)]));
                                        cases_on2 = Expr::app(cases_on2, heq.clone());
                                        let alt_types2 = vec_of_array(&crate::meta::infer_type::exports::infer_argument_types_n(m, nat(num_ctors), cases_on2.clone())?);
                                        let mut alts2 = Vec::new();
                                        for (i, ctor_name) in ctors.iter().enumerate() {
                                            let ctor = mk_app_n(mk_const(ctor_name.clone(), list(us.clone())), &params);
                                            let ctor_type = infer_type(m, &ctor)?;
                                            alts2.push(m.forall_telescope(ctor_type.clone(), false, |m, zs1, _| {
                                                let zs1 = zs1.to_vec();
                                                m.forall_telescope(ctor_type.clone(), false, |m, zs2, _| {
                                                    let alt_type = crate::meta::basic_misc::exports::instantiate_forall(m, alt_types2[i].clone(), &larray(&concat(&[&zs1, zs2])))?;
                                                    let alt = mk_fresh_expr_synthetic_opaque_mvar(m, alt_type, crate::meta_match::names::anonymous())?;
                                                    let goal = mvar_id_of(&alt);
                                                    let r = crate::tactic::meta::tactic::cases::exports::unify_eqs_q(m, nat(new_refls.len()), goal, subst_empty(), lean_types::Option::none())?;
                                                    let Some(r) = r.get().cloned() else {
                                                        return throw_error(m, m!("unifyEqns? unexpectedly closed goal"));
                                                    };
                                                    let goal = r.fst().clone();
                                                    let hyp = alts[i].clone();
                                                    let hyp = if zs1.is_empty() && zs2.is_empty() { Expr::app(hyp, mk_const0(UNIT_UNIT.get())) } else { hyp };
                                                    let cfg = { use lean_types::init::meta::defs::{ApplyConfig, ApplyConfigApi, ApplyNewGoals}; ApplyConfig::mk(ApplyNewGoals::NonDependentFirst, true, false, true) };
                                                    let gs = crate::meta::meta_tactic::apply::exports::apply(m, goal.clone(), hyp.clone(), cfg, lean_types::Option::none())?;
                                                    if !gs.is_nil() {
                                                        return throw_error(m, m!("could not apply ", hyp, " to close\n", of_goal(&goal)));
                                                    }
                                                    let a = instantiate_mvars(m, alt.clone());
                                                    mk_lambda_fvars(m, &concat(&[&zs1, zs2]), a)
                                                })
                                            })?);
                                        }
                                        let cases_on2 = mk_app_n(cases_on2, &alts2);
                                        let cases_on2 = mk_app_n(cases_on2, &new_refls);
                                        let fv = concat(&[&params, std::slice::from_ref(&motive), &is_, &[x1.clone(), x2.clone()], std::slice::from_ref(&heq), &alts]);
                                        let e = mk_lambda_fvars(m, &fv, cases_on2)?;
                                        let ty = infer_type(m, &e)?;
                                        let decl = Declaration::defn_decl(mk_definition_val_inferring_unsafe(
                                            m,
                                            decl_name.clone(),
                                            cases_on_info.level_params().clone(),
                                            ty,
                                            e,
                                            ReducibilityHints::abbrev(),
                                        ));
                                        let empty_discr = DiscrInfo::mk(lean_types::Option::none());
                                        let matcher_info = MatcherInfo::mk(
                                            nat(np),
                                            nat(ni + 3),
                                            LArray::from_vec(alt_infos.clone()),
                                            lean_types::Option::some(Nat::small(0)),
                                            LArray::from_vec(vec![empty_discr.clone(), empty_discr.clone(), empty_discr]),
                                            crate::meta_match::match_::matcher_info::overlaps_empty(),
                                        );
                                        let exporting = !is_private_name(decl_name);
                                        super::ctor_idx::with_exporting(m, exporting, |m| add_decl(m, decl.clone()))?;
                                        elab_as_elim_set_tag(m, decl_name)?;
                                        let dn = decl_name.clone();
                                        modify_env(m, |env| crate::meta_match::match_::matcher_info::env_entries::extension_add_matcher_info(env, dn, matcher_info));
                                        super::ctor_idx::set_inline_attribute(m, decl_name, 0)?;
                                        enable_realizations_for_const(m, decl_name)?;
                                        super::ctor_idx::compile_decl(m, decl)
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.mkCasesOnSameCtorHet", boxed)]
    pub fn mk_cases_on_same_ctor_het(m: &mut MetaM<'_>, decl_name: Name, ind_name: Name) -> R<()> {
        super::mk_cases_on_same_ctor_het(m, &decl_name, &ind_name)
    }

    #[lean_obj::lean_export("Lean.mkCasesOnSameCtor", boxed)]
    pub fn mk_cases_on_same_ctor(m: &mut MetaM<'_>, decl_name: Name, ind_name: Name) -> R<()> {
        super::mk_cases_on_same_ctor(m, &decl_name, &ind_name)
    }
}
