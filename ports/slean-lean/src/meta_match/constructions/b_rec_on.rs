//! `Lean.Meta.Constructions.BRecOn` (`Lean/Meta/Constructions/BRecOn.lean`): `below` and
//! `brecOn`, course-of-values recursion built from the recursor.

use super::*;
use crate::core::rt::message::of_name;
use crate::core::rt::trace::{default_trace_result, with_trace_node};
use lean_obj::{LArray, LString};
use lean_types::lean::declaration::{
    ConstantValApi, InductiveValApi, RecursorVal, RecursorValApi, TheoremVal, TheoremValApi,
};
use lean_types::lean::level::Level;

crate::meta_match_name! {
    MK_BELOW = "Meta.mkBelow",
    MK_BREC_ON = "Meta.mkBRecOn",
    F = "f",
}

fn index_of(xs: &[Expr], x: &Expr) -> Option<usize> {
    xs.iter().position(|y| y == x)
}

fn fvar_user_name(m: &mut MetaM<'_>, x: &Expr) -> R<Name> {
    let d = m.get_fvar_local_decl(x)?;
    Ok(local_decl_user_name(&d))
}

/// `buildBelowMinorPremise rlvl motives minorType`.
fn build_below_minor_premise(
    m: &mut MetaM<'_>,
    rlvl: &Level,
    motives: &[Expr],
    minor_type: &Expr,
) -> R<Expr> {
    m.forall_telescope(minor_type.clone(), false, |m, minor_args, _| {
        build_below_minor_premise_go(m, rlvl, motives, Vec::new(), minor_args)
    })
}

/// `buildBelowMinorPremise.go rlvl motives prods args`.
fn build_below_minor_premise_go(
    m: &mut MetaM<'_>,
    rlvl: &Level,
    motives: &[Expr],
    prods: Vec<Expr>,
    args: &[Expr],
) -> R<Expr> {
    let Some((arg, rest)) = args.split_first() else {
        return crate::meta::prod_n::exports::pack(m, rlvl.clone(), LArray::from_vec(prods));
    };
    let arg_type = infer_type(m, arg)?;
    m.forall_telescope(arg_type.clone(), false, |m, arg_args, arg_type2| {
        if motives.contains(get_app_fn(&arg_type2)) {
            let name = fvar_user_name(m, arg)?;
            let type2 = m.forall_telescope(arg_type.clone(), false, |m, args, _| {
                mk_forall_fvars(m, args, Expr::sort(rlvl.clone()))
            })?;
            with_local_decl_d(m, name, type2, |m, arg2| {
                let p = crate::meta::prod_n::exports::mk_pprod(
                    m,
                    arg_type2.clone(),
                    mk_app_n(arg2.clone(), arg_args),
                )?;
                let e2 = mk_forall_fvars(m, arg_args, p)?;
                let mut prods = prods;
                prods.push(e2);
                let body = build_below_minor_premise_go(m, rlvl, motives, prods, rest)?;
                mk_lambda_fvars(m, &[arg2], body)
            })
        } else {
            let body = build_below_minor_premise_go(m, rlvl, motives, prods, rest)?;
            mk_lambda_fvars(m, std::slice::from_ref(arg), body)
        }
    })
}

struct RecParts {
    params: Vec<Expr>,
    motives: Vec<Expr>,
    minors: Vec<Expr>,
    indices: Vec<Expr>,
    major: Expr,
}

/// `assert! refArgs.size > nParams + recVal.numMotives + recVal.numMinors` of `decl` at `line`, then
/// the recursor's arguments by kind.
fn split_rec_args(
    m: &mut MetaM<'_>,
    ref_args: &[Expr],
    n_params: usize,
    rec_val: &RecursorVal,
    (decl, line): (&str, usize),
) -> R<RecParts> {
    let num_motives = small(rec_val.num_motives());
    let motives = n_params.saturating_add(num_motives);
    let minors = motives.saturating_add(small(rec_val.num_minors()));
    let Some((major, _)) = ref_args.split_last().filter(|_| ref_args.len() > minors) else {
        return crate::meta::imports::panic_meta(
            m,
            &format!("_private.Lean.Meta.Constructions.BRecOn.0.Lean.{decl}"),
            "Lean.Meta.Constructions.BRecOn",
            line,
            4,
            "assertion violation: refArgs.size > nParams + recVal.numMotives + recVal.numMinors\n    ",
        );
    };
    Ok(RecParts {
        params: ref_args[..n_params].to_vec(),
        motives: ref_args[n_params..motives].to_vec(),
        minors: ref_args[motives..minors].to_vec(),
        indices: ref_args[minors..ref_args.len() - 1].to_vec(),
        major: major.clone(),
    })
}

fn rec_levels(m: &mut MetaM<'_>, rec_name: &Name, lps: &List<Name>) -> R<(Level, Vec<Level>)> {
    let lv: Vec<Level> = vec_of(lps).into_iter().map(Level::param).collect();
    match lv.split_first() {
        Some((l, ls)) => Ok((l.clone(), ls.to_vec())),
        None => throw_error(m, m!("recursor ", rec_name, " has no levelParams")),
    }
}

fn major_level(m: &mut MetaM<'_>, major: &Expr) -> R<Level> {
    let t = infer_type(m, major)?;
    let tt = infer_type(m, &t)?;
    match crate::meta::infer_type::exports::type_former_type_level(m, tt)?.get() {
        Some(l) => Ok(l.clone()),
        None => throw_error(
            m,
            m!(
                "type of type of major premise ",
                major,
                " not a type former"
            ),
        ),
    }
}

/// `mkBelowFromRec recName nParams belowName`.
pub fn mk_below_from_rec(
    m: &mut MetaM<'_>,
    rec_name: &Name,
    n_params: usize,
    below_name: &Name,
) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let c = crate::core::rt::monad_env::get_const_info(m, (rec_name).clone())?;
    let ConstantInfoOwned::Rec(rec_val) = c.view_owned() else {
        return throw_error(m, m!(rec_name, " not a .recInfo"));
    };
    let rcval = rec_val.to_constant_val().clone();
    let (lvl, lvls) = rec_levels(m, rec_name, rcval.level_params())?;
    let decl = m.forall_telescope(rcval.r#type().clone(), false, |m, ref_args, _| {
        let p = split_rec_args(m, ref_args, n_params, &rec_val, ("mkBelowFromRec", 68))?;
        let ilvl = major_level(m, &p.major)?;
        let rlvl = Level::max(ilvl, lvl.clone());
        let mut us = vec![Level::succ(rlvl.clone())];
        us.extend(lvls.iter().cloned());
        let mut val = Expr::r#const(rec_name.clone(), list(us));
        val = mk_app_n(val, &p.params);
        for motive in &p.motives {
            let mt = infer_type(m, motive)?;
            let arg = m.forall_telescope(mt, false, |m, targs, _| {
                mk_lambda_fvars(m, targs, Expr::sort(rlvl.clone()))
            })?;
            val = Expr::app(val, arg);
        }
        for minor in &p.minors {
            let mt = infer_type(m, minor)?;
            let arg = build_below_minor_premise(m, &rlvl, &p.motives, &mt)?;
            val = Expr::app(val, arg);
        }
        val = mk_app_n(val, &p.indices);
        val = Expr::app(val, p.major.clone());
        let mut below_params = p.params.clone();
        below_params.extend(p.motives.iter().cloned());
        below_params.extend(p.indices.iter().cloned());
        below_params.push(p.major.clone());
        let ty = mk_forall_fvars(m, &below_params, Expr::sort(rlvl.clone()))?;
        let val = mk_lambda_fvars(m, &below_params, val)?;
        Ok(mk_definition_val_inferring_unsafe(
            m,
            below_name.clone(),
            rcval.level_params().clone(),
            ty,
            val,
            ReducibilityHints::abbrev(),
        ))
    })?;
    let name = decl.to_constant_val().name().clone();
    add_decl(m, Declaration::defn_decl(decl))?;
    set_reducible_attribute(m, &name);
    mark_aux_recursor(m, &name);
    add_protected(m, &name);
    Ok(())
}

/// `mkBelow indName`: declares `indName.below` (and those of the nested types).
pub fn mk_below(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    let msg_name = ind_name.clone();
    with_trace_node(
        m,
        MK_BELOW.get(),
        default_trace_result,
        move |_, _| Ok(m!(of_name(&msg_name))),
        |m| {
            use super::ConstantInfoOwnedExt;
            let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
            let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
                return Ok(());
            };
            if !ind_val.is_rec() {
                return Ok(());
            }
            if crate::meta::infer_type::exports::is_prop_former_type(
                m,
                ind_val.to_constant_val().r#type().clone(),
            )? {
                return Ok(());
            }
            let rec_name = crate::data::vocab::declaration::mk_rec_name(ind_name.clone());
            let below_name = crate::core::aux_recursor::mk_below_name(ind_name.clone());
            let np = small(ind_val.num_params());
            mk_below_from_rec(m, &rec_name, np, &below_name)?;
            if ind_val.all().iter().next() == Some(ind_name) {
                for i in 0..small(ind_val.num_nested()) {
                    let rn = append_index_after(&rec_name, i + 1);
                    let bn = append_index_after(&below_name, i + 1);
                    mk_below_from_rec(m, &rn, np, &bn)?;
                }
            }
            Ok(())
        },
        true,
        "",
    )
}

/// `buildBRecOnMinorPremise rlvl motives belows fs minorType`.
fn build_b_rec_on_minor_premise(
    m: &mut MetaM<'_>,
    rlvl: &Level,
    motives: &[Expr],
    belows: &[Expr],
    fs: &[Expr],
    minor_type: &Expr,
) -> R<Expr> {
    m.forall_telescope(minor_type.clone(), false, |m, minor_args, minor_type2| {
        build_b_rec_on_minor_premise_go(
            m,
            rlvl,
            motives,
            belows,
            fs,
            &minor_type2,
            Vec::new(),
            minor_args,
        )
    })
}

/// `buildBRecOnMinorPremise.go rlvl motives belows fs type prods args`.
#[allow(clippy::too_many_arguments)]
fn build_b_rec_on_minor_premise_go(
    m: &mut MetaM<'_>,
    rlvl: &Level,
    motives: &[Expr],
    belows: &[Expr],
    fs: &[Expr],
    minor_type: &Expr,
    prods: Vec<Expr>,
    args: &[Expr],
) -> R<Expr> {
    let Some((arg, rest)) = args.split_first() else {
        let fn_ = get_app_fn(minor_type);
        let mut targs = get_app_args(minor_type);
        let b = crate::meta::prod_n::exports::mk(m, rlvl.clone(), LArray::from_vec(prods))?;
        let Some(idx) = index_of(motives, fn_) else {
            return throw_error(
                m,
                m!("Did not find ", minor_type, " in ", of_expr_list(motives)),
            );
        };
        targs.push(b.clone());
        let f = mk_app_n(fs.get(idx).cloned().unwrap_or_else(default_expr), &targs);
        return crate::meta::prod_n::exports::mk_pprod_mk(m, f, b);
    };
    let arg_type = infer_type(m, arg)?;
    m.forall_telescope(arg_type, false, |m, arg_args, arg_type2| {
        let fn_ = get_app_fn(&arg_type2).clone();
        let targs = get_app_args(&arg_type2);
        if let Some(idx) = index_of(motives, &fn_) {
            let name = fvar_user_name(m, arg)?;
            let p = crate::meta::prod_n::exports::mk_pprod(
                m,
                arg_type2.clone(),
                mk_app_n(
                    belows.get(idx).cloned().unwrap_or_else(default_expr),
                    &targs,
                ),
            )?;
            let type2 = mk_forall_fvars(m, arg_args, p)?;
            with_local_decl_d(m, name, type2, |m, arg2| {
                let mut prods = prods;
                prods.push(arg2.clone());
                let body = build_b_rec_on_minor_premise_go(
                    m, rlvl, motives, belows, fs, minor_type, prods, rest,
                )?;
                mk_lambda_fvars(m, &[arg2], body)
            })
        } else {
            let body = build_b_rec_on_minor_premise_go(
                m, rlvl, motives, belows, fs, minor_type, prods, rest,
            )?;
            mk_lambda_fvars(m, std::slice::from_ref(arg), body)
        }
    })
}

/// `withLocalDeclsD` for declarations whose types do not depend on the earlier ones.
fn with_local_decls_d<T>(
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

/// `mkThmOrUnsafeDef thm` (`Lean/Environment.lean`) at `MetaM`.
fn mk_thm_or_unsafe_def(m: &MetaM<'_>, thm: TheoremVal) -> Declaration {
    let env = m.env().clone();
    let cval = thm.to_constant_val().clone();
    if crate::env::environment::has_unsafe(env.clone(), cval.r#type())
        || crate::env::environment::has_unsafe(env, thm.value())
    {
        Declaration::defn_decl(DefinitionVal::mk(
            cval,
            thm.value().clone(),
            ReducibilityHints::opaque(),
            DefinitionSafety::Unsafe,
            thm.all().clone(),
        ))
    } else {
        Declaration::thm_decl(thm)
    }
}

/// `mkBRecOnFromRec recName nParams all brecOnName`.
pub fn mk_b_rec_on_from_rec(
    m: &mut MetaM<'_>,
    rec_name: &Name,
    n_params: usize,
    all: &[Name],
    brec_on_name: &Name,
) -> R<()> {
    use super::ConstantInfoOwnedExt;
    let brec_on_go_name = Name::str(brec_on_name.clone(), LString::new("go"));
    let brec_on_eq_name = Name::str(brec_on_name.clone(), LString::new("eq"));
    let c = crate::core::rt::monad_env::get_const_info(m, (rec_name).clone())?;
    let ConstantInfoOwned::Rec(rec_val) = c.view_owned() else {
        return Ok(());
    };
    let rcval = rec_val.to_constant_val().clone();
    let (lvl, lvls) = rec_levels(m, rec_name, rcval.level_params())?;
    let blps = rcval.level_params().clone();
    m.forall_telescope(rcval.r#type().clone(), false, |m, ref_args, ref_body| {
        let p = split_rec_args(m, ref_args, n_params, &rec_val, ("mkBRecOnFromRec", 202))?;
        let Some(idx) = index_of(&p.motives, get_app_fn(&ref_body)) else {
            return throw_error(
                m,
                m!(
                    "result type of ",
                    rcval.r#type(),
                    " is not one of ",
                    of_expr_list(&p.motives)
                ),
            );
        };
        let ilvl = major_level(m, &p.major)?;
        let rlvl = Level::max(ilvl, lvl.clone());
        let mut blvls = vec![lvl.clone()];
        blvls.extend(lvls.iter().cloned());
        let blvls = list(blvls);
        let mut pm = p.params.clone();
        pm.extend(p.motives.iter().cloned());
        let belows: Vec<Expr> = (0..p.motives.len())
            .map(|i| {
                let below_name = match all.get(i) {
                    Some(n) => crate::core::aux_recursor::mk_below_name(n.clone()),
                    None => Name::str(
                        all[0].clone(),
                        LString::new(&format!(
                            "below_{}",
                            (i as i64 - all.len() as i64 + 1).max(0) as usize
                        )),
                    ),
                };
                mk_app_n(Expr::r#const(below_name, blvls.clone()), &pm)
            })
            .collect();
        let mut f_decls = Vec::new();
        for (i, (motive, below)) in p.motives.iter().zip(belows.iter()).enumerate() {
            let mt = infer_type(m, motive)?;
            let f_type = m.forall_telescope(mt, false, |m, targs, _| {
                with_local_decl_d(
                    m,
                    F.get().clone(),
                    mk_app_n(below.clone(), targs),
                    |m, f| {
                        let mut ys = targs.to_vec();
                        ys.push(f);
                        mk_forall_fvars(m, &ys, mk_app_n(motive.clone(), targs))
                    },
                )
            })?;
            let f_name = Name::str(
                crate::meta_match::names::anonymous(),
                LString::new(&format!("F_{}", i + 1)),
            );
            f_decls.push((f_name, f_type));
        }
        with_local_decls_d(m, &f_decls, |m, fs| {
            let mut gus = vec![rlvl.clone()];
            gus.extend(lvls.iter().cloned());
            let mut go_val = Expr::r#const(rec_name.clone(), list(gus));
            go_val = mk_app_n(go_val, &p.params);
            for (motive, below) in p.motives.iter().zip(belows.iter()) {
                let mt = infer_type(m, motive)?;
                let arg = m.forall_telescope(mt, false, |m, targs, _| {
                    let c_type = mk_app_n(motive.clone(), targs);
                    let below_type = mk_app_n(below.clone(), targs);
                    let arg = crate::meta::prod_n::exports::mk_pprod(m, c_type, below_type)?;
                    mk_lambda_fvars(m, targs, arg)
                })?;
                go_val = Expr::app(go_val, arg);
            }
            for minor in &p.minors {
                let mt = infer_type(m, minor)?;
                let arg = build_b_rec_on_minor_premise(m, &rlvl, &p.motives, &belows, &fs, &mt)?;
                go_val = Expr::app(go_val, arg);
            }
            go_val = mk_app_n(go_val, &p.indices);
            go_val = Expr::app(go_val, p.major.clone());
            let mut below_params = p.params.clone();
            below_params.extend(p.motives.iter().cloned());
            below_params.extend(p.indices.iter().cloned());
            below_params.push(p.major.clone());
            below_params.extend(fs.iter().cloned());
            let mut im = p.indices.clone();
            im.push(p.major.clone());
            let motive_app = mk_app_n(p.motives[idx].clone(), &im);
            let below_app = mk_app_n(belows[idx].clone(), &im);
            let pp = crate::meta::prod_n::exports::mk_pprod(m, motive_app.clone(), below_app)?;
            let ty = mk_forall_fvars(m, &below_params, pp)?;
            let go_val = mk_lambda_fvars(m, &below_params, go_val)?;
            let go_decl = mk_definition_val_inferring_unsafe(
                m,
                brec_on_go_name.clone(),
                blps.clone(),
                ty,
                go_val,
                ReducibilityHints::abbrev(),
            );
            let go_decl_name = go_decl.to_constant_val().name().clone();
            add_decl(m, Declaration::defn_decl(go_decl))?;
            set_reducible_attribute(m, &go_decl_name);
            add_protected(m, &go_decl_name);
            let brec_on_go_app = mk_app_n(
                Expr::r#const(brec_on_go_name.clone(), blvls.clone()),
                &below_params,
            );
            let val = crate::meta::prod_n::exports::mk_pprod_fst_m(m, brec_on_go_app.clone())?;
            let val = mk_lambda_fvars(m, &below_params, val)?;
            let ty = mk_forall_fvars(m, &below_params, motive_app.clone())?;
            let decl = mk_definition_val_inferring_unsafe(
                m,
                brec_on_name.clone(),
                blps.clone(),
                ty,
                val,
                ReducibilityHints::abbrev(),
            );
            let decl_name = decl.to_constant_val().name().clone();
            add_decl(m, Declaration::defn_decl(decl))?;
            set_reducible_attribute(m, &decl_name);
            mark_aux_recursor(m, &decl_name);
            add_protected(m, &decl_name);
            let lhs = mk_app_n(
                Expr::r#const(decl_name.clone(), blvls.clone()),
                &below_params,
            );
            let rhs = mk_app_n(fs.get(idx).cloned().unwrap_or_else(default_expr), &im);
            let rhs = Expr::app(
                rhs,
                crate::meta::prod_n::exports::mk_pprod_snd_m(m, brec_on_go_app)?,
            );
            let thm_type = mk_eq(m, lhs, rhs)?;
            let thm_val = mk_fresh_expr_synthetic_opaque_mvar(
                m,
                thm_type.clone(),
                crate::meta_match::names::anonymous(),
            )?;
            let mvar = mvar_id_of(&thm_val);
            let cases = crate::tactic::meta::tactic::cases::exports::mvar_cases(
                m,
                mvar,
                fvar_id_of(&p.major),
                LArray::new(),
                false,
                lean_types::Option::none(),
            )?;
            for case in cases.iter() {
                use lean_types::lean::meta::tactic::cases::CasesSubgoalApi;
                use lean_types::lean::meta::tactic::induction::InductionSubgoalApi;
                let mv = case.to_induction_subgoal().mvar_id().clone();
                crate::meta::meta_tactic::refl::exports::refl(m, mv, false)?;
            }
            let thm_val = instantiate_mvars(m, thm_val);
            let thm_type = mk_forall_fvars(m, &below_params, thm_type)?;
            let thm_val = mk_lambda_fvars(m, &below_params, thm_val)?;
            let thm = TheoremVal::mk(
                ConstantVal::mk(brec_on_eq_name.clone(), blps.clone(), thm_type),
                thm_val,
                List::cons(brec_on_eq_name.clone(), List::nil()),
            );
            let thm_decl = mk_thm_or_unsafe_def(m, thm);
            add_decl(m, thm_decl)?;
            add_protected(m, &brec_on_eq_name);
            Ok(())
        })
    })
}

/// `mkBRecOn indName`: declares `indName.brecOn` (and those of the nested types).
pub fn mk_b_rec_on(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    let msg_name = ind_name.clone();
    with_trace_node(
        m,
        MK_BREC_ON.get(),
        default_trace_result,
        move |_, _| Ok(m!(of_name(&msg_name))),
        |m| {
            use super::ConstantInfoOwnedExt;
            let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
            let ConstantInfoOwned::Induct(ind_val) = c.view_owned() else {
                return Ok(());
            };
            if !ind_val.is_rec() {
                return Ok(());
            }
            if crate::meta::infer_type::exports::is_prop_former_type(
                m,
                ind_val.to_constant_val().r#type().clone(),
            )? {
                return Ok(());
            }
            let rec_name = crate::data::vocab::declaration::mk_rec_name(ind_name.clone());
            let brec_on_name = crate::core::aux_recursor::mk_b_rec_on_name(ind_name.clone());
            let np = small(ind_val.num_params());
            let all = vec_of(ind_val.all());
            mk_b_rec_on_from_rec(m, &rec_name, np, &all, &brec_on_name)?;
            if all.first() == Some(ind_name) {
                for i in 0..small(ind_val.num_nested()) {
                    let rn = append_index_after(&rec_name, i + 1);
                    let bn = append_index_after(&brec_on_name, i + 1);
                    mk_b_rec_on_from_rec(m, &rn, np, &all, &bn)?;
                }
            }
            Ok(())
        },
        true,
        "",
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.mkBelow", boxed)]
    pub fn mk_below(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_below(m, &ind_name)
    }

    #[lean_obj::lean_export("Lean.mkBRecOn", boxed)]
    pub fn mk_b_rec_on(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_b_rec_on(m, &ind_name)
    }
}

/// The private helpers' compiled entries (Lean/Meta/Constructions/BRecOn.lean).
pub mod private_entries {
    use super::*;

    fn usize_of(n: &lean_obj::Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }
    fn vec_of(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }

    /// `buildBelowMinorPremise rlvl motives minorType`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.BRecOn.0.Lean.buildBelowMinorPremise",
        boxed
    )]
    pub fn build_below_minor_premise(
        m: &mut MetaM<'_>,
        rlvl: Level,
        motives: LArray<Expr>,
        minor_type: Expr,
    ) -> R<Expr> {
        super::build_below_minor_premise(m, &rlvl, &vec_of(&motives), &minor_type)
    }
    /// `mkBelowFromRec recName nParams belowName`.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.BRecOn.0.Lean.mkBelowFromRec", boxed)]
    pub fn mk_below_from_rec(
        m: &mut MetaM<'_>,
        rec_name: Name,
        n_params: lean_obj::Nat,
        below_name: Name,
    ) -> R<()> {
        super::mk_below_from_rec(m, &rec_name, usize_of(&n_params), &below_name)
    }
    /// `buildBRecOnMinorPremise rlvl motives belows fs minorType`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.BRecOn.0.Lean.buildBRecOnMinorPremise",
        boxed
    )]
    pub fn build_b_rec_on_minor_premise(
        m: &mut MetaM<'_>,
        rlvl: Level,
        motives: LArray<Expr>,
        belows: LArray<Expr>,
        fs: LArray<Expr>,
        minor_type: Expr,
    ) -> R<Expr> {
        super::build_b_rec_on_minor_premise(
            m,
            &rlvl,
            &vec_of(&motives),
            &vec_of(&belows),
            &vec_of(&fs),
            &minor_type,
        )
    }
    /// `mkBRecOnFromRec recName nParams all brecOnName`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.BRecOn.0.Lean.mkBRecOnFromRec",
        boxed
    )]
    pub fn mk_b_rec_on_from_rec(
        m: &mut MetaM<'_>,
        rec_name: Name,
        n_params: lean_obj::Nat,
        all: LArray<Name>,
        brec_on_name: Name,
    ) -> R<()> {
        let all: Vec<Name> = all.iter().cloned().collect();
        super::mk_b_rec_on_from_rec(m, &rec_name, usize_of(&n_params), &all, &brec_on_name)
    }
}

/// The minor-premise builders' recursions as compiled entries.
pub mod go_entries {
    use super::*;

    fn vec_e(xs: &LArray<Expr>) -> Vec<Expr> {
        xs.iter().cloned().collect()
    }

    /// `buildBelowMinorPremise.go rlvl motives prods args`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.BRecOn.0.Lean.buildBelowMinorPremise.go",
        boxed
    )]
    pub fn build_below_minor_premise_go_e(
        m: &mut MetaM<'_>,
        rlvl: Level,
        motives: LArray<Expr>,
        prods: LArray<Expr>,
        args: List<Expr>,
    ) -> R<Expr> {
        let args = vec_of(&args);
        super::build_below_minor_premise_go(m, &rlvl, &vec_e(&motives), vec_e(&prods), &args)
    }
    /// `buildBRecOnMinorPremise.go rlvl motives belows fs type prods args`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.BRecOn.0.Lean.buildBRecOnMinorPremise.go",
        boxed
    )]
    pub fn build_b_rec_on_minor_premise_go_e(
        m: &mut MetaM<'_>,
        rlvl: Level,
        motives: LArray<Expr>,
        belows: LArray<Expr>,
        fs: LArray<Expr>,
        ty: Expr,
        prods: LArray<Expr>,
        args: List<Expr>,
    ) -> R<Expr> {
        let args = vec_of(&args);
        super::build_b_rec_on_minor_premise_go(
            m,
            &rlvl,
            &vec_e(&motives),
            &vec_e(&belows),
            &vec_e(&fs),
            &ty,
            vec_e(&prods),
            &args,
        )
    }
}
