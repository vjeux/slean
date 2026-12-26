//! `Lean.Meta.Constructions.CtorElim` (`Lean/Meta/Constructions/CtorElim.lean`): the
//! constructor-index eliminator `T.ctorElim`, its motive `T.ctorElimType`, and the
//! per-constructor eliminators `T.ctor.elim`.

use super::*;
use crate::data::panic::elem;
use crate::m;
use lean_obj::LString;
use lean_types::lean::declaration::{ConstantValApi, InductiveValApi};
use lean_types::lean::level::{Level, LevelView};

names! {
    PULIFT = "PULift";
    PULIFT_UP = "PULift.up";
    PULIFT_DOWN = "PULift.down";
    NAT = "Nat";
    EQ = "Eq";
    CTOR_IDX = "ctorIdx";
    H = "h";
    K = "k";
}

const MODULE: &str = "Lean.Meta.Constructions.CtorElim";
const MK_IND_CTOR_ELIM: &str = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkIndCtorElim";
const MK_CONSTRUCTOR_ELIM: &str =
    "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkConstructorElim";

/// `reassocMax l`: a right-nested `max`.
pub fn reassoc_max(l: &Level) -> Level {
    fn max_args(l: &Level, lvls: &mut Vec<Level>) {
        match l.view() {
            LevelView::Max { a0: lhs, a1: rhs } => {
                max_args(lhs, lvls);
                max_args(rhs, lvls);
            }
            _ => lvls.push(l.clone()),
        }
    }
    let mut lvls = Vec::new();
    max_args(l, &mut lvls);
    // `lvls.back!` (there's always one)
    let last = lvls.pop().unwrap_or_else(Level::zero);
    lvls.into_iter()
        .rev()
        .fold(last, |acc, u| Level::max(u, acc))
}

/// `maxLevels es`: the normalized `max` of the universe levels of `es`.
pub fn max_levels(m: &mut MetaM<'_>, es: &[Expr]) -> R<Level> {
    if es.is_empty() {
        return crate::meta::imports::panic_meta(
            m,
            "_private.Lean.Meta.Constructions.CtorElim.0.Lean.maxLevels",
            MODULE,
            32,
            2,
            "assertion violation: es.size > 0\n  ",
        );
    }
    let mut max_level = get_level(m, &es[0])?;
    for e in &es[1..] {
        let l = get_level(m, e)?;
        max_level = crate::data::vocab::level::mk_level_max_prime(max_level, l);
    }
    Ok(reassoc_max(&crate::data::vocab::level::normalize(
        &max_level,
    )))
}

/// `mkPULift r t`.
pub fn mk_pulift(m: &mut MetaM<'_>, r: &Level, t: &Expr) -> R<Expr> {
    let s = get_level(m, t)?;
    Ok(Expr::app(
        mk_const(PULIFT.get().clone(), list(vec![r.clone(), s])),
        t.clone(),
    ))
}

/// `withMkPULiftUp t k`: `PULift.up (k t')` for `t = PULift t'`.
pub fn with_mk_pulift_up(
    m: &mut MetaM<'_>,
    t: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> R<Expr>,
) -> R<Expr> {
    let t = whnf(m, t)?;
    if is_app_of_arity(&t, PULIFT.get(), 1) {
        let t2 = app_arg(&t);
        let e = k(m, t2.clone())?;
        Ok(mk_app_n(
            mk_const(PULIFT_UP.get().clone(), const_levels(&app_fn(&t))),
            &[t2, e],
        ))
    } else {
        throw_error(m, m!("withMkPULiftUp: expected PULift type, got ", t))
    }
}

/// `mkPULiftDown e`.
pub fn mk_pulift_down(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    let t = infer_type(m, e)?;
    let t = whnf(m, &t)?;
    if is_app_of_arity(&t, PULIFT.get(), 1) {
        let t2 = app_arg(&t);
        Ok(mk_app_n(
            mk_const(PULIFT_DOWN.get().clone(), const_levels(&app_fn(&t))),
            &[t2, e.clone()],
        ))
    } else {
        throw_error(m, m!("mkULiftDown: expected ULift type, got ", t))
    }
}

/// `mkNatLookupTableLifting n es`.
pub fn mk_nat_lookup_table_lifting(m: &mut MetaM<'_>, n: &Expr, es: &[Expr]) -> R<Expr> {
    let u = max_levels(m, es)?;
    let one = Level::succ(Level::zero());
    let u2 = reassoc_max(&crate::data::vocab::level::normalize(
        &crate::data::vocab::level::mk_level_max_prime(u.clone(), one),
    ));
    let mut lifted = Vec::new();
    for e in es {
        lifted.push(mk_pulift(m, &u, e)?);
    }
    crate::meta::small_utils::exports::mk_nat_lookup_table(
        m,
        n.clone(),
        Expr::sort(u2),
        &larray(&lifted),
    )
}

/// `mkCtorElimTypeName indName`.
pub fn mk_ctor_elim_type_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), LString::new("ctorElimType"))
}

/// `addAndCompile decl`.
pub fn add_and_compile(m: &mut MetaM<'_>, decl: Declaration) -> R<()> {
    crate::env::add_decl::add_and_compile(m.inner_mut(), decl, true, false).map(drop)
}

/// When the eliminators of a type get their code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Code {
    /// Each as it's declared.
    AtOnce,
    /// By [`compile_eliminators`], once the type's computed fields are there.
    Later,
}

/// `addAndCompile decl`, for an eliminator that takes a value of the type apart; without its code where that comes later.
fn add_eliminator(m: &mut MetaM<'_>, decl: Declaration, code: Code) -> R<()> {
    match code {
        Code::AtOnce => add_and_compile(m, decl),
        Code::Later => super::add_decl(m, decl),
    }
}

/// spec 023 FR120: compiles the eliminators of `ind_name` that [`mk_ctor_elim`] left without code. (Lean compiles them as it declares
/// them, before the type has its computed fields: then they read a constructor's fields where they stand in the type without those.)
/// Those of an imported type have theirs.
pub fn compile_eliminators(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    use crate::core::rt::CoreOps as _;
    let first = ctor_elim_name(ind_name);
    let env = m.inner().env();
    if crate::env::environment::is_imported_const(&env, &first) || !has_const(m, &first) {
        return Ok(());
    }
    let c = crate::core::rt::monad_env::get_const_info(m, ind_name.clone())?;
    let ConstantInfoView::InductInfo { val: info } = c.view() else {
        return Ok(());
    };
    let mut all = vec![first];
    all.extend(
        info.ctors()
            .iter()
            .map(|c| constructor_elim_name(ind_name, c)),
    );
    let mut done = Ok(());
    for (i, n) in all.into_iter().enumerate() {
        let one = lean_obj::LArray::from_vec(vec![n.clone()]);
        let compiled = crate::env::core_m_ops::compile_decls(m.inner_mut(), one, true).map(drop);
        done = done.and(compiled);
        if i > 0 {
            mark_sparse_cases_on(m, n);
        }
    }
    done
}

/// `modifyEnv fun env => markSparseCasesOn env declName`. (The compiler gives a function with this mark no code, so it comes behind that.)
fn mark_sparse_cases_on(m: &mut MetaM<'_>, decl_name: Name) {
    modify_env(m, |env| {
        crate::core::aux_recursor::mark_sparse_cases_on(env, decl_name)
    });
}

fn raw_nat(i: usize) -> Expr {
    Expr::lit(lean_types::lean::expr::Literal::nat_val(nat(i)))
}

/// `mkCtorElimType indName`: declares `indName.ctorElimType`.
fn mk_ctor_elim_type(m: &mut MetaM<'_>, ind_name: &Name) -> R<()> {
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoView::InductInfo { val: info } = c.view() else {
        return crate::meta::imports::unreachable_meta(
            m,
            "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkCtorElimType",
            MODULE,
            81,
            60,
        );
    };
    if info.ctors().len() == 0 {
        return Ok(());
    }
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let e = m.forall_telescope(cases_on_info.r#type().clone(), false, |m, xs, _| {
        let params = xs[..np.min(xs.len())].to_vec();
        let motive = elem(xs, np, default_expr);
        let alts = xs[(np + 1 + ni + 1).min(xs.len())..].to_vec();
        with_local_decl_d(
            m,
            CTOR_IDX.get().clone(),
            mk_const0(NAT.get()),
            |m, ctor_idx| {
                let mut es = Vec::new();
                for a in &alts {
                    es.push(infer_type(m, a)?);
                }
                let e = mk_nat_lookup_table_lifting(m, &ctor_idx, &es)?;
                let mut ys = params.clone();
                ys.extend([motive.clone(), ctor_idx.clone()]);
                mk_lambda_fvars(m, &ys, e)
            },
        )
    })?;
    let decl_name = mk_ctor_elim_type_name(ind_name);
    let ty = infer_type(m, &e)?;
    let dv = mk_definition_val_inferring_unsafe(
        m,
        decl_name.clone(),
        cases_on_info.level_params().clone(),
        ty,
        e,
        ReducibilityHints::abbrev(),
    );
    add_and_compile(m, Declaration::defn_decl(dv))?;
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
    });
    add_protected(m, &decl_name);
    set_reducible_attribute(m, &decl_name);
    Ok(())
}

/// `mkIndCtorElim indName`: declares `indName.ctorElim`.
fn mk_ind_ctor_elim(m: &mut MetaM<'_>, ind_name: &Name, code: Code) -> R<()> {
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoView::InductInfo { val: info } = c.view() else {
        return crate::meta::imports::unreachable_meta(m, MK_IND_CTOR_ELIM, MODULE, 109, 60);
    };
    let ctor_elim_type_name = mk_ctor_elim_type_name(ind_name);
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let (v, us) = levels_of_cases_on(m, &cases_on_info, MK_IND_CTOR_ELIM, MODULE, 113)?;
    let vus = |v: &Level| {
        let mut l = vec![v.clone()];
        l.extend(us.iter().cloned());
        list(l)
    };
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ctors = vec_of(info.ctors());
    let e = m.forall_telescope(cases_on_info.r#type().clone(), false, |m, xs, _| {
        let params = xs[..np.min(xs.len())].to_vec();
        let motive = elem(xs, np, default_expr);
        let indices = xs[(np + 1).min(xs.len())..(np + 1 + ni).min(xs.len())].to_vec();
        let major_arg = elem(xs, np + 1 + ni, default_expr);
        let mut ism = indices.clone();
        ism.push(major_arg);
        with_local_decl_d(
            m,
            CTOR_IDX.get().clone(),
            mk_const0(NAT.get()),
            |m, ctor_idx| {
                let mut pm = params.clone();
                pm.push(motive.clone());
                let k_type_f = mk_app_n(mk_const(ctor_elim_type_name.clone(), vus(&v)), &pm);
                let k_type = Expr::app(k_type_f.clone(), ctor_idx.clone());
                let mut pi = params.clone();
                pi.extend(ism.iter().cloned());
                let ctor_app = mk_app_n(mk_const(ctor_idx_name(ind_name), list(us.clone())), &pi);
                let h_type = mk_eq(m, ctor_idx.clone(), ctor_app)?;
                with_local_decl_d(m, H.get().clone(), h_type.clone(), |m, h| {
                    with_local_decl_d(m, K.get().clone(), k_type.clone(), |m, k| {
                        let body = mk_arrow(m, h_type.clone(), mk_app_n(motive.clone(), &ism))?;
                        let motive2 = mk_lambda_fvars(m, &ism, body)?;
                        let mut e = mk_const(cases_on_info.name().clone(), vus(&v));
                        e = mk_app_n(e, &params);
                        e = Expr::app(e, motive2);
                        e = mk_app_n(e, &ism);
                        let mut alts = Vec::new();
                        for (i, ctor_name) in ctors.iter().enumerate() {
                            let ctor =
                                mk_app_n(mk_const(ctor_name.clone(), list(us.clone())), &params);
                            let ctor_type = infer_type(m, &ctor)?;
                            alts.push(m.forall_telescope(ctor_type, false, |m, zs, _| {
                                let one = Level::succ(Level::zero());
                                let heq = mk_app_n(
                                    mk_const(EQ.get().clone(), list(vec![one])),
                                    &[mk_const0(NAT.get()), ctor_idx.clone(), raw_nat(i)],
                                );
                                with_local_decl_d(m, H.get().clone(), heq, |m, h2| {
                                    let e = crate::meta::app_builder::exports::mk_eq_nd_rec(
                                        m,
                                        k_type_f.clone(),
                                        k.clone(),
                                        h2.clone(),
                                    )?;
                                    let e = mk_pulift_down(m, &e)?;
                                    let e = mk_app_n(e, zs);
                                    let mut ys = zs.to_vec();
                                    ys.push(h2);
                                    mk_lambda_fvars(m, &ys, e)
                                })
                            })?);
                        }
                        let e = mk_app_n(e, &alts);
                        let e = Expr::app(e, h.clone());
                        let mut ys = params.clone();
                        ys.extend([motive.clone(), ctor_idx.clone()]);
                        ys.extend(ism.iter().cloned());
                        ys.extend([h.clone(), k.clone()]);
                        mk_lambda_fvars(m, &ys, e)
                    })
                })
            },
        )
    })?;
    let decl_name = ctor_elim_name(ind_name);
    let ty = infer_type(m, &e)?;
    let dv = mk_definition_val_inferring_unsafe(
        m,
        decl_name.clone(),
        cases_on_info.level_params().clone(),
        ty,
        e,
        ReducibilityHints::abbrev(),
    );
    add_eliminator(m, Declaration::defn_decl(dv), code)?;
    mark_aux_recursor(m, &decl_name);
    let n = decl_name.clone();
    modify_env(m, |env| {
        crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
    });
    add_protected(m, &decl_name);
    set_reducible_attribute(m, &decl_name);
    Ok(())
}

/// `mkCtorElim indName`: `T.ctorElimType`, `T.ctorElim` and the `T.ctor.elim`s. `code`: when the ones that take a value apart get theirs.
pub fn mk_ctor_elim(m: &mut MetaM<'_>, ind_name: &Name, code: Code) -> R<()> {
    if !has_const(m, &ctor_idx_name(ind_name)) {
        return Ok(());
    }
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoView::InductInfo { val: ind_val } = c.view() else {
        return Ok(());
    };
    if ind_val.ctors().len() <= 1 {
        return Ok(());
    }
    if crate::meta::infer_type::exports::is_prop_former_type(
        m,
        ind_val.to_constant_val().r#type().clone(),
    )? {
        return Ok(());
    }
    if !super::cases_on::is_large_eliminating(m, ind_name)? {
        return Ok(());
    }
    let exporting = !is_private_name(ind_name);
    super::ctor_idx::with_exporting(m, exporting, |m| {
        mk_ctor_elim_type(m, ind_name)?;
        mk_ind_ctor_elim(m, ind_name, code)?;
        mk_constructor_elim(m, ind_name, code)
    })
}

/// `mkConstructorElim indName`: the per-constructor eliminators `T.ctor.elim`.
fn mk_constructor_elim(m: &mut MetaM<'_>, ind_name: &Name, code: Code) -> R<()> {
    let c = crate::core::rt::monad_env::get_const_info(m, (ind_name).clone())?;
    let ConstantInfoView::InductInfo { val: info } = c.view() else {
        return crate::meta::imports::unreachable_meta(m, MK_CONSTRUCTOR_ELIM, MODULE, 166, 60);
    };
    let cases_on_name = crate::core::aux_recursor::mk_cases_on_name(ind_name.clone());
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let (v, us) = levels_of_cases_on(m, &cases_on_info, MK_CONSTRUCTOR_ELIM, MODULE, 169)?;
    let vus = || {
        let mut l = vec![v.clone()];
        l.extend(us.iter().cloned());
        list(l)
    };
    let ctor_elim_name_ = ctor_elim_name(ind_name);
    let ctor_elim_type_name = mk_ctor_elim_type_name(ind_name);
    let cases_on_info = get_const_val(m, &cases_on_name)?;
    let np = small(info.num_params());
    let ni = small(info.num_indices());
    let ctors = vec_of(info.ctors());
    for i in 0..ctors.len() {
        let decl_name = constructor_elim_name(ind_name, &ctors[i]);
        let e = m.forall_telescope(cases_on_info.r#type().clone(), false, |m, xs, _| {
            let params = xs[..np.min(xs.len())].to_vec();
            let motive = elem(xs, np, default_expr);
            let indices = xs[(np + 1).min(xs.len())..(np + 1 + ni).min(xs.len())].to_vec();
            let major_arg = elem(xs, np + 1 + ni, default_expr);
            let mut ism = indices.clone();
            ism.push(major_arg);
            // (`xs[…:]` is a subarray, and what's past its end is asked of a list's instance.)
            let alt = xs.get(np + 1 + ni + 1 + i).cloned();
            let alt = alt.unwrap_or_else(|| crate::data::panic::out_of_bounds(default_expr()));
            let mut pi = params.clone();
            pi.extend(ism.iter().cloned());
            let ctor_app = mk_app_n(mk_const(ctor_idx_name(ind_name), list(us.clone())), &pi);
            let h_type = mk_eq(m, ctor_app, raw_nat(i))?;
            with_local_decl_d(m, H.get().clone(), h_type, |m, h| {
                let mut e = mk_const(ctor_elim_name_.clone(), vus());
                e = mk_app_n(e, &params);
                e = Expr::app(e, motive.clone());
                e = Expr::app(e, raw_nat(i));
                e = mk_app_n(e, &ism);
                e = Expr::app(e, mk_eq_symm(m, h.clone())?);
                let mut pm = params.clone();
                pm.push(motive.clone());
                pm.push(raw_nat(i));
                let ctor_elim_type_app =
                    mk_app_n(mk_const(ctor_elim_type_name.clone(), vus()), &pm);
                let up = with_mk_pulift_up(m, &ctor_elim_type_app, |_, _| Ok(alt.clone()))?;
                e = Expr::app(e, up);
                let mut fv = params.clone();
                fv.push(motive.clone());
                fv.extend(ism.iter().cloned());
                fv.push(h);
                fv.push(alt.clone());
                mk_lambda_fvars(m, &fv, e)
            })
        })?;
        let decl_type = infer_type(m, &e)?;
        let dv = mk_definition_val_inferring_unsafe(
            m,
            decl_name.clone(),
            cases_on_info.level_params().clone(),
            decl_type,
            e,
            ReducibilityHints::abbrev(),
        );
        add_eliminator(m, Declaration::defn_decl(dv), code)?;
        mark_aux_recursor(m, &decl_name);
        if code == Code::AtOnce {
            mark_sparse_cases_on(m, decl_name.clone());
        }
        let n = decl_name.clone();
        modify_env(m, |env| {
            crate::meta::completion_name::exports::add_to_completion_black_list(env, n)
        });
        add_protected(m, &decl_name);
        super::cases_on_same_ctor::set_tag(
            m,
            crate::lean_globals::lean::elab::app::ELAB_AS_ELIM.get(),
            &decl_name,
        )?;
        set_reducible_attribute(m, &decl_name);
    }
    Ok(())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.reassocMax")]
    pub fn reassoc_max(l: Level) -> Level {
        super::reassoc_max(&l)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.maxLevels", boxed)]
    pub fn max_levels(m: &mut MetaM<'_>, es: lean_obj::LArray<Expr>) -> R<Level> {
        super::max_levels(m, &vec_of_array(&es))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkPULift", boxed)]
    pub fn mk_pulift(m: &mut MetaM<'_>, r: Level, t: Expr) -> R<Expr> {
        super::mk_pulift(m, &r, &t)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkPULiftDown", boxed)]
    pub fn mk_pulift_down(m: &mut MetaM<'_>, e: Expr) -> R<Expr> {
        super::mk_pulift_down(m, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkNatLookupTableLifting",
        boxed
    )]
    pub fn mk_nat_lookup_table_lifting(
        m: &mut MetaM<'_>,
        n: Expr,
        es: lean_obj::LArray<Expr>,
    ) -> R<Expr> {
        super::mk_nat_lookup_table_lifting(m, &n, &vec_of_array(&es))
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkCtorElimTypeName")]
    pub fn mk_ctor_elim_type_name(ind_name: Name) -> Name {
        super::mk_ctor_elim_type_name(&ind_name)
    }

    #[lean_obj::lean_export("Lean.mkCtorElimName")]
    pub fn mk_ctor_elim_name(ind_name: Name) -> Name {
        ctor_elim_name(&ind_name)
    }

    /// `indName` is borrowed by v4.36's compiled signature and owned by v4.37's.
    #[lean_obj::lean_export(
        "Lean.mkConstructorElimName",
        boxed,
        types(x0 = "&lean_types::init::prelude::Name")
    )]
    pub fn mk_constructor_elim_name(
        ind_name: impl std::borrow::Borrow<Name>,
        con_name: Name,
    ) -> Name {
        crate::meta_match::constructions::constructor_elim_name(ind_name.borrow(), &con_name)
    }

    #[lean_obj::lean_export("Lean.mkCtorElim", boxed)]
    pub fn mk_ctor_elim(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_ctor_elim(m, &ind_name, super::Code::AtOnce)
    }
}

/// More private helpers' compiled entries (Lean/Meta/Constructions/CtorElim.lean).
pub mod private_entries {
    use super::*;
    use lean_obj::{LArray, Obj, Value};

    /// `reassocMax.maxArgs l lvls`: `lvls` with `l`'s `max` arguments pushed, left to right.
    #[lean_obj::lean_export("_private.Lean.Meta.Constructions.CtorElim.0.Lean.reassocMax.maxArgs")]
    pub fn reassoc_max_max_args_e(l: Level, lvls: LArray<Level>) -> LArray<Level> {
        fn go(l: &Level, acc: &mut Vec<Level>) {
            match l.view() {
                LevelView::Max { a0, a1 } => {
                    go(a0, acc);
                    go(a1, acc);
                }
                _ => acc.push(l.clone()),
            }
        }
        let mut acc: Vec<Level> = lvls.iter().cloned().collect();
        go(&l, &mut acc);
        LArray::from_vec(acc)
    }
    /// `withMkPULiftUp t k`, its continuation a compiled `Expr → MetaM Expr`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.CtorElim.0.Lean.withMkPULiftUp",
        boxed
    )]
    pub fn with_mk_pulift_up_e(m: &mut MetaM<'_>, t: Expr, k: Obj) -> R<Expr> {
        super::with_mk_pulift_up(m, &t, move |m, t2| {
            lean_obj::closure::Closure::from_obj(k)
                .into_call(m, vec![t2.into_obj()])
                .map(Expr::from_obj)
                .map_err(Value::from_obj)
        })
    }
    /// `asPrivateAs n1 n2`: `n1`'s user name under `n2`'s private prefix, if any.
    /// `n₂` is borrowed by v4.36's compiled signature and owned by v4.37's.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.CtorElim.0.Lean.asPrivateAs",
        boxed,
        types(x1 = "&lean_types::init::prelude::Name")
    )]
    pub fn as_private_as_e(n1: Name, n2: impl std::borrow::Borrow<Name>) -> Name {
        let user = crate::core::private_name::private_to_user_name(n1);
        match crate::core::private_name::private_prefix_q(n2.borrow()).get() {
            Some(p) => slean_init::core_data::init::prelude::name_append_core(p, user),
            None => user,
        }
    }
    /// `mkCtorElimType indName`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkCtorElimType",
        boxed
    )]
    pub fn mk_ctor_elim_type_e(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_ctor_elim_type(m, &ind_name)
    }
    /// `mkIndCtorElim indName`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkIndCtorElim",
        boxed
    )]
    pub fn mk_ind_ctor_elim_e(m: &mut MetaM<'_>, ind_name: Name) -> R<()> {
        super::mk_ind_ctor_elim(m, &ind_name, super::Code::AtOnce)
    }
}
