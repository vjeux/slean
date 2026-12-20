//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Case.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): `casesOn` / sparse `casesOn` binder-type computation
//! and `caseView?` recognition.

#![forbid(unsafe_code)]

use crate::core::aux_recursor::{is_cases_on_recursor, is_sparse_cases_on};
use crate::core::rt::core_m::CoreOps as _;
use crate::data::vocab::expr as ev;
use crate::elab::raw_term::subst::{LiftCache, instantiate_rev_memo, lift_memo, lower_loose_bvars};
use crate::meta::imports::expr_instantiate_level_params;
use crate::meta_match::constructions::sparse_cases_on::{
    find_sparse_cases_on_q, get_sparse_cases_on_info_core,
};
use crate::tactic::calls::expr_eqv;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _, NameView};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi as _, ConstructorValApi as _, InductiveVal,
    InductiveValApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::{List, ListApi as _, OptionApi as _};

pub type MetaR<T> = Result<T, Exception>;

pub fn mk_cases_on_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), LString::new("casesOn"))
}

pub fn mk_ctor_idx_name(ind_name: &Name) -> Name {
    Name::str(ind_name.clone(), LString::new("ctorIdx"))
}

pub fn motive_binders(
    cache: &mut LiftCache,
    ind: &InductiveVal,
    us: &List<Level>,
    params: &[Expr],
) -> Option<Vec<(Name, Expr)>> {
    let cv = ind.to_constant_val();
    let mut t = expr_instantiate_level_params(cv.r#type(), cv.level_params(), us);
    for _ in params {
        if let ExprView::ForallE { body, .. } = t.view() {
            t = body.clone();
        } else {
            return None;
        }
    }
    t = instantiate_rev_memo(cache, &t, params, false);
    let ni = ind.num_indices().to_u64().unwrap_or(0) as usize;
    let mut bs = Vec::with_capacity(ni + 1);
    for _ in 0..ni {
        if let ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            ..
        } = t.view()
        {
            bs.push((binder_name.clone(), binder_type.clone()));
            t = body.clone();
        } else {
            return None;
        }
    }
    let mut major_args = Vec::with_capacity(params.len() + ni);
    for p in params {
        major_args.push(lift_memo(cache, p, ni, 0));
    }
    for j in (0..ni).rev() {
        major_args.push(Expr::bvar(Nat::from_u64(j as u64)));
    }
    let major_ty = ev::mk_app_n(
        Expr::r#const(cv.name().clone(), us.clone()),
        &LArray::from_vec(major_args),
    );
    bs.push((Name::str(Name::anonymous(), LString::new("x")), major_ty));
    Some(bs)
}

pub fn minor_domains(
    cache: &mut LiftCache,
    ty: &Expr,
    head_args: &[Expr],
    n: usize,
) -> Option<Vec<Expr>> {
    let mut b = ty.clone();
    for _ in head_args {
        if let ExprView::ForallE { body, .. } = b.view() {
            b = body.clone();
        } else {
            return None;
        }
    }
    let mut doms = Vec::with_capacity(n);
    for j in 0..n {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = b.view()
        {
            let lowered = lower_loose_bvars(binder_type, j, j);
            doms.push(instantiate_rev_memo(cache, &lowered, head_args, false));
            b = body.clone();
        } else {
            return None;
        }
    }
    Some(doms)
}

pub fn catch_all_hyp_type(
    cache: &mut LiftCache,
    ty: &Expr,
    head_args: &[Expr],
    k: usize,
) -> Option<Expr> {
    let doms = minor_domains(cache, ty, head_args, k + 1)?;
    let last = doms.last()?;
    if let ExprView::ForallE { binder_type, .. } = last.view() {
        Some(binder_type.clone())
    } else {
        None
    }
}

pub struct CaseView {
    pub ind: InductiveVal,
    pub motive_lvl: Option<Level>,
    pub major_ty: Expr,
    pub major: Expr,
    pub motive_fn: Expr,
    pub nondep: bool,
    pub ctors: Vec<Name>,
    pub minors: Vec<Expr>,
    pub else_alt: Option<Expr>,
    pub extra: Vec<Expr>,
}

fn fields_match(minor: &Expr, ty: &Expr, n: usize) -> bool {
    let mut m = minor.clone();
    let mut t = ty.clone();
    for _ in 0..n {
        let (mdom, mbody) = match m.view() {
            ExprView::Lam {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => return false,
        };
        let (dom, body) = match t.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => (binder_type.clone(), body.clone()),
            _ => return false,
        };
        if !expr_eqv(&mdom, &dom) {
            return false;
        }
        m = mbody;
        t = body;
    }
    true
}

pub fn case_view_q(m: &mut MetaM<'_>, e: &Expr) -> MetaR<Option<CaseView>> {
    let head = ev::get_app_fn(e);
    let (c, lvls) = match head.view() {
        ExprView::Const { decl_name, us } => (decl_name.clone(), us.clone()),
        _ => return Ok(None),
    };
    let env = m.inner().env();
    let (ind_name, ctors_opt): (Name, Option<Vec<Name>>) =
        if is_cases_on_recursor(env.clone(), c.clone()) {
            match c.view() {
                NameView::Str { pre, .. } => (pre.clone(), None),
                _ => return Ok(None),
            }
        } else if is_sparse_cases_on(env.clone(), c.clone()) {
            let Some(info) = get_sparse_cases_on_info_core(&env, &c) else {
                return Ok(None);
            };
            use lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfoApi as _;
            let interesting: Vec<Name> = info.insteresting_ctors().iter().cloned().collect();
            let found = find_sparse_cases_on_q(m, info.ind_name(), &interesting)?;
            if found.as_ref() != Some(&c) {
                return Ok(None);
            }
            (info.ind_name().clone(), Some(interesting))
        } else {
            return Ok(None);
        };

    let Some(ci) = crate::env::environment::find_q(env.clone(), ind_name.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ind = match ci.view() {
        ConstantInfoView::InductInfo { val } => val.clone(),
        _ => return Ok(None),
    };
    let np = ind.num_params().to_u64().unwrap_or(0) as usize;
    let ni = ind.num_indices().to_u64().unwrap_or(0) as usize;
    let all_ctors: Vec<Name> = ind.ctors().iter().cloned().collect();
    let ctors: Vec<Name> = ctors_opt.clone().unwrap_or_else(|| all_ctors.clone());
    let nalts = ctors.len() + usize::from(ctors_opt.is_some());
    let args: Vec<Expr> = ev::get_app_args(e.clone()).iter().cloned().collect();
    if args.len() < np + ni + 2 + nalts || ev::has_loose_bvars(e) {
        return Ok(None);
    }

    let cases_name = mk_cases_on_name(&ind_name);
    let Some(cases_info) = crate::env::environment::find_q(env.clone(), cases_name, false)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let cases_cv = crate::data::vocab::declaration::to_constant_val(&cases_info);
    let cases_lparams_len = cases_cv.level_params().iter().count();
    let ind_lparams_len = ind.to_constant_val().level_params().iter().count();
    let lvls_vec: Vec<Level> = lvls.iter().cloned().collect();
    let (motive_lvl, us_vec) = if cases_lparams_len == ind_lparams_len + 1 {
        (
            lvls_vec.first().cloned(),
            lvls_vec.get(1..).unwrap_or(&[]).to_vec(),
        )
    } else {
        (None, lvls_vec.clone())
    };
    if us_vec.len() != ind_lparams_len || cases_lparams_len != lvls_vec.len() {
        return Ok(None);
    }
    let us = List::from_vec(us_vec);

    let params = &args[..np];
    let motive = args[np].clone();
    let idxs = &args[np + 1..np + 1 + ni];
    let major = args[np + 1 + ni].clone();
    let head_args = &args[..np + ni + 2];
    let minors = args[np + ni + 2..np + ni + 2 + ctors.len()].to_vec();
    let else_alt = if ctors_opt.is_some() {
        Some(args[np + ni + 2 + ctors.len()].clone())
    } else {
        None
    };

    let sparse_ty = if ctors_opt.is_some() {
        let Some(sci) = crate::env::environment::find_q(env.clone(), c.clone(), false)
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let scv = crate::data::vocab::declaration::to_constant_val(&sci);
        Some(expr_instantiate_level_params(
            scv.r#type(),
            scv.level_params(),
            &lvls,
        ))
    } else {
        None
    };

    let mut cache = LiftCache::default();
    let Some(bs) = motive_binders(&mut cache, &ind, &us, params) else {
        return Ok(None);
    };
    let mut cur_m = motive.clone();
    let mut motive_has_computed = true;
    for (_, ty) in &bs {
        match cur_m.view() {
            ExprView::Lam {
                binder_type, body, ..
            } if expr_eqv(binder_type, ty) => {
                cur_m = body.clone();
            }
            _ => {
                motive_has_computed = false;
                break;
            }
        }
    }
    let cases_ty = expr_instantiate_level_params(cases_cv.r#type(), cases_cv.level_params(), &lvls);
    let Some(minor_tys) = minor_domains(&mut cache, &cases_ty, head_args, all_ctors.len()) else {
        return Ok(None);
    };
    let catch_all_ty = if let Some(ref sty) = sparse_ty {
        let Some(hty) = catch_all_hyp_type(&mut cache, sty, head_args, ctors.len()) else {
            return Ok(None);
        };
        Some(hty)
    } else {
        None
    };

    for (minor, ctor) in minors.iter().zip(ctors.iter()) {
        let Some(cci) = crate::env::environment::find_q(env.clone(), ctor.clone(), false)
            .get()
            .cloned()
        else {
            return Ok(None);
        };
        let ConstantInfoView::CtorInfo { val: ctor_val } = cci.view() else {
            return Ok(None);
        };
        let cidx = ctor_val.cidx().to_u64().unwrap_or(0) as usize;
        let nf = ctor_val.num_fields().to_u64().unwrap_or(0) as usize;
        if !fields_match(minor, &minor_tys[cidx], nf) {
            return Ok(None);
        }
    }
    if let (Some(el), Some(hty)) = (&else_alt, &catch_all_ty) {
        match el.view() {
            ExprView::Lam { binder_type, .. } if expr_eqv(binder_type, hty) => {}
            _ => return Ok(None),
        }
    }

    let mut pi_args = params.to_vec();
    pi_args.extend_from_slice(idxs);
    let major_ty = ev::mk_app_n(Expr::r#const(ind_name, us), &LArray::from_vec(pi_args));
    let nondep = motive_has_computed && !ev::has_loose_bvars(&cur_m);
    let extra = args[np + ni + 2 + nalts..].to_vec();
    let _: Option<&ConstantInfo> = None;

    Ok(Some(CaseView {
        ind,
        motive_lvl,
        major_ty,
        major,
        motive_fn: motive,
        nondep,
        ctors,
        minors,
        else_alt,
        extra,
    }))
}
