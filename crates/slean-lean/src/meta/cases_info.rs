//! Port of Lean v4.36.0's `src/Lean/Meta/CasesInfo.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `getCasesInfo?`, the shape of a `casesOn`-like declaration (its
//! discriminant, motive and alternatives), and `CasesInfo.numAlts`.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::monad::Layer;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::data::range::polymorphic::p_range::{Rco, RcoApi as _};
use lean_types::lean::declaration::ConstructorValApi as _;
use lean_types::lean::meta::cases_info::{
    CasesAltInfo, CasesAltInfoApi as _, CasesInfo, CasesInfoApi as _,
};

type R<T> = MetaResult<T>;

/// `assert!`/`unreachable!` failing at `line`:`col` of Lean/Meta/CasesInfo.lean in
/// `getCasesInfo?`: Lean's panic message, then the default `MetaM` action (which throws the
/// default exception).
fn panic_at<T>(line: usize, col: usize, msg: &str) -> R<T> {
    let text = format!("PANIC at Lean.getCasesInfo? Lean.Meta.CasesInfo:{line}:{col}: {msg}");
    let _: Nat = lean_calls::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(Nat::small(0)),
        LString::new(&text),
    );
    use lean_types::init::prelude::InhabitedApi as _;
    Err(
        crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone(),
    )
}

fn idx_of(xs: &[Expr], e: &Expr) -> Option<usize> {
    xs.iter().position(|x| x == e)
}

/// `getConstInfoCtor n`.
fn get_const_info_ctor(
    m: &mut MetaM<'_>,
    n: &Name,
) -> R<lean_types::lean::declaration::ConstructorVal> {
    use lean_types::lean::declaration::ConstantInfoView;
    match crate::meta::imports::environment_find_q(&m.env(), n)
        .as_ref()
        .map(|c| c.view())
    {
        Some(ConstantInfoView::CtorInfo { val }) => Ok(val.clone()),
        Some(_) => crate::meta::imports::throw_error_meta(
            m,
            crate::m!(
                "`",
                crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                "` is not a constructor"
            ),
        ),
        None => crate::meta::imports::throw_unknown_constant(m, n.clone()),
    }
}

/// The `forallTelescope` body of `getCasesInfo?`.
fn cases_info_body(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    xs: &[Expr],
    r: &Expr,
) -> R<Option<CasesInfo>> {
    let arity = xs.len();
    if !matches!(r.view(), ExprView::App { .. }) {
        return panic_at(63, 6, "assertion violation: r.isApp\n      ");
    }
    let major = crate::data::vocab::expr::app_arg_bang(r);
    if !matches!(major.view(), ExprView::Fvar { .. }) {
        return panic_at(
            64,
            6,
            "assertion violation: r.appArg!.isFVar  -- major argument\n      ",
        );
    }
    let motive = r.get_app_fn();
    if !matches!(motive.view(), ExprView::Fvar { .. }) {
        return panic_at(
            65,
            6,
            "assertion violation: r.getAppFn.isFVar -- motive\n      ",
        );
    }
    let Some(discr_pos) = idx_of(xs, &major) else {
        return panic_at(66, 49, "unreachable code has been reached");
    };
    let Some(motive_pos) = idx_of(xs, &motive) else {
        return panic_at(67, 51, "unreachable code has been reached");
    };
    let discr_ty = m.infer_type(xs[discr_pos].clone())?;
    let ExprView::Const {
        decl_name: ind_name,
        ..
    } = discr_ty.get_app_fn().view()
    else {
        return panic_at(68, 76, "unreachable code has been reached");
    };
    let ind_name = ind_name.clone();
    let mut xs_tys = Vec::new();
    for x in &xs[discr_pos + 1..] {
        xs_tys.push(m.infer_type(x.clone())?);
    }
    let has_side_condition = !xs_tys.is_empty()
        && crate::data::vocab::expr::get_forall_body(&xs_tys[0]).get_app_fn() != motive;
    let lower = discr_pos + if has_side_condition { 2 } else { 1 };
    let mut alt_num_params = Vec::new();
    for idx in lower..arity {
        let ty = xs_tys.get(idx - discr_pos - 1).cloned().unwrap_or_else(|| {
            lean_calls::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(crate::data::vocab::expr::mk_bvar(
                    Nat::small(0),
                )),
                LString::new("Error: index out of bounds"),
            )
        });
        let discr = xs[discr_pos].clone();
        let alt = m.forall_telescope(ty, false, |m, ys, mr| -> R<CasesAltInfo> {
            if !matches!(mr.view(), ExprView::App { .. }) {
                return panic_at(75, 10, "assertion violation: mr.isApp\n          ");
            }
            let motive_arg = crate::data::vocab::expr::app_arg_bang(&mr);
            if matches!(motive_arg.view(), ExprView::Fvar { .. }) {
                if motive_arg != discr {
                    return panic_at(
                        80,
                        12,
                        "assertion violation: motiveArg == xs[discrPos]!\n            ",
                    );
                }
                Ok(CasesAltInfo::default(Nat::small(ys.len())))
            } else {
                let ExprView::Const {
                    decl_name: ctor_name,
                    ..
                } = motive_arg.get_app_fn().view()
                else {
                    return panic_at(84, 65, "unreachable code has been reached");
                };
                let ctor_name = ctor_name.clone();
                let ctor_val = get_const_info_ctor(m, &ctor_name)?;
                Ok(CasesAltInfo::ctor(ctor_name, ctor_val.num_fields().clone()))
            }
        })?;
        alt_num_params.push(alt);
    }
    Ok(Some(slean_version::if_else_ge_4_35!({
        CasesInfo::mk(
            decl_name.clone(),
            ind_name,
            Nat::small(arity),
            Nat::small(discr_pos),
            Nat::small(motive_pos),
            Rco::mk(Nat::small(lower), Nat::small(arity)),
            LArray::from_vec(alt_num_params),
        )
    } else {
        {
            let _ = motive_pos;
            CasesInfo::mk(
                decl_name.clone(),
                ind_name,
                Nat::small(arity),
                Nat::small(discr_pos),
                Rco::mk(Nat::small(lower), Nat::small(arity)),
                LArray::from_vec(alt_num_params),
            )
        }
    })))
}

/// `getCasesInfo? declName`.
pub fn get_cases_info_q(core: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<Option<CasesInfo>> {
    if !crate::core::aux_recursor::is_cases_on_like(core.env().clone(), decl_name.clone()) {
        return Ok(None);
    }
    use lean_obj::monad::MonadHandle as _;
    // `MetaM.run'` with the default context and state (`{}`, which the derived `Inhabited`
    // instances build). `getConstVal` runs in the same `CoreM`, before the telescope.
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = Layer::run(&ctx, st, core.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let m: &mut MetaM<'_> = &mut m3;
        let info = crate::meta::imports::get_const_val_ref(m, &decl_name)?;
        let ty = lean_types::lean::declaration::ConstantValApi::r#type(&info).clone();
        m.forall_telescope(ty, false, |m, xs, r| cases_info_body(m, decl_name, xs, &r))
    });
    r
}

/// `c.numAlts`.
pub fn num_alts(c: &CasesInfo) -> usize {
    c.alt_num_params().len()
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn get_cases_info_q(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> CoreResult<lean_types::Option<CasesInfo>> {
        Ok(lean_types::Option::from_option(super::get_cases_info_q(
            m, &decl_name,
        )?))
    }
    pub fn num_alts(c: &CasesInfo) -> Nat {
        Nat::small(super::num_alts(c))
    }
}
