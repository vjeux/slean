//! Port of Lean v4.36.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the metavariable telescopes `forallMetaTelescopeReducingAux` (with `forallMetaTelescope`,
//! `forallMetaTelescopeReducing` and `forallMetaBoundedTelescope`) and `lambdaMetaTelescope`.
//! Each binder becomes a fresh metavariable (synthetic for an instance-implicit binder in the
//! `forall` case), instantiated into the rest of the telescope by `instantiateRevRange`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::lean::expr::{BinderInfo, Expr};
use lean_types::lean::metavar_context::MetavarKind;

type Telescope = (Vec<Expr>, Vec<BinderInfo>, Expr);

/// `type.instantiateRevRange j mvars.size mvars`.
fn instantiate_rev_range(e: &Expr, j: usize, mvars: &[Expr]) -> Expr {
    crate::meta::imports::instantiate_rev_range_slice(e, j, mvars.len(), mvars)
}

fn is_eq_some(max: Option<&Nat>, n: usize) -> bool {
    max.is_some_and(|m| m.to_u64() == Some(n as u64))
}

/// `forallMetaTelescopeReducingAux.process reducing maxMVars? kind mvars bis j type`.
pub fn forall_meta_telescope_reducing_aux_process(
    m: &mut MetaM<'_>,
    reducing: bool,
    max_mvars: Option<&Nat>,
    kind: MetavarKind,
    mut mvars: Vec<Expr>,
    mut bis: Vec<BinderInfo>,
    mut j: usize,
    mut ty: Expr,
) -> MetaResult<Telescope> {
    loop {
        if is_eq_some(max_mvars, mvars.len()) {
            let ty = instantiate_rev_range(&ty, j, &mvars);
            return Ok((mvars, bis, ty));
        }
        match ty.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let d = instantiate_rev_range(binder_type, j, &mvars);
                let k = if binder_info == BinderInfo::InstImplicit {
                    MetavarKind::Synthetic
                } else {
                    kind
                };
                let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                    m,
                    Some(d),
                    k as u8,
                    binder_name.clone(),
                );
                mvars.push(mvar);
                bis.push(binder_info);
                let b = body.clone();
                ty = b;
            }
            _ => {
                let t = instantiate_rev_range(&ty, j, &mvars);
                if reducing {
                    let new_ty = m.whnf(t.clone())?;
                    if matches!(new_ty.view(), ExprView::ForallE { .. }) {
                        j = mvars.len();
                        ty = new_ty;
                        continue;
                    }
                }
                return Ok((mvars, bis, t));
            }
        }
    }
}

/// `forallMetaTelescopeReducingAux e reducing maxMVars? kind`.
pub fn forall_meta_telescope_reducing_aux(
    m: &mut MetaM<'_>,
    e: Expr,
    reducing: bool,
    max_mvars: Option<&Nat>,
    kind: MetavarKind,
) -> MetaResult<Telescope> {
    forall_meta_telescope_reducing_aux_process(
        m,
        reducing,
        max_mvars,
        kind,
        Vec::new(),
        Vec::new(),
        0,
        e,
    )
}

/// `lambdaMetaTelescope.process maxMVars? mvars bis j type`.
pub fn lambda_meta_telescope_process(
    m: &mut MetaM<'_>,
    max_mvars: Option<&Nat>,
    mut mvars: Vec<Expr>,
    mut bis: Vec<BinderInfo>,
    j: usize,
    mut ty: Expr,
) -> MetaResult<Telescope> {
    loop {
        if is_eq_some(max_mvars, mvars.len()) {
            break;
        }
        match ty.view() {
            ExprView::Lam {
                binder_type,
                body,
                binder_info,
                ..
            } => {
                let d = instantiate_rev_range(binder_type, j, &mvars);
                let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                    m,
                    Some(d),
                    MetavarKind::Natural as u8,
                    lean_types::init::prelude::Name::anonymous(),
                );
                mvars.push(mvar);
                bis.push(binder_info);
                let b = body.clone();
                ty = b;
            }
            _ => break,
        }
    }
    let ty = instantiate_rev_range(&ty, j, &mvars);
    Ok((mvars, bis, ty))
}

/// `lambdaMetaTelescope e maxMVars?`.
pub fn lambda_meta_telescope(
    m: &mut MetaM<'_>,
    e: &Expr,
    max_mvars: Option<&Nat>,
) -> MetaResult<Telescope> {
    lambda_meta_telescope_process(m, max_mvars, Vec::new(), Vec::new(), 0, e.clone())
}

/// The compiled entries.
pub mod exports {
    use super::*;
    use lean_types::{Boxed, Prod};

    type Out = Prod<LArray<Expr>, Prod<LArray<Boxed<BinderInfo>>, Expr>>;

    fn out((mvars, bis, ty): Telescope) -> Out {
        Prod::new(
            LArray::from_vec(mvars),
            Prod::new(
                LArray::from_vec(bis.into_iter().map(Boxed::new).collect()),
                ty,
            ),
        )
    }
    fn bis_of(bis: &LArray<Boxed<BinderInfo>>) -> Vec<BinderInfo> {
        bis.iter().map(|b| b.get()).collect()
    }
    fn usize_of(n: &Nat) -> usize {
        n.to_u64().map_or(usize::MAX, |n| n as usize)
    }

    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallMetaTelescopeReducingAux", boxed, repr(x3 = u8))]
    pub fn forall_meta_telescope_reducing_aux(
        m: &mut MetaM<'_>,
        e: Expr,
        reducing: bool,
        max_mvars: lean_types::Option<Nat>,
        kind: MetavarKind,
    ) -> MetaResult<Out> {
        super::forall_meta_telescope_reducing_aux(m, e, reducing, max_mvars.get(), kind).map(out)
    }
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.forallMetaTelescopeReducingAux.process", boxed, repr(x2 = u8))]
    pub fn forall_meta_telescope_reducing_aux_process(
        m: &mut MetaM<'_>,
        reducing: bool,
        max_mvars: lean_types::Option<Nat>,
        kind: MetavarKind,
        mvars: LArray<Expr>,
        bis: LArray<Boxed<BinderInfo>>,
        j: Nat,
        ty: Expr,
    ) -> MetaResult<Out> {
        super::forall_meta_telescope_reducing_aux_process(
            m,
            reducing,
            max_mvars.get(),
            kind,
            mvars.iter().cloned().collect(),
            bis_of(&bis),
            usize_of(&j),
            ty,
        )
        .map(out)
    }
    #[lean_obj::lean_export("Lean.Meta.forallMetaTelescope", boxed, repr(x1 = u8))]
    pub fn forall_meta_telescope(m: &mut MetaM<'_>, e: Expr, kind: MetavarKind) -> MetaResult<Out> {
        super::forall_meta_telescope_reducing_aux(m, e, false, None, kind).map(out)
    }
    #[lean_obj::lean_export("Lean.Meta.forallMetaTelescopeReducing", boxed, repr(x2 = u8))]
    pub fn forall_meta_telescope_reducing(
        m: &mut MetaM<'_>,
        e: Expr,
        max_mvars: lean_types::Option<Nat>,
        kind: MetavarKind,
    ) -> MetaResult<Out> {
        super::forall_meta_telescope_reducing_aux(m, e, true, max_mvars.get(), kind).map(out)
    }
    #[lean_obj::lean_export("Lean.Meta.forallMetaBoundedTelescope", boxed, repr(x2 = u8))]
    pub fn forall_meta_bounded_telescope(
        m: &mut MetaM<'_>,
        e: Expr,
        max_mvars: Nat,
        kind: MetavarKind,
    ) -> MetaResult<Out> {
        super::forall_meta_telescope_reducing_aux(m, e, true, Some(&max_mvars), kind).map(out)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Basic.0.Lean.Meta.lambdaMetaTelescope.process",
        boxed
    )]
    pub fn lambda_meta_telescope_process(
        m: &mut MetaM<'_>,
        max_mvars: &lean_types::Option<Nat>,
        mvars: LArray<Expr>,
        bis: LArray<Boxed<BinderInfo>>,
        j: &Nat,
        ty: &Expr,
    ) -> MetaResult<Out> {
        super::lambda_meta_telescope_process(
            m,
            max_mvars.get(),
            mvars.iter().cloned().collect(),
            bis_of(&bis),
            usize_of(j),
            ty.clone(),
        )
        .map(out)
    }
    #[lean_obj::lean_export("Lean.Meta.lambdaMetaTelescope", boxed)]
    pub fn lambda_meta_telescope(
        m: &mut MetaM<'_>,
        e: &Expr,
        max_mvars: &lean_types::Option<Nat>,
    ) -> MetaResult<Out> {
        super::lambda_meta_telescope(m, e, max_mvars.get()).map(out)
    }
}
