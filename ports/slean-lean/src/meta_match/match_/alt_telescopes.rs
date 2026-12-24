//! `Lean.Meta.Match.AltTelescopes` (`Lean/Meta/Match/AltTelescopes.lean`): telescopes for the
//! alternatives of matchers and splitters, used by `Match.MatchEqs` and `MatcherApp.Transform`.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta_match::match_::named_patterns::{is_named_pattern_q, unfold_named_pattern};
use crate::meta_match::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::meta::basic::ContextApi;
use lean_types::lean::meta::r#match::matcher_info::{AltParamInfo, AltParamInfoApi};
use lean_types::lean::metavar_context::LocalInstanceApi;
use lean_types::prelude::*;

names! {
    UNIT_UNIT = "Unit.unit";
}

fn whnf_forall(m: &mut MetaM<'_>, e: &Expr) -> R<Expr> {
    crate::meta::meta_basic::exports::whnf_forall(m, e.clone())
}

/// `withReplaceFVarId fvarId e x`: `x` with `fvarId` replaced by `e` in the local context, and
/// out of the local instances.
pub fn with_replace_fvar_id<T>(
    m: &mut MetaM<'_>,
    fvar_id: &FVarId,
    e: &Expr,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let ctx = m.context().clone();
    let lctx = crate::data::vocab::local_context::lctx_replace_fvar_id(
        fvar_id.clone(),
        e.clone(),
        ctx.lctx().clone(),
    );
    let insts: Vec<_> = ctx.local_instances().iter().cloned().collect();
    let insts = match insts.iter().position(|i| fvar_id_of(i.fvar()) == *fvar_id) {
        Some(idx) => {
            let mut v = insts;
            v.remove(idx);
            LArray::from_vec(v)
        }
        None => ctx.local_instances().clone(),
    };
    let ctx = ctx.with_lctx(lctx).with_local_instances(insts);
    m.with_meta_ctx(&ctx, x)
}

/// `forallAltVarsTelescope.isNamedPatternProof type h`.
fn is_named_pattern_proof(ty: &Expr, h: &Expr) -> bool {
    // `h` is the closure's capture (spec 003 FR13).
    let p = Closure::from_fn_with(vec![h.clone().into_obj()], 1, |caps, mut args: Vec<Obj>| {
        let h = Expr::cast_ref(&caps[0]);
        let e = Expr::from_obj(args.pop().expect("one argument"));
        let r = match is_named_pattern_q(&e) {
            Some(e) => app_arg(&e) == *h,
            None => false,
        };
        Obj::boxed(r as usize)
    });
    crate::data::util::find_expr::find_q(&p.into_obj(), ty)
        .get()
        .is_some()
}

/// The continuation of [`forall_alt_vars_telescope`]: `k ys args mask type`.
pub type AltVarsK<'k, T> =
    dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>, Vec<bool>, Expr) -> R<T> + 'k;

/// `forallAltVarsTelescope.go ys args mask i type`.
#[allow(clippy::too_many_arguments)]
pub fn forall_alt_vars_telescope_go<T>(
    m: &mut MetaM<'_>,
    alt_type: &Expr,
    num_fields: usize,
    ys: Vec<Expr>,
    args: Vec<Expr>,
    mask: Vec<bool>,
    i: usize,
    ty: Expr,
    k: &mut AltVarsK<'_, T>,
) -> R<T> {
    let ty = whnf_forall(m, &ty)?;
    if i < num_fields {
        let ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            ..
        } = ty.view()
        else {
            return throw_error(
                m,
                m!(
                    "expecting ",
                    num_fields,
                    " parameters, but found type",
                    indent_expr(alt_type)
                ),
            );
        };
        let (n, b) = (n.clone(), b.clone());
        let d = unfold_named_pattern(m, d)?;
        with_local_decl_d(m, n, d.clone(), |m, y| {
            let type_new = slean_leanobj::instantiate::instantiate1(&b, &y);
            if let Some((_, lhs, rhs)) = crate::meta::match_util::match_eq_q(m, &d)?
                && is_fvar(&lhs)
                && ys.contains(&lhs)
                && args.contains(&lhs)
                && is_named_pattern_proof(&type_new, &y)
            {
                let j = ys.iter().position(|x| *x == lhs).expect("unreachable");
                let mut ys = ys;
                ys.remove(j);
                let kk = args.iter().position(|x| *x == lhs).expect("unreachable");
                let mut mask = mask;
                mask[kk] = false;
                let mut args: Vec<Expr> = args
                    .iter()
                    .map(|a| if *a == lhs { rhs.clone() } else { a.clone() })
                    .collect();
                let arg = mk_eq_refl(m, rhs.clone())?;
                let type_new =
                    crate::data::vocab::expr2::replace_fvar(&type_new, lhs.clone(), &rhs);
                return with_replace_fvar_id(m, &fvar_id_of(&lhs), &rhs, |m| {
                    with_replace_fvar_id(m, &fvar_id_of(&y), &arg, |m| {
                        args.push(arg.clone());
                        mask.push(false);
                        forall_alt_vars_telescope_go(
                            m,
                            alt_type,
                            num_fields,
                            ys,
                            args,
                            mask,
                            i + 1,
                            type_new,
                            k,
                        )
                    })
                });
            }
            let mut ys = ys;
            ys.push(y.clone());
            let mut args = args;
            args.push(y);
            let mut mask = mask;
            mask.push(true);
            forall_alt_vars_telescope_go(
                m,
                alt_type,
                num_fields,
                ys,
                args,
                mask,
                i + 1,
                type_new,
                k,
            )
        })
    } else {
        let ty = unfold_named_pattern(m, &ty)?;
        k(m, ys, args, mask, ty)
    }
}

/// `forallAltVarsTelescope altType altInfo k`: the alternative's telescope with the named
/// pattern variables and their equation proofs eliminated, and the `Unit` parameter of an
/// otherwise argumentless alternative instantiated.
pub fn forall_alt_vars_telescope<T>(
    m: &mut MetaM<'_>,
    alt_type: &Expr,
    alt_info: &AltParamInfo,
    k: &mut AltVarsK<'_, T>,
) -> R<T> {
    if !alt_info.num_overlaps().is_zero() {
        return crate::meta::imports::panic_meta(
            m,
            "Lean.Meta.Match.forallAltVarsTelescope",
            "Lean.Meta.Match.AltTelescopes",
            45,
            2,
            "assertion violation: altInfo.numOverlaps = 0\n  ",
        );
    }
    if alt_info.has_unit_thunk() {
        let ty = whnf_forall(m, alt_type)?;
        let ty = unfold_named_pattern(m, &ty)?;
        let unit = mk_const0(UNIT_UNIT.get());
        let ty = crate::meta::basic_misc::exports::instantiate_forall(
            m,
            ty,
            &larray(std::slice::from_ref(&unit)),
        )?;
        return k(m, Vec::new(), vec![unit], vec![false], ty);
    }
    let num_fields = small(alt_info.num_fields());
    forall_alt_vars_telescope_go(
        m,
        alt_type,
        num_fields,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        0,
        alt_type.clone(),
        k,
    )
}

/// The continuation of [`forall_alt_telescope`]: `k ys eqs args mask type`.
pub type AltK<'k, T> =
    dyn FnMut(&mut MetaM<'_>, Vec<Expr>, Vec<Expr>, Vec<Expr>, Vec<bool>, Expr) -> R<T> + 'k;

/// `forallAltTelescope.go ys eqs args mask i type`.
#[allow(clippy::too_many_arguments)]
pub fn forall_alt_telescope_go<T>(
    m: &mut MetaM<'_>,
    alt_type: &Expr,
    num_discr_eqs: usize,
    ys: Vec<Expr>,
    eqs: Vec<Expr>,
    args: Vec<Expr>,
    mask: Vec<bool>,
    i: usize,
    ty: Expr,
    k: &mut AltK<'_, T>,
) -> R<T> {
    let ty = whnf_forall(m, &ty)?;
    if i < num_discr_eqs {
        let ExprView::ForallE {
            binder_name: n,
            binder_type: d,
            body: b,
            ..
        } = ty.view()
        else {
            return throw_error(
                m,
                m!(
                    "expecting ",
                    num_discr_eqs,
                    " equalities, but found type",
                    indent_expr(alt_type)
                ),
            );
        };
        let (n, d, b) = (n.clone(), d.clone(), b.clone());
        let arg = if let Some((_, _, rhs)) = crate::meta::match_util::match_eq_q(m, &d)? {
            mk_eq_refl(m, rhs)?
        } else if let Some((_, _, _, rhs)) = crate::meta::match_util::match_heq_q(m, &d)? {
            mk_heq_refl(m, rhs)?
        } else {
            return throw_error(
                m,
                m!("unexpected match alternative type", indent_expr(alt_type)),
            );
        };
        with_local_decl_d(m, n, d, |m, eq| {
            let type_new = slean_leanobj::instantiate::instantiate1(&b, &eq);
            let mut eqs = eqs;
            eqs.push(eq);
            let mut args = args;
            args.push(arg);
            let mut mask = mask;
            mask.push(false);
            forall_alt_telescope_go(
                m,
                alt_type,
                num_discr_eqs,
                ys,
                eqs,
                args,
                mask,
                i + 1,
                type_new,
                k,
            )
        })
    } else {
        let ty = unfold_named_pattern(m, &ty)?;
        k(m, ys, eqs, args, mask, ty)
    }
}

/// `forallAltTelescope altType altInfo numDiscrEqs k`: [`forall_alt_vars_telescope`], then the
/// equations of the `h : discr` discriminants replaced by `rfl` proofs.
pub fn forall_alt_telescope<T>(
    m: &mut MetaM<'_>,
    alt_type: &Expr,
    alt_info: &AltParamInfo,
    num_discr_eqs: usize,
    k: &mut AltK<'_, T>,
) -> R<T> {
    forall_alt_vars_telescope(
        m,
        alt_type,
        alt_info,
        &mut |m, ys, args, mask, alt_type2| {
            forall_alt_telescope_go(
                m,
                alt_type,
                num_discr_eqs,
                ys,
                Vec::new(),
                args,
                mask,
                0,
                alt_type2,
                k,
            )
        },
    )
}

fn bools(mask: &[bool]) -> LArray<lean_types::Boxed<bool>> {
    LArray::from_vec(mask.iter().map(|b| lean_types::Boxed::new(*b)).collect())
}

/// The compiled entries: the continuations are Lean closures.
pub mod exports {
    use super::*;

    fn vec_of(a: &LArray<Expr>) -> Vec<Expr> {
        a.iter().cloned().collect()
    }
    fn bools_of(a: &LArray<lean_types::Boxed<bool>>) -> Vec<bool> {
        a.iter().map(|b| b.get()).collect()
    }

    /// `forallAltVarsTelescope.go altType altInfo k ys args mask i type`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Match.AltTelescopes.0.Lean.Meta.Match.forallAltVarsTelescope.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn forall_alt_vars_telescope_go(
        m: &mut MetaM<'_>,
        alt_type: Expr,
        alt_info: AltParamInfo,
        k: Obj,
        ys: LArray<Expr>,
        args: LArray<Expr>,
        mask: LArray<lean_types::Boxed<bool>>,
        i: Nat,
        ty: Expr,
    ) -> R<Obj> {
        let k = Closure::from_obj(k);
        super::forall_alt_vars_telescope_go(
            m,
            &alt_type,
            small(alt_info.num_fields()),
            vec_of(&ys),
            vec_of(&args),
            bools_of(&mask),
            small(&i),
            ty,
            &mut |m, ys, args, mask, ty| {
                k.clone()
                    .into_call(
                        m,
                        vec![
                            larray(&ys).into_obj(),
                            larray(&args).into_obj(),
                            bools(&mask).into_obj(),
                            ty.into_obj(),
                        ],
                    )
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
    }

    /// `forallAltVarsTelescope.isNamedPatternProof type h`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Match.AltTelescopes.0.Lean.Meta.Match.forallAltVarsTelescope.isNamedPatternProof",
        boxed
    )]
    pub fn is_named_pattern_proof(ty: &Expr, h: Expr) -> bool {
        super::is_named_pattern_proof(ty, &h)
    }

    /// `forallAltTelescope.go altType numDiscrEqs k ys eqs args mask i type`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("_private.Lean.Meta.Match.AltTelescopes.0.Lean.Meta.Match.forallAltTelescope.go", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
    pub fn forall_alt_telescope_go(
        m: &mut MetaM<'_>,
        alt_type: Expr,
        num_discr_eqs: Nat,
        k: Obj,
        ys: LArray<Expr>,
        eqs: LArray<Expr>,
        args: LArray<Expr>,
        mask: LArray<lean_types::Boxed<bool>>,
        i: Nat,
        ty: Expr,
    ) -> R<Obj> {
        let k = Closure::from_obj(k);
        super::forall_alt_telescope_go(
            m,
            &alt_type,
            small(&num_discr_eqs),
            vec_of(&ys),
            vec_of(&eqs),
            vec_of(&args),
            bools_of(&mask),
            small(&i),
            ty,
            &mut |m, ys, eqs, args, mask, ty| {
                k.clone()
                    .into_call(
                        m,
                        vec![
                            larray(&ys).into_obj(),
                            larray(&eqs).into_obj(),
                            larray(&args).into_obj(),
                            bools(&mask).into_obj(),
                            ty.into_obj(),
                        ],
                    )
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
    }

    #[lean_obj::lean_export("Lean.Meta.Match.forallAltVarsTelescope", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn forall_alt_vars_telescope(
        m: &mut MetaM<'_>,
        alt_type: Expr,
        alt_info: AltParamInfo,
        k: Obj,
    ) -> R<Obj> {
        let k = Closure::from_obj(k);
        super::forall_alt_vars_telescope(m, &alt_type, &alt_info, &mut |m, ys, args, mask, ty| {
            k.clone()
                .into_call(
                    m,
                    vec![
                        larray(&ys).into_obj(),
                        larray(&args).into_obj(),
                        bools(&mask).into_obj(),
                        ty.into_obj(),
                    ],
                )
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export("Lean.Meta.Match.forallAltTelescope", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn forall_alt_telescope(
        m: &mut MetaM<'_>,
        alt_type: Expr,
        alt_info: AltParamInfo,
        num_discr_eqs: Nat,
        k: Obj,
    ) -> R<Obj> {
        let k = Closure::from_obj(k);
        super::forall_alt_telescope(
            m,
            &alt_type,
            &alt_info,
            small(&num_discr_eqs),
            &mut |m, ys, eqs, args, mask, ty| {
                k.clone()
                    .into_call(
                        m,
                        vec![
                            larray(&ys).into_obj(),
                            larray(&eqs).into_obj(),
                            larray(&args).into_obj(),
                            bools(&mask).into_obj(),
                            ty.into_obj(),
                        ],
                    )
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
    }
}
