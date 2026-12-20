//! Port of Lean v4.37.0's `src/Lean/Elab/PreDefinition/Structural/SmartUnfolding.lean` (Copyright
//! (c) 2021 Microsoft Corporation, Apache 2.0): the `_sunfold` copy of a structurally recursive
//! definition, its `match`es on the recursive argument of a function of its mutual group marked
//! for smart unfolding (`addSmartUnfoldingDefAux`), added by `addSmartUnfoldingDef`.

use super::b_rec_on::{
    get_app, lambda_bounded_telescope, lambda_telescope, mk_app_n, mk_forall_fvars,
    mk_lambda_fvars, throw,
};
use crate::core::rt::message::{MessageData, indent_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::util::NatExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `Option.isSome (e.find? fun e => (smartUnfoldingMatch? e).isSome)`.
fn contains_sunfold_match(e: &Expr) -> bool {
    if crate::meta::whnf::exports::smart_unfolding_match_q(e.clone())
        .get()
        .is_some()
    {
        return true;
    }
    match e.view() {
        ExprView::App { r#fn, arg } => contains_sunfold_match(r#fn) || contains_sunfold_match(arg),
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => contains_sunfold_match(binder_type) || contains_sunfold_match(body),
        ExprView::LetE {
            r#type,
            value,
            body,
            ..
        } => {
            contains_sunfold_match(r#type)
                || contains_sunfold_match(value)
                || contains_sunfold_match(body)
        }
        ExprView::Mdata { expr, .. } => contains_sunfold_match(expr),
        ExprView::Proj { r#struct, .. } => contains_sunfold_match(r#struct),
        _ => false,
    }
}

/// `addSmartUnfoldingDefAux.goForall xs e`: visits both domains and codomain (Lean v4.38).
fn go_forall(
    m: &mut MetaM<'_>,
    rec_fns: &[(Name, Nat)],
    xs: &mut Vec<Expr>,
    e: &Expr,
) -> Res<Expr> {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            let d = slean_leanobj::instantiate::instantiate_rev(
                binder_type,
                &LArray::from_vec(xs.clone()),
            );
            let d2 = visit(m, rec_fns, &d)?;
            let body = body.clone();
            m.with_local_decl(binder_name.clone(), binder_info, d2, |m, x| {
                xs.push(x);
                let res = go_forall(m, rec_fns, xs, &body);
                xs.pop();
                res
            })
        }
        _ => {
            let b = slean_leanobj::instantiate::instantiate_rev(e, &LArray::from_vec(xs.clone()));
            let b2 = visit(m, rec_fns, &b)?;
            mk_forall_fvars(m, xs, b2)
        }
    }
}

/// `addSmartUnfoldingDefAux.visit e`.
fn visit(m: &mut MetaM<'_>, rec_fns: &[(Name, Nat)], e: &Expr) -> Res<Expr> {
    match e.view() {
        ExprView::Lam { .. } => lambda_telescope(m, e.clone(), |m, xs, b| {
            let b = visit(m, rec_fns, &b)?;
            mk_lambda_fvars(m, xs, b)
        }),
        ExprView::ForallE { .. } => go_forall(m, rec_fns, &mut Vec::new(), e),
        ExprView::LetE {
            decl_name: n,
            r#type,
            value,
            body,
            nondep,
        } => {
            let v = visit(m, rec_fns, value)?;
            let (n, t, b) = (n.clone(), r#type.clone(), body.clone());
            // `mapLetDecl n type val (nondep := nondep) k` (`usedLetOnly := true`).
            m.with_let_decl(n, t, v, nondep, 0, |m, x| {
                let b2 = visit(
                    m,
                    rec_fns,
                    &slean_leanobj::instantiate::instantiate1(&b, &x),
                )?;
                crate::meta::binding::exports::mk_let_fvars(
                    m,
                    &LArray::from_vec(vec![x]),
                    b2,
                    true,
                    false,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )
            })
        }
        ExprView::Mdata { data_0: data, expr } => {
            let (d, b) = (data.clone(), expr.clone());
            let b2 = visit(m, rec_fns, &b)?;
            Ok(Expr::mdata(d, b2))
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            let (n, i, s) = (type_name.clone(), idx.clone(), r#struct.clone());
            let s2 = visit(m, rec_fns, &s)?;
            Ok(Expr::proj(n, i, s2))
        }
        ExprView::App { .. } => {
            let e = e.clone();
            let process_app = |m: &mut MetaM<'_>| -> Res<Expr> {
                let (f, args) = get_app(&e);
                let f2 = visit(m, rec_fns, &f)?;
                let mut out = Vec::with_capacity(args.len());
                for a in &args {
                    out.push(visit(m, rec_fns, a)?);
                }
                Ok(mk_app_n(f2, &out))
            };
            let Some(ma) = crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
                m,
                e.clone(),
                false,
            )?
            .get()
            .cloned() else {
                return process_app(m);
            };
            if rec_fns.iter().all(|(fn_name, rec_arg_pos)| {
                !crate::elab::pre_definition::structural::basic::rec_arg_has_loose_bvars_at(
                    fn_name.clone(),
                    rec_arg_pos.clone(),
                    &e,
                )
            }) {
                return process_app(m);
            }
            let alts: Vec<Expr> = ma.alts().iter().cloned().collect();
            let nums: Vec<Nat> =
                crate::meta_match::match_::matcher_app::basic::exports::alt_num_params(ma.clone())
                    .iter()
                    .cloned()
                    .collect();
            let mut alts_new = Vec::with_capacity(alts.len());
            for (alt, num_params) in alts.iter().zip(nums.iter()) {
                let np = num_params.to_usize().unwrap_or(usize::MAX);
                let (alt2, e2) = (alt.clone(), e.clone());
                let a = lambda_bounded_telescope(m, alt.clone(), np, |m, xs, alt_body| {
                    if xs.len() != np {
                        return throw(
                            m,
                            MessageData::compose(
                                MessageData::compose(
                                    MessageData::compose(
                                        of_str("unexpected matcher application alternative"),
                                        indent_expr(&alt2),
                                    ),
                                    of_str("\nat application"),
                                ),
                                indent_expr(&e2),
                            ),
                        );
                    }
                    let alt_body = visit(m, rec_fns, &alt_body)?;
                    let alt_body = if !contains_sunfold_match(&alt_body) {
                        crate::meta::whnf::exports::mark_smart_unfolding_match_alt(alt_body)
                    } else {
                        alt_body
                    };
                    mk_lambda_fvars(m, xs, alt_body)
                })?;
                alts_new.push(a);
            }
            let mut discrs_new = Vec::with_capacity(ma.discrs().len());
            for d in ma.discrs().iter() {
                discrs_new.push(visit(m, rec_fns, d)?);
            }
            let mut rem_new = Vec::with_capacity(ma.remaining().len());
            for r in ma.remaining().iter() {
                rem_new.push(visit(m, rec_fns, r)?);
            }
            // Lean v4.38: compute `smartUnfoldingInputMask` over `discrs` and `remaining`.
            let first_discr_pos = ma.params().len() + 1;
            let arity = first_discr_pos + discrs_new.len() + alts_new.len();
            let mut mask = Nat::small(0);
            for (i, d) in discrs_new.iter().enumerate() {
                if contains_sunfold_match(d) {
                    mask = crate::meta::whnf::nat_set_bit(&mask, first_discr_pos + i);
                }
            }
            for (i, r) in rem_new.iter().enumerate() {
                if contains_sunfold_match(r) {
                    mask = crate::meta::whnf::nat_set_bit(&mask, arity + i);
                }
            }
            let ma2 = ma
                .with_alts(LArray::from_vec(alts_new))
                .with_discrs(LArray::from_vec(discrs_new))
                .with_remaining(LArray::from_vec(rem_new));
            let ex = crate::meta_match::match_::matcher_app::basic::exports::to_expr(ma2);
            Ok(crate::meta::whnf::exports::mark_smart_unfolding_match(
                ex, mask,
            ))
        }
        _ => Ok(e.clone()),
    }
}

/// `addSmartUnfoldingDefAux preDef recFns`: `preDef` renamed to its `_sunfold` name, with the smart
/// unfolding annotations on the `match`es whose discriminants depend on the recursive argument of
/// one of the mutual group's functions `recFns` (each with its recursive argument's position), and
/// default modifiers.
pub fn add_smart_unfolding_def_aux(
    m: &mut MetaM<'_>,
    pre_def: &PreDefinition,
    rec_fns: &[(Name, Nat)],
) -> Res<PreDefinition> {
    let decl_name = pre_def.decl_name().clone();
    let name = crate::meta::whnf::exports::mk_smart_unfolding_name_for(decl_name.clone());
    let value = visit(m, rec_fns, pre_def.value())?;
    let modifiers = crate::lean_globals::lean::elab::decl_modifiers::INST_INHABITED_MODIFIERS
        .get()
        .default()
        .clone();
    Ok(pre_def
        .clone()
        .with_decl_name(name)
        .with_value(value)
        .with_modifiers(modifiers))
}

// ----- C entries (the compiled signatures' argument forms)

/// `recFns`, the pairs `(fnName, recArgPos)` of Lean's `Array (Name × Nat)`.
fn rec_fns_of(rec_fns: &LArray<lean_types::Prod<Name, Nat>>) -> Vec<(Name, Nat)> {
    use lean_types::ProdApi as _;
    rec_fns
        .iter()
        .map(|p| (p.fst().clone(), p.snd().clone()))
        .collect()
}

/// `addSmartUnfoldingDefAux preDef recFns`.
#[lean_obj::lean_export("Lean.Elab.Structural.addSmartUnfoldingDefAux", boxed)]
pub fn entry_add_smart_unfolding_def_aux(
    m: &mut MetaM<'_>,
    pre_def: PreDefinition,
    rec_fns: LArray<lean_types::Prod<Name, Nat>>,
) -> Res<PreDefinition> {
    add_smart_unfolding_def_aux(m, &pre_def, &rec_fns_of(&rec_fns))
}

/// `addSmartUnfoldingDef docCtx preDef recFns` (`TermElabM`): unless `preDef` is a proof, its
/// smart-unfolding definition (`addSmartUnfoldingDefAux`) added by `addNonRec` (`cleanupValue`,
/// no proof abstraction), with the info trees disabled (`withEnableInfoTree false`).
#[lean_obj::lean_export("Lean.Elab.Structural.addSmartUnfoldingDef", boxed)]
pub fn add_smart_unfolding_def(
    m: &mut lean_types::monad::TermM<'_>,
    doc_ctx: lean_types::Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_def: PreDefinition,
    rec_fns: LArray<lean_types::Prod<Name, Nat>>,
) -> Res<()> {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    if crate::meta::infer_type::exports::is_prop(m.inner_mut(), pre_def.r#type().clone())? {
        return Ok(());
    }
    let set_enabled = |m: &mut lean_types::monad::TermM<'_>, flag: bool| {
        m.inner_mut().inner_mut().state().update(|s| {
            let is = s.info_state().clone();
            s.with_info_state(is.with_enabled(flag))
        })
    };
    let saved = m.inner().inner().with_state(|s| s.info_state().enabled());
    set_enabled(m, false);
    let r = (|| -> Res<()> {
        let unfold = add_smart_unfolding_def_aux(m.inner_mut(), &pre_def, &rec_fns_of(&rec_fns))?;
        let all = lean_types::List::from_vec(vec![unfold.decl_name().clone()]);

        crate::elab::pre_definition::basic::add_non_rec(
            m, doc_ctx, unfold, true, all, true, true, false, false,
        )
        .map(drop)
    })();
    set_enabled(m, saved);
    r
}
