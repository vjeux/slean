//! Port of `mkMonoPProd` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Main.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the monotonicity proof of a pair of functions. `partialFixpoint` and its
//! helpers stay compiled.

use crate::elab::pre_definition::structural::b_rec_on::get_app;
use crate::elab::pre_definition::util::{Res, c, throw};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{indent_expr, of_str};
use slean_meta::basic::MetaOps;

crate::name! {
    MONOTONE = "Lean.Order.monotone",
    PPROD_MONOTONE_MK = "Lean.Order.PProd.monotone_mk",
}

/// `mkMonoPProd (hmono₁Type, hmono₁Proof) (hmono₂Type, hmono₂Proof)`: the type and proof of
/// `monotone fun x => ⟨f x, g x⟩`.
pub fn mk_mono_pprod(
    m: &mut MetaM<'_>,
    h1: (&Expr, &Expr),
    h2: (&Expr, &Expr),
) -> Res<(Expr, Expr)> {
    let (t1, p1) = h1;
    let (t2, p2) = h2;
    let Some(a1) = slean_meta::expr_match::safe::app_args(t1, MONOTONE.get(), 5) else {
        return throw(
            m,
            c(of_str("mkMonoPProd: unexpected type of"), indent_expr(p1)),
        );
    };
    let Some(a2) = slean_meta::expr_match::safe::app_args(t2, MONOTONE.get(), 5) else {
        return throw(
            m,
            c(of_str("mkMonoPProd: unexpected type of"), indent_expr(p2)),
        );
    };
    let (inst, inst1, inst2) = (a1[1].clone(), a1[3].clone(), a2[3].clone());
    let args: Vec<lean_types::Option<Expr>> = vec![
        None,
        None,
        None,
        Some(inst1),
        Some(inst2),
        Some(inst),
        None,
        None,
        Some(p1.clone()),
        Some(p2.clone()),
    ]
    .into_iter()
    .map(lean_types::Option::from_option)
    .collect();
    let proof = lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        PPROD_MONOTONE_MK.get().clone(),
        LArray::from_vec(args),
    )?;
    let ty = m.infer_type(proof.clone())?;
    Ok((ty, proof))
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkMonoPProd hmono₁ hmono₂`.
pub fn entry_mk_mono_pprod(
    m: &mut MetaM<'_>,
    h1: lean_types::Prod<Expr, Expr>,
    h2: lean_types::Prod<Expr, Expr>,
) -> Res<lean_types::Prod<Expr, Expr>> {
    let (t, p) = mk_mono_pprod(m, (h1.fst(), h1.snd()), (h2.fst(), h2.snd()))?;
    Ok(lean_types::Prod::new(t, p))
}

/// `replaceRecApps recFnNames fixedParamPerms f e`: calls of the recursive functions replaced by
/// projections of the packed function `f` applied to their varying arguments.
pub fn replace_rec_apps(
    m: &mut MetaM<'_>,
    rec_fn_names: &LArray<Name>,
    fpp: &lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    f: &Expr,
    e: &Expr,
) -> Res<Expr> {
    use lean_containers::Key;
    use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi;
    if rec_fn_names.len() != fpp.perms().len() {
        crate::sym_m::lean_panic(
            "PANIC at _private.Lean.Elab.PreDefinition.PartialFixpoint.Main.0.Lean.Elab.replaceRecApps Lean.Elab.PreDefinition.PartialFixpoint.Main:25:2: assertion violation: recFnNames.size = fixedParamPerms.perms.size\n  ",
        );
        return Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
            .get()
            .default()
            .clone());
    }
    let t = m.infer_type(f.clone())?;
    let n = Nat::from_u64(rec_fn_names.len() as u64);
    let mut pre = |_: &mut MetaM<'_>, e: &Expr| -> Res<slean_meta::transform::Step> {
        let (fn_, args) = get_app(e);
        let idx = match fn_.view() {
            ExprView::Const { decl_name, .. } => {
                rec_fn_names.iter().position(|r| r.key_eq(decl_name))
            }
            _ => None,
        };
        let Some(idx) = idx else {
            return Ok(slean_meta::transform::Step::Continue(None));
        };
        let perm = match fpp.perms().get(idx) {
            Some(p) => p.clone(),
            None => {
                crate::sym_m::lean_panic("Error: index out of bounds");
                LArray::from_vec(Vec::new())
            }
        };
        let varying = lean_calls::lean::elab::pre_definition::fixed_params::pick_varying(
            &perm,
            &LArray::from_vec(args.to_vec()),
        );
        let p = lean_calls::lean::meta::p_prod_n::proj(
            &n,
            &Nat::from_u64(idx as u64),
            t.clone(),
            f.clone(),
        );
        let r = varying.iter().fold(p, |g, a| Expr::app(g, a.clone()));
        Ok(slean_meta::transform::Step::Continue(Some(r)))
    };
    let mut post = slean_meta::transform::meta_done;
    slean_meta::transform::transform(m, e, &mut pre, &mut post, false, false)
}

/// `replaceRecApps recFnNames fixedParamPerms f e`.
pub fn entry_replace_rec_apps(
    m: &mut MetaM<'_>,
    rec_fn_names: LArray<Name>,
    fpp: lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms,
    f: Expr,
    e: Expr,
) -> Res<Expr> {
    replace_rec_apps(m, &rec_fn_names, &fpp, &f, &e)
}
