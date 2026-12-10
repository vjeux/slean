//! Port of `mkMonoPProd` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Main.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the monotonicity proof of a pair of functions. `partialFixpoint` and its
//! helpers stay compiled.

use crate::elab::pre_definition::util::{Res, c, throw};
use lean_obj::LArray;
use lean_types::lean::expr::Expr;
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
