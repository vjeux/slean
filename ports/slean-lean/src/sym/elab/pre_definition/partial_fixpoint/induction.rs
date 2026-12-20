//! Port of `mkAdmAnd`, `mkAdmProj`, `CCPOProdProjs`, `unfoldPredRel`, `numberNames`,
//! `mkIsMeetProof` and `mkOptionAdm` from Lean v4.37.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): building blocks of the fixpoint induction principles. `deriveInduction`,
//! `derivePartialCorrectness` and the reserved-name predicates stay compiled.

use crate::core::rt::message::{indent_expr, of_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{
    get_app, mk_app_n, mk_forall_fvars, mk_lambda_fvars,
};
use crate::sym::elab::pre_definition::util::{Res, c, get_bang, throw};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    ADMISSIBLE_AND = "Lean.Order.admissible_and",
    INST_CCPO_PPROD = "Lean.Order.instCCPOPProd",
    ADM_PPROD_FST = "Lean.Order.admissible_pprod_fst",
    ADM_PPROD_SND = "Lean.Order.admissible_pprod_snd",
    IS_MEET = "Lean.Order.is_meet",
    IS_MEET_PI = "Lean.Order.is_meet_pi",
    IS_MEET_PPROD = "Lean.Order.is_meet_pprod",
    IS_MEET_OR = "Lean.Order.ReverseImplicationOrder.is_meet_or",
    IS_MEET_AND = "Lean.Order.ImplicationOrder.is_meet_and",
    OPT_ADM_EQ_SOME = "Lean.Order.Option.admissible_eq_some",
    ADM_PI = "Lean.Order.admissible_pi",
    ADM_PI_APPLY = "Lean.Order.admissible_pi_apply",
}

/// `mkAppOptM n args` (`none` as `None`).
fn app_opt(m: &mut MetaM<'_>, n: &Name, args: Vec<Option<Expr>>) -> Res<Expr> {
    let args: Vec<lean_types::Option<Expr>> = args
        .into_iter()
        .map(lean_types::Option::from_option)
        .collect();
    crate::meta::app_builder::exports::mk_app_opt_m(m, n.clone(), LArray::from_vec(args))
}

/// `mkAdmAnd α instα adm₁ adm₂`.
pub fn mk_adm_and(
    m: &mut MetaM<'_>,
    alpha: &Expr,
    inst: &Expr,
    adm1: &Expr,
    adm2: &Expr,
) -> Res<Expr> {
    app_opt(
        m,
        ADMISSIBLE_AND.get(),
        vec![
            Some(alpha.clone()),
            Some(inst.clone()),
            None,
            None,
            Some(adm1.clone()),
            Some(adm2.clone()),
        ],
    )
}

/// `mkAdmProj packedInst i e`: the admissibility proof `e` of the `i`-th component lifted to the
/// packed (`PProd`) order.
pub fn mk_adm_proj(m: &mut MetaM<'_>, packed_inst: &Expr, n: &Nat, i: &Nat, e: &Expr) -> Res<Expr> {
    if n.to_u64().unwrap_or(u64::MAX) <= 1 {
        if !i.is_zero() {
            crate::sym::sym_m::lean_panic(
                "PANIC at _private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkAdmProj Lean.Elab.PreDefinition.PartialFixpoint.Induction:31:4: assertion violation: i == 0\n    ",
            );
        }
        return Ok(e.clone());
    }
    let found =
        crate::meta::whnf::exports::whnf_until(m, packed_inst.clone(), INST_CCPO_PPROD.get())?;
    let Some(inst) = found.get().cloned() else {
        return throw(
            m,
            c(
                of_str("mkAdmProj: unexpected instance "),
                of_expr(packed_inst),
            ),
        );
    };
    let Some(a) = crate::meta::expr_match::safe::app_args(&inst, INST_CCPO_PPROD.get(), 4) else {
        return throw(
            m,
            c(of_str("mkAdmProj: unexpected instance "), of_expr(&inst)),
        );
    };
    let (alpha, beta, inst_a, inst_b) = (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
    if i.is_zero() {
        return app_opt(
            m,
            ADM_PPROD_FST.get(),
            vec![
                Some(alpha),
                Some(beta),
                Some(inst_a),
                Some(inst_b),
                None,
                Some(e.clone()),
            ],
        );
    }
    let n1 = Nat::from_u64(n.to_u64().unwrap_or(u64::MAX).saturating_sub(1));
    let i1 = Nat::from_u64(i.to_u64().unwrap_or(u64::MAX).saturating_sub(1));
    let e2 = mk_adm_proj(m, &inst_b, &n1, &i1, e)?;
    app_opt(
        m,
        ADM_PPROD_SND.get(),
        vec![
            Some(alpha),
            Some(beta),
            Some(inst_a),
            Some(inst_b),
            None,
            Some(e2),
        ],
    )
}

/// `CCPOProdProjs n inst`: the component instances of a packed `CCPO` instance.
pub fn ccpo_prod_projs(n: &Nat, inst: &Expr) -> LArray<Expr> {
    let n = n
        .to_u64()
        .map_or(usize::MAX, |v| usize::try_from(v).unwrap_or(usize::MAX));
    let mut insts = vec![inst.clone()];
    while insts.len() < n {
        let last = insts.last().cloned().expect("non-empty");
        let Some(a) = crate::meta::expr_match::safe::app_args(&last, INST_CCPO_PPROD.get(), 4)
        else {
            let s = slean_leanobj::print::dbg_to_string(&last)
                .as_str()
                .to_string();
            crate::sym::sym_m::lean_panic(&format!(
                "PANIC at _private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.CCPOProdProjs Lean.Elab.PreDefinition.PartialFixpoint.Induction:41:8: isOptionFixpoint: unexpected CCPO instance {s}"
            ));
            return LArray::from_vec(Vec::new());
        };
        insts.pop();
        insts.push(a[2].clone());
        insts.push(a[3].clone());
    }
    LArray::from_vec(insts)
}

/// `unfoldPredRel predType lhs rhs fixpointType reducePremise`: the order on predicates of a
/// lattice-theoretic fixpoint as quantified implications.
pub fn unfold_pred_rel(
    m: &mut MetaM<'_>,
    pred_type: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    fixpoint_type: u8,
    reduce_premise: bool,
) -> Res<Expr> {
    // `guard <| isLatticeTheoretic fixpointType` (`failure` in `MetaM` throws "failed").
    if fixpoint_type == 0 {
        return throw(m, of_str("failed"));
    }
    m.forall_telescope_reducing(pred_type.clone(), false, false, |m, ts, _| {
        let mut l = mk_app_n(lhs.clone(), ts);
        let r = mk_app_n(rhs.clone(), ts);
        if reduce_premise {
            l = m.whnf(l)?;
        }
        match fixpoint_type {
            2 => {
                let a = crate::env::core_m_ops::mk_arrow(m.inner_mut(), l, r)?;
                mk_forall_fvars(m, ts, a)
            }
            1 => {
                let a = crate::env::core_m_ops::mk_arrow(m.inner_mut(), r, l)?;
                mk_forall_fvars(m, ts, a)
            }
            _ => throw(
                m,
                of_str("Cannot apply lattice induction to a non-lattice fixpoint"),
            ),
        }
    })
}

/// `numberNames n base`: `base`, or `base_1` … `base_n`.
pub fn number_names(n: &Nat, base: &str) -> LArray<Name> {
    let k = n.to_u64().unwrap_or(0) as usize;
    let one = k == 1;
    LArray::from_vec(
        (0..k)
            .map(|i| {
                if one {
                    Name::str(Name::anonymous(), lean_obj::LString::new(base))
                } else {
                    Name::str(
                        Name::anonymous(),
                        lean_obj::LString::new(&format!("{base}_{}", i + 1)),
                    )
                }
            })
            .collect(),
    )
}

/// `mkIsMeetProof predTypes predVars wComponents fInsts fixpointTypes`: `is_meet x y w` in the
/// packed lattice, from the components' meet characterizations.
pub fn mk_is_meet_proof(
    m: &mut MetaM<'_>,
    pred_types: &[Expr],
    pred_vars: &[Expr],
    w_components: &[Expr],
    f_insts: &[Expr],
    fixpoint_types: &[u8],
) -> Res<Expr> {
    let not_meet = |m: &mut MetaM<'_>, ty: &Expr| -> Res<Expr> {
        throw(
            m,
            c(
                of_str("mkIsMeetProof: unexpected proof type"),
                indent_expr(ty),
            ),
        )
    };
    let mut component_proofs: Vec<Expr> = Vec::with_capacity(pred_types.len());
    for (i, pred_type) in pred_types.iter().enumerate() {
        let coind = match fixpoint_types.get(i) {
            Some(t) => *t == 1,
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                false
            }
        };
        let pv = get_bang(pred_vars, i);
        let fi = get_bang(f_insts, i);
        let p = m.forall_telescope_reducing(pred_type.clone(), false, false, |m, ts, _| {
            let leaf = if coind {
                IS_MEET_OR.get()
            } else {
                IS_MEET_AND.get()
            };
            let ts_arr = LArray::from_vec(ts.to_vec());
            let mut proof = Expr::app(
                Expr::app(
                    Expr::r#const(leaf.clone(), lean_types::List::nil()),
                    mk_app_n(pv.clone(), ts),
                ),
                crate::data::vocab::expr2::beta(fi.clone(), ts_arr),
            );
            for t in ts.iter().rev() {
                let ty = m.infer_type(proof.clone())?;
                let Some(a) = crate::meta::expr_match::safe::app_args(&ty, IS_MEET.get(), 5) else {
                    return not_meet(m, &ty);
                };
                let tt = m.infer_type(t.clone())?;
                let one = std::slice::from_ref(t);
                let sigma = mk_lambda_fvars(m, one, a[0].clone())?;
                let inst = mk_lambda_fvars(m, one, a[1].clone())?;
                let aa = mk_lambda_fvars(m, one, a[2].clone())?;
                let bb = mk_lambda_fvars(m, one, a[3].clone())?;
                let ww = mk_lambda_fvars(m, one, a[4].clone())?;
                let pf = mk_lambda_fvars(m, one, proof.clone())?;
                proof = app_opt(
                    m,
                    IS_MEET_PI.get(),
                    vec![
                        Some(tt),
                        Some(sigma),
                        Some(inst),
                        Some(aa),
                        Some(bb),
                        Some(ww),
                        Some(pf),
                    ],
                )?;
            }
            Ok(proof)
        })?;
        component_proofs.push(p);
    }
    let mut proof = match component_proofs.last() {
        Some(p) => p.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            crate::sym::elab::pre_definition::util::expr_default()
        }
    };
    let n = pred_types.len();
    for j in (0..n.saturating_sub(1)).rev() {
        let ty2 = m.infer_type(proof.clone())?;
        let Some(a2) = crate::meta::expr_match::safe::app_args(&ty2, IS_MEET.get(), 5) else {
            return not_meet(m, &ty2);
        };
        let cj = get_bang(&component_proofs, j);
        let ty1 = m.infer_type(cj.clone())?;
        let Some(a1) = crate::meta::expr_match::safe::app_args(&ty1, IS_MEET.get(), 5) else {
            return not_meet(m, &ty1);
        };
        let tail =
            |xs: &[Expr]| LArray::from_vec(xs.get(j..).map(|s| s.to_vec()).unwrap_or_default());
        let sub_x = crate::meta::prod_n::exports::mk(
            m,
            lean_types::lean::level::Level::zero(),
            tail(pred_vars),
        )?;
        let sub_y = crate::meta::prod_n::exports::mk(
            m,
            lean_types::lean::level::Level::zero(),
            tail(f_insts),
        )?;
        let sub_w = crate::meta::prod_n::exports::mk(
            m,
            lean_types::lean::level::Level::zero(),
            tail(w_components),
        )?;
        proof = app_opt(
            m,
            IS_MEET_PPROD.get(),
            vec![
                Some(a1[0].clone()),
                Some(a2[0].clone()),
                Some(a1[1].clone()),
                Some(a2[1].clone()),
                Some(sub_x),
                Some(sub_y),
                Some(sub_w),
                Some(cj),
                Some(proof),
            ],
        )?;
    }
    Ok(proof)
}

/// `mkOptionAdm motive`: `admissible (fun f => ∀ x y r, f x y = r → motive x y r)`.
pub fn mk_option_adm(m: &mut MetaM<'_>, motive: &Expr) -> Res<Expr> {
    let ty = m.infer_type(motive.clone())?;
    m.forall_telescope(ty, false, |m, ysr, _| {
        let p = mk_app_n(motive.clone(), ysr);
        let (ys, r) = match ysr.split_last() {
            Some((r, ys)) => (ys.to_vec(), r.clone()),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                (
                    Vec::new(),
                    crate::sym::elab::pre_definition::util::expr_default(),
                )
            }
        };
        let mut inst = crate::meta::app_builder::exports::mk_app_m(
            m,
            OPT_ADM_EQ_SOME.get().clone(),
            LArray::from_vec(vec![p, r.clone()]),
        )?;
        inst = mk_lambda_fvars(m, std::slice::from_ref(&r), inst)?;
        inst = app_opt(m, ADM_PI.get(), vec![None, None, None, None, Some(inst)])?;
        for y in ys.iter().rev() {
            inst = mk_lambda_fvars(m, std::slice::from_ref(y), inst)?;
            inst = app_opt(
                m,
                ADM_PI_APPLY.get(),
                vec![None, None, None, None, Some(inst)],
            )?;
        }
        Ok(inst)
    })
}

#[allow(dead_code)]
fn _unused(e: &Expr) -> bool {
    let _ = get_app(e);
    matches!(e.view(), ExprView::Lam { .. })
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkAdmAnd α instα adm₁ adm₂`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkAdmAnd",
    boxed
)]
pub fn entry_mk_adm_and(
    m: &mut MetaM<'_>,
    alpha: Expr,
    inst: Expr,
    adm1: Expr,
    adm2: Expr,
) -> Res<Expr> {
    mk_adm_and(m, &alpha, &inst, &adm1, &adm2)
}

/// `mkAdmProj packedInst n i e` (v4.38 adds `n : Nat`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkAdmProj",
    boxed
)]
pub fn entry_mk_adm_proj(
    m: &mut MetaM<'_>,
    packed_inst: Expr,
    n: &Nat,
    i: &Nat,
    e: Expr,
) -> Res<Expr> {
    mk_adm_proj(m, &packed_inst, n, i, &e)
}

/// `CCPOProdProjs n inst`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.CCPOProdProjs",
    boxed
)]
pub fn entry_ccpo_prod_projs(n: &Nat, inst: Expr) -> LArray<Expr> {
    ccpo_prod_projs(n, &inst)
}

/// `unfoldPredRel predType lhs rhs fixpointType reducePremise`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.unfoldPredRel", boxed, repr(x3 = u8))]
pub fn entry_unfold_pred_rel(
    m: &mut MetaM<'_>,
    pred_type: Expr,
    lhs: Expr,
    rhs: Expr,
    fixpoint_type: lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType,
    reduce_premise: bool,
) -> Res<Expr> {
    unfold_pred_rel(
        m,
        &pred_type,
        &lhs,
        &rhs,
        fixpoint_type as u8,
        reduce_premise,
    )
}

/// `numberNames n base`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.numberNames"
)]
pub fn entry_number_names(n: Nat, base: lean_obj::LString) -> LArray<Name> {
    number_names(&n, base.as_str())
}

/// `mkIsMeetProof predTypes predVars wComponents fInsts fixpointTypes`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkIsMeetProof",
    boxed
)]
pub fn entry_mk_is_meet_proof(
    m: &mut MetaM<'_>,
    pred_types: LArray<Expr>,
    pred_vars: LArray<Expr>,
    w_components: LArray<Expr>,
    f_insts: LArray<Expr>,
    fixpoint_types: LArray<
        lean_types::Boxed<
            lean_types::lean::elab::pre_definition::termination_hint::PartialFixpointType,
        >,
    >,
) -> Res<Expr> {
    let v = |a: &LArray<Expr>| -> Vec<Expr> { a.iter().cloned().collect() };
    let fts: Vec<u8> = fixpoint_types.iter().map(|t| t.get() as u8).collect();
    mk_is_meet_proof(
        m,
        &v(&pred_types),
        &v(&pred_vars),
        &v(&w_components),
        &v(&f_insts),
        &fts,
    )
}

/// `mkOptionAdm motive`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkOptionAdm",
    boxed
)]
pub fn entry_mk_option_adm(m: &mut MetaM<'_>, motive: Expr) -> Res<Expr> {
    mk_option_adm(m, &motive)
}

crate::name! {
    FIXPOINT_INDUCT = "fixpoint_induct",
    INDUCT = "induct",
    COINDUCT = "coinduct",
    STRONG_INDUCT = "strong_induct",
    STRONG_COINDUCT = "strong_coinduct",
    MUTUAL_FIXPOINT_INDUCT = "mutual_fixpoint_induct",
    MUTUAL_INDUCT = "mutual_induct",
    STRONG_MUTUAL_INDUCT = "strong_mutual_induct",
}

/// `getInductionPrinciplePostfix name isMutual strong`: the suffix of the induction principle.
pub fn get_induction_principle_postfix(
    m: &mut MetaM<'_>,
    name: &Name,
    is_mutual: bool,
    strong: bool,
) -> Res<Name> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use slean_rt::containers::Key;
    let env = m.inner().env();
    let Some(info) =
        crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env, name)
    else {
        return throw(
            m,
            c(
                crate::core::rt::message::of_name(name),
                of_str(
                    " is not defined by partial_fixpoint, inductive_fixpoint, nor coinductive_fixpoint",
                ),
            ),
        );
    };
    let idx = info
        .decl_names()
        .iter()
        .position(|n| n.key_eq(name))
        .unwrap_or(info.decl_names().len());
    let Some(ty) = info.fixpoint_type().get(idx).map(|b| b.get() as u8) else {
        return throw(
            m,
            c(
                of_str("Cannot get fixpoint type for "),
                crate::core::rt::message::of_name(name),
            ),
        );
    };
    // `PartialFixpointType`: 0 = partialFixpoint, 1 = coinductiveFixpoint, 2 = inductiveFixpoint.
    let n = match (ty, is_mutual, strong) {
        (0, _, true) => {
            return throw(
                m,
                of_str(
                    "There is no strong induction principle for functions defined by partial_fixpoint",
                ),
            );
        }
        (0, false, false) => FIXPOINT_INDUCT.get(),
        (2, false, false) => INDUCT.get(),
        (1, false, false) => COINDUCT.get(),
        (2, false, true) => STRONG_INDUCT.get(),
        (1, false, true) => STRONG_COINDUCT.get(),
        (0, true, false) => MUTUAL_FIXPOINT_INDUCT.get(),
        (_, true, false) => MUTUAL_INDUCT.get(),
        (_, true, true) => STRONG_MUTUAL_INDUCT.get(),
        _ => unreachable!("PartialFixpointType has three constructors"),
    };
    Ok(n.clone())
}

/// `getInductionPrinciplePostfix name isMutual strong`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.getInductionPrinciplePostfix",
    boxed
)]
pub fn entry_get_induction_principle_postfix(
    m: &mut MetaM<'_>,
    name: Name,
    is_mutual: bool,
    strong: bool,
) -> Res<Name> {
    get_induction_principle_postfix(m, &name, is_mutual, strong)
}

/// `eqnInfo.fixpointType[idx]!` (`PartialFixpointType`: 0 = partial, 1 = coinductive, 2 = inductive).
fn fixpoint_type_at(
    info: &lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
    idx: usize,
) -> u8 {
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    match info.fixpoint_type().get(idx) {
        Some(b) => b.get() as u8,
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            0
        }
    }
}

/// `eqnInfo.declNames[0]!`.
fn first_decl_name(
    info: &lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
) -> Name {
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    match info.decl_names().get(0) {
        Some(n) => n.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    }
}

/// `isInductName env name`: a reserved name of a (co)induction principle of a fixpoint.
pub fn is_induct_name(env: &lean_types::lean::environment::LeanEnvironment, name: &Name) -> bool {
    use lean_types::init::prelude::NameView;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use slean_rt::containers::Key;
    let NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    let find =
        || crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env.clone(), p);
    let idx_of =
        |info: &lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo| {
            info.decl_names()
                .iter()
                .position(|n| n.key_eq(p))
                .unwrap_or(info.decl_names().len())
        };
    let all =
        |info: &lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
         f: &dyn Fn(u8) -> bool| { info.fixpoint_type().iter().all(|b| f(b.get() as u8)) };
    match s.as_str() {
        "fixpoint_induct" => find().is_some_and(|i| all(&i, &|t| t == 0)),
        "coinduct" | "strong_coinduct" => {
            find().is_some_and(|i| fixpoint_type_at(&i, idx_of(&i)) == 1)
        }
        "induct" | "strong_induct" => find().is_some_and(|i| fixpoint_type_at(&i, idx_of(&i)) == 2),
        "mutual_induct" | "strong_mutual_induct" => find().is_some_and(|i| {
            first_decl_name(&i).key_eq(p)
                && i.decl_names().len() > 1
                && all(&i, &|t| t == 1 || t == 2)
        }),
        "mutual_fixpoint_induct" => find().is_some_and(|i| {
            first_decl_name(&i).key_eq(p) && i.decl_names().len() > 1 && all(&i, &|t| t == 0)
        }),
        _ => false,
    }
}

/// `isInductName env name`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.isInductName",
    boxed
)]
pub fn entry_is_induct_name(
    env: lean_types::lean::environment::LeanEnvironment,
    name: Name,
) -> bool {
    is_induct_name(&env, &name)
}

crate::name! {
    LEAN_ORDER_FIX = "Lean.Order.fix",
    INST_CCPO_PI = "Lean.Order.instCCPOPi",
    INST_CCPO_OPTION = "Lean.Order.instCCPOOption",
}

const IS_OPTION_FIXPOINT: &str = "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.isOptionFixpoint";

/// `isOptionFixpoint env name`: `name` is the first of its group, defined by `partial_fixpoint`
/// with `Option`'s `CCPO` instance for every function.
pub fn is_option_fixpoint(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: &Name,
) -> bool {
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use slean_rt::containers::Key;
    let Some(info) =
        crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env.clone(), name)
    else {
        return false;
    };
    if !name.key_eq(&first_decl_name(&info)) {
        return false;
    }
    let Some(defn) =
        crate::env::environment::find_q(env.clone(), info.decl_name_non_rec().clone(), false)
            .get()
            .cloned()
    else {
        return false;
    };
    if !crate::data::vocab::declaration::has_value(&defn, false) {
        crate::sym::sym_m::lean_panic(&format!(
            "PANIC at {IS_OPTION_FIXPOINT} Lean.Elab.PreDefinition.PartialFixpoint.Induction:430:2: assertion violation: defnInfo.hasValue\n  "
        ));
        return false;
    }
    let mut value = crate::data::vocab::declaration::value_bang(&defn, false);
    while let ExprView::Lam { body, .. } = value.view() {
        let b = body.clone();
        value = b;
    }
    let (h, xs) = crate::sym::expr_match::safe::spine(&value);
    let Some(a) =
        crate::sym::expr_match::safe::app_of(&h, &xs, LEAN_ORDER_FIX.get(), 4).map(|a| a.to_vec())
    else {
        let s = slean_leanobj::print::dbg_to_string(&value);
        crate::sym::sym_m::lean_panic(&format!(
            "PANIC at {IS_OPTION_FIXPOINT} Lean.Elab.PreDefinition.PartialFixpoint.Induction:433:48: isOptionFixpoint: unexpected value {}",
            s.as_str()
        ));
        return false;
    };
    let insts = ccpo_prod_projs(&Nat::from_u64(info.decl_names().len() as u64), &a[1]);
    for inst in insts.iter() {
        let mut inst = inst.clone();
        while crate::data::vocab::expr::is_app_of_arity(&inst, INST_CCPO_PI.get(), Nat::small(3)) {
            let arg = crate::data::vocab::expr::app_arg_bang(&inst);
            let ExprView::Lam { body, .. } = arg.view() else {
                return false;
            };
            let b = body.clone();
            inst = b;
        }
        if !crate::data::vocab::expr::is_app_of_arity(&inst, INST_CCPO_OPTION.get(), Nat::small(1))
        {
            return false;
        }
    }
    true
}

/// `isPartialCorrectnessName env name`: a reserved name of a partial-correctness theorem.
pub fn is_partial_correctness_name(
    env: &lean_types::lean::environment::LeanEnvironment,
    name: &Name,
) -> bool {
    use lean_types::init::prelude::NameView;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use slean_rt::containers::Key;
    let NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    match s.as_str() {
        "partial_correctness" => is_option_fixpoint(env, p),
        "mutual_partial_correctness" => {
            match crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(
                env.clone(),
                p,
            ) {
                Some(info) => {
                    first_decl_name(&info).key_eq(p)
                        && is_option_fixpoint(env, p)
                        && info.decl_names().len() > 1
                }
                None => false,
            }
        }
        _ => false,
    }
}

/// `isOptionFixpoint env name`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.isOptionFixpoint",
    boxed
)]
pub fn entry_is_option_fixpoint(
    env: lean_types::lean::environment::LeanEnvironment,
    name: Name,
) -> bool {
    is_option_fixpoint(&env, &name)
}

/// `isPartialCorrectnessName env name`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.isPartialCorrectnessName",
    boxed
)]
pub fn entry_is_partial_correctness_name(
    env: lean_types::lean::environment::LeanEnvironment,
    name: Name,
) -> bool {
    is_partial_correctness_name(&env, &name)
}

crate::name! {
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TRACE_PF_INDUCTION = "Elab.definition.partialFixpoint.induction",
}

/// `getConstInfoDefn declName` in `MetaM`.
fn get_const_info_defn(
    m: &mut MetaM<'_>,
    n: &Name,
) -> Res<lean_types::lean::declaration::ConstantInfo> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::ConstantInfoView;
    let env = m.inner().env();
    match crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned()
    {
        Some(info) if matches!(info.view(), ConstantInfoView::DefnInfo { .. }) => Ok(info),
        _ => throw(
            m,
            c(
                c(
                    of_str("`"),
                    crate::data::vocab::message_format::of_const_name_port(n.clone(), false),
                ),
                of_str("` is not a definition"),
            ),
        ),
    }
}

/// `unfoldPredRelMutual eqnInfo body reduceConclusion`: the order `body` between tuples of
/// predicates, unfolded component by component.
pub fn unfold_pred_rel_mutual(
    m: &mut MetaM<'_>,
    info: &lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
    body: &Expr,
    reduce_conclusion: bool,
) -> Res<LArray<Expr>> {
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    let (h, xs) = crate::sym::expr_match::safe::spine(body);
    let Some(a) = crate::sym::expr_match::safe::app_of(&h, &xs, PARTIAL_ORDER_REL.get(), 4)
        .map(|a| a.to_vec())
    else {
        return throw(
            m,
            c(
                of_expr(body),
                of_str(" is not an application of partial order"),
            ),
        );
    };
    let (alpha, lhs, rhs) = (a[0].clone(), a[2].clone(), a[3].clone());
    let names: Vec<Name> = info.decl_names().iter().cloned().collect();
    for n in &names {
        get_const_info_defn(m, n)?;
    }
    let n = Nat::from_u64(names.len() as u64);
    let pred_types = crate::meta::prod_n::exports::unpack(m, alpha, n.clone())?;
    let pt = pred_types.clone();
    crate::core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
        c(
            of_str("predTypes: "),
            crate::core::rt::message::of_array_expr(&pt),
        )
    })?;
    let mut out = Vec::with_capacity(names.len());
    for i in 0..names.len() {
        let ni = Nat::from_u64(i as u64);
        let l = crate::meta::prod_n::exports::proj_m(m, &n, &ni, lhs.clone())?;
        let l = crate::meta::prod_n::exports::reduce_projs(m, l)?;
        let r = crate::meta::prod_n::exports::proj_m(m, &n, &ni, rhs.clone())?;
        let pred_type = match pred_types.get(i) {
            Some(t) => t.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                crate::lean_globals::lean::expr::INST_INHABITED_EXPR
                    .get()
                    .default()
                    .clone()
            }
        };
        let ft = fixpoint_type_at(info, i);
        out.push(unfold_pred_rel(
            m,
            &pred_type,
            &l,
            &r,
            ft,
            reduce_conclusion,
        )?);
    }
    Ok(LArray::from_vec(out))
}

/// `unfoldPredRelMutual eqnInfo body reduceConclusion`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.unfoldPredRelMutual",
    boxed
)]
pub fn entry_unfold_pred_rel_mutual(
    m: &mut MetaM<'_>,
    info: lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
    body: Expr,
    reduce_conclusion: bool,
) -> Res<LArray<Expr>> {
    unfold_pred_rel_mutual(m, &info, &body, reduce_conclusion)
}

// ------------------------------------------------------------------ partial correctness

crate::name! {
    PARTIAL_CORRECTNESS = "partial_correctness",
    MUTUAL_PARTIAL_CORRECTNESS = "mutual_partial_correctness",
    R_NAME = "r",
    F_NAME = "f",
    OPTION = "Option",
    OPTION_SOME = "Option.some",
}

/// `maskArray mask xs`: the `xs` whose `mask` entry is `true` (the two zipped to the shorter).
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.maskArray", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed, types(x2 = "lean_obj::LArray<lean_obj::Obj>"))]
pub fn mask_array<T: lean_obj::Value + Clone>(
    mask: &LArray<lean_types::Boxed<bool>>,
    xs: LArray<T>,
) -> LArray<T> {
    use lean_types::BoxedApi;
    let kept: Vec<T> = mask
        .iter()
        .zip(xs.iter())
        .filter(|(b, _)| b.get())
        .map(|(_, x)| x.clone())
        .collect();
    LArray::from_vec(kept)
}

/// `derivePartialCorrectness name isConclusionMutual`: from the fixpoint induction principle,
/// the theorem that an `Option`-valued function's results satisfy the motives
/// (`name.partial_correctness`, `name.mutual_partial_correctness` for the conclusion over the
/// clique), realized.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.derivePartialCorrectness",
    boxed
)]
pub fn derive_partial_correctness(
    m: &mut MetaM<'_>,
    name: Name,
    is_conclusion_mutual: bool,
) -> Res<()> {
    use lean_obj::Value;
    let suffix = if is_conclusion_mutual {
        MUTUAL_PARTIAL_CORRECTNESS.get()
    } else {
        PARTIAL_CORRECTNESS.get()
    };
    let induct_name =
        slean_init::core_data::init::prelude::name_append(name.clone(), suffix.clone());
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        name.clone().into_obj(),
        lean_obj::Obj::boxed(is_conclusion_mutual as usize),
        induct_name.clone().into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let name = Name::cast_ref(&caps[0]).clone();
            let mutual = caps[1].unbox() == Some(1);
            let induct_name = Name::cast_ref(&caps[2]).clone();
            derive_partial_correctness_act(m, &name, mutual, &induct_name)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|e| e.into_obj())
        },
    );
    crate::meta::realize::exports::realize_const(m, name, induct_name, act.into_obj())?;
    Ok(())
}

/// `derivePartialCorrectness`'s realization.
fn derive_partial_correctness_act(
    m: &mut MetaM<'_>,
    name: &Name,
    is_conclusion_mutual: bool,
    induct_name: &Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    let suffix = if is_conclusion_mutual {
        MUTUAL_FIXPOINT_INDUCT.get()
    } else {
        FIXPOINT_INDUCT.get()
    };
    let fixpoint_induct_thm =
        slean_init::core_data::init::prelude::name_append(name.clone(), suffix.clone());
    let env = m.inner().env();
    if !crate::env::environment::contains(env, fixpoint_induct_thm.clone(), true) {
        call_derive_induction(m, name.clone(), is_conclusion_mutual, false)?;
    }
    let msg = of_str("Cannot derive partial correctness theorem (please report this issue)");
    match derive_partial_correctness_body(m, name, induct_name, &fixpoint_induct_thm) {
        Ok(()) => Ok(()),
        Err(ex) => Err(crate::sym::elab::pre_definition::util::prepend_error(
            ex, msg,
        )),
    }
}

fn derive_partial_correctness_body(
    m: &mut MetaM<'_>,
    name: &Name,
    induct_name: &Name,
    fixpoint_induct_thm: &Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_obj::Value;
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::declaration::{ConstantValApi, Declaration, TheoremVal, TheoremValApi};
    use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use lean_types::lean::util::collect_level_params::StateApi;
    let env = m.inner().env();
    let Some(eqn_info) =
        crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env, name)
    else {
        return throw(
            m,
            c(
                crate::data::vocab::message::message_of_name(name.clone()),
                of_str(" is not defined by partial_fixpoint"),
            ),
        );
    };
    let mut infos = Vec::new();
    for n in eqn_info.decl_names().iter() {
        let info = get_const_info_defn(m, n)?;
        infos.push(crate::data::vocab::declaration::to_constant_val(&info));
    }
    let perms: Vec<LArray<lean_types::Option<Nat>>> = eqn_info
        .fixed_param_perms()
        .perms()
        .iter()
        .cloned()
        .collect();
    let perm = |i: usize| -> LArray<lean_types::Option<Nat>> {
        match perms.get(i) {
            Some(p) => p.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                LArray::new()
            }
        }
    };
    let info0 = match infos.first() {
        Some(i) => i.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            crate::lean_globals::lean::declaration::INST_INHABITED_CONSTANT_VAL
                .get()
                .default()
                .clone()
        }
    };
    let n_infos = infos.len();
    // `fixedParamPerm0.forallTelescope infos[0]!.type fun xs => …`, the telescope's context first
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        Vec::new(),
        1,
        |mm, _caps, args| {
            let xs = args.into_iter().next().expect("the fixed arguments");
            Ok(lean_types::Prod::new(mm.ctx().clone(), LArray::<Expr>::from_obj(xs)).into_obj())
        },
    );
    let r = crate::meta::fixed_params::perm_forall_telescope_impl_as::<lean_obj::Obj>(
        m,
        perm(0),
        info0.r#type().clone(),
        k.into_obj(),
    )?;
    let p = lean_types::Prod::<lean_types::lean::meta::basic::Context, LArray<Expr>>::from_obj(r);
    let (ctx, xs) = (p.fst().clone(), p.snd().clone());
    let e2 = m.with_meta_ctx(&ctx, |m| {
        let mut types = Vec::with_capacity(n_infos);
        for (i, info) in infos.iter().enumerate() {
            types.push(crate::meta::fixed_params::perm_instantiate_forall(
                m,
                perm(i),
                info.r#type().clone(),
                xs.clone(),
            )?);
        }
        let mut motive_types = Vec::with_capacity(types.len());
        for ty in types.iter() {
            let mt = m.forall_telescope_reducing(ty.clone(), false, false, |m, ys, body| {
                let body = m.whnf(body)?;
                let (h, args) = crate::sym::expr_match::safe::spine(&body);
                let Some(a) = crate::sym::expr_match::safe::app_of(&h, &args, OPTION.get(), 1) else {
                    return throw(
                        m,
                        c(of_str("Expected `Option`, got:"), indent_expr(&body)),
                    );
                };
                let gamma = a[0].clone();
                let r_name =
                    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), R_NAME.get().clone())?;
                m.with_local_decl(r_name, lean_types::lean::expr::BinderInfo::Default, gamma, |m, r| {
                    let mut ysr: Vec<Expr> = ys.to_vec();
                    ysr.push(r);
                    mk_forall_fvars(m, &ysr, Expr::sort(lean_types::lean::level::Level::zero()))
                })
            })?;
            motive_types.push(mt);
        }
        let decls: Vec<(Name, Expr)> = motive_types
            .iter()
            .enumerate()
            .map(|(i, mt)| {
                let n = if n_infos == 1 {
                    "motive".to_string()
                } else {
                    format!("motive_{}", i + 1)
                };
                (slean_init::core_data::init::prelude::name_mk_simple(lean_obj::LString::new(&n)), mt.clone())
            })
            .collect();
        with_local_decls_d(m, &decls, 0, Vec::new(), &mut |m, motives| {
            let mut motives2 = Vec::with_capacity(motives.len());
            for (i, motive) in motives.iter().enumerate() {
                let f_name =
                    crate::env::core_m_ops::mk_fresh_user_name(m.inner_mut(), F_NAME.get().clone())?;
                let ty_i = types.get(i).cloned().unwrap_or_else(|| {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    Expr::sort(lean_types::lean::level::Level::zero())
                });
                let mv = m.with_local_decl(f_name, lean_types::lean::expr::BinderInfo::Default, ty_i, |m, f| {
                    let mt = m.infer_type(motive.clone())?;
                    m.forall_telescope(mt, false, |m, ysr, _| {
                        let (ys, r) = match ysr.split_last() {
                            Some((r, ys)) => (ys.to_vec(), r.clone()),
                            None => {
                                crate::sym::sym_m::lean_panic("PANIC at Array.back! Init.GetElem:0:0: index out of bounds");
                                (Vec::new(), Expr::sort(lean_types::lean::level::Level::zero()))
                            }
                        };
                        let some_r = crate::meta::app_builder::exports::mk_app_m(
                            m,
                            OPTION_SOME.get().clone(),
                            LArray::from_vec(vec![r]),
                        )?;
                        let heq = crate::meta::app_builder::exports::mk_eq(m, mk_app_n(f.clone(), &ys), some_r)?;
                        let concl = mk_app_n(motive.clone(), ysr);
                        let mv = crate::env::core_m_ops::mk_arrow(m.inner_mut(), heq, concl)?;
                        let mv = mk_forall_fvars(m, ysr, mv)?;
                        mk_lambda_fvars(m, &[f.clone()], mv)
                    })
                })?;
                motives2.push(mv);
            }
            let mut args: Vec<lean_types::Option<Expr>> = xs.iter().cloned().map(lean_types::Option::some).collect();
            args.extend(motives2.into_iter().map(lean_types::Option::some));
            let e = crate::meta::app_builder::exports::mk_app_opt_m(m, fixpoint_induct_thm.clone(), LArray::from_vec(args))?;
            let mut adms = Vec::with_capacity(motives.len());
            for motive in motives.iter() {
                adms.push(mk_option_adm(m, motive)?);
            }
            let e = mk_app_n(e, &adms);
            // Lean v4.38 (`PartialFixpoint/Induction.lean`): state `g ⊑ f` hypotheses in terms of
            // `∀ ys r, g ys = some r → f ys = some r` (`mkSomeLeHyp`).
            let e = {
                fn is_rel_hyp_q(
                    m: &mut MetaM<'_>,
                    approxs: &[Expr],
                    hle: &Expr,
                ) -> Res<Option<(Expr, Expr)>> {
                    let ty = m.infer_type(hle.clone())?;
                    let Some(args) = crate::meta::expr_match::safe::app_args(
                        &ty,
                        PARTIAL_ORDER_REL.get(),
                        4,
                    ) else {
                        return Ok(None);
                    };
                    let (g, f) = (args[2].clone(), args[3].clone());
                    if approxs
                        .iter()
                        .any(|a| slean_leanobj::expr_eq::expr_eqv(a, &g))
                    {
                        Ok(Some((g, f)))
                    } else {
                        Ok(None)
                    }
                }
                fn mk_some_le(m: &mut MetaM<'_>, g: &Expr, f: &Expr) -> Res<Expr> {
                    let g_ty = m.infer_type(g.clone())?;
                    let (g, f) = (g.clone(), f.clone());
                    m.forall_telescope_reducing(g_ty, false, false, |m, ys, ty| {
                        let w = m.whnf(ty)?;
                        let Some(oargs) =
                            crate::meta::expr_match::safe::app_args(&w, OPTION.get(), 1)
                        else {
                            return throw(
                                m,
                                c(of_str("Expected `Option`, got:"), indent_expr(&w)),
                            );
                        };
                        let gamma = oargs[0].clone();
                        let r_name = slean_init::core_data::init::prelude::name_mk_simple(
                            lean_obj::LString::new("r"),
                        );
                        m.with_local_decl(
                            r_name,
                            lean_types::lean::expr::BinderInfo::Default,
                            gamma,
                            |m, r| {
                                let some_r = crate::meta::app_builder::exports::mk_app_m(
                                    m,
                                    OPTION_SOME.get().clone(),
                                    LArray::from_vec(vec![r.clone()]),
                                )?;
                                let eq1 = crate::meta::app_builder::exports::mk_eq(
                                    m,
                                    mk_app_n(g.clone(), ys),
                                    some_r.clone(),
                                )?;
                                let eq2 = crate::meta::app_builder::exports::mk_eq(
                                    m,
                                    mk_app_n(f.clone(), ys),
                                    some_r,
                                )?;
                                let arr = crate::env::core_m_ops::mk_arrow(m.inner_mut(), eq1, eq2)?;
                                let mut all = ys.to_vec();
                                all.push(r);
                                mk_forall_fvars(m, &all, arr)
                            },
                        )
                    })
                }
                fn mk_some_le_of_le(
                    m: &mut MetaM<'_>,
                    g: &Expr,
                    f: &Expr,
                    hle: &Expr,
                ) -> Res<Expr> {
                    let g_ty = m.infer_type(g.clone())?;
                    let (g, f, hle) = (g.clone(), f.clone(), hle.clone());
                    m.forall_telescope_reducing(g_ty, false, false, |m, ys, ty| {
                        let w = m.whnf(ty)?;
                        let Some(oargs) =
                            crate::meta::expr_match::safe::app_args(&w, OPTION.get(), 1)
                        else {
                            return throw(
                                m,
                                c(of_str("Expected `Option`, got:"), indent_expr(&w)),
                            );
                        };
                        let gamma = oargs[0].clone();
                        let u = crate::meta::dec_level::get_dec_level(m, &gamma)?;
                        let r_name = slean_init::core_data::init::prelude::name_mk_simple(
                            lean_obj::LString::new("r"),
                        );
                        let h_name = slean_init::core_data::init::prelude::name_mk_simple(
                            lean_obj::LString::new("h"),
                        );
                        m.with_local_decl(
                            r_name,
                            lean_types::lean::expr::BinderInfo::Default,
                            gamma.clone(),
                            |m, r| {
                                let some_r = crate::meta::app_builder::exports::mk_app_m(
                                    m,
                                    OPTION_SOME.get().clone(),
                                    LArray::from_vec(vec![r.clone()]),
                                )?;
                                let eq1 = crate::meta::app_builder::exports::mk_eq(
                                    m,
                                    mk_app_n(g.clone(), ys),
                                    some_r,
                                )?;
                                m.with_local_decl(
                                    h_name,
                                    lean_types::lean::expr::BinderInfo::Default,
                                    eq1,
                                    |m, h| {
                                        let eq_some_of_rel = Expr::r#const(
                                            crate::core::rt::names::name(&[
                                                "Lean",
                                                "Order",
                                                "Option",
                                                "eq_some_of_rel",
                                            ]),
                                            lean_types::List::from_vec(vec![u.clone()]),
                                        );
                                        let app = mk_app_n(
                                            eq_some_of_rel,
                                            &[
                                                gamma.clone(),
                                                mk_app_n(g.clone(), ys),
                                                mk_app_n(f.clone(), ys),
                                                r.clone(),
                                                mk_app_n(hle.clone(), ys),
                                                h.clone(),
                                            ],
                                        );
                                        let mut all = ys.to_vec();
                                        all.push(r.clone());
                                        all.push(h);
                                        mk_lambda_fvars(m, &all, app)
                                    },
                                )
                            },
                        )
                    })
                }
                let e_ty = m.infer_type(e.clone())?;
                let h_specs: Vec<(Expr, Expr)> = m.forall_telescope_reducing_aux(
                    e_ty,
                    Some(n_infos),
                    false,
                    false,
                    |m, hs, _| {
                        let mut out = Vec::with_capacity(hs.len());
                        for h in hs {
                            let ht = m.infer_type(h.clone())?;
                            let ht = crate::meta::transform::exports::beta_reduce(m.inner_mut(), ht)?;
                            let ht2 = m.forall_telescope(ht.clone(), false, |m, args, body| {
                                let mut hles = Vec::new();
                                let mut new_decls = Vec::new();
                                for arg in args {
                                    if let Some((g, f)) = is_rel_hyp_q(m, args, arg)? {
                                        hles.push(arg.clone());
                                        new_decls.push((HLE_NAME.get().clone(), mk_some_le(m, &g, &f)?));
                                    }
                                }
                                with_local_decls_d(m, &new_decls, 0, Vec::new(), &mut |m, new_hles| {
                                    let args2: Vec<Expr> = args
                                        .iter()
                                        .map(|arg| {
                                            if let Some(pos) = hles.iter().position(|x| {
                                                slean_leanobj::expr_eq::expr_eqv(x, arg)
                                            }) {
                                                new_hles[pos].clone()
                                            } else {
                                                arg.clone()
                                            }
                                        })
                                        .collect();
                                    let f2 = mk_forall_fvars(m, &args2, body.clone())?;
                                    crate::meta::transform::exports::beta_reduce(m.inner_mut(), f2)
                                })
                            })?;
                            out.push((ht, ht2));
                        }
                        Ok(out)
                    },
                )?;
                let h_names: Vec<Name> =
                    number_names(&nat(n_infos), "h").iter().cloned().collect();
                let h_decls: Vec<(Name, Expr)> = h_names
                    .into_iter()
                    .zip(h_specs.iter().map(|(_, ht2)| ht2.clone()))
                    .collect();
                with_local_decls_d(m, &h_decls, 0, Vec::new(), &mut |m, hs2| {
                    let mut hs_orig = Vec::with_capacity(hs2.len());
                    for ((ht, _), h2) in h_specs.iter().zip(hs2.iter()) {
                        let h2 = h2.clone();
                        let prf = m.forall_telescope(ht.clone(), false, |m, args, _| {
                            let mut args2 = Vec::with_capacity(args.len());
                            for arg in args {
                                if let Some((g, f)) = is_rel_hyp_q(m, args, arg)? {
                                    args2.push(mk_some_le_of_le(m, &g, &f, arg)?);
                                } else {
                                    args2.push(arg.clone());
                                }
                            }
                            mk_lambda_fvars(m, args, mk_app_n(h2.clone(), &args2))
                        })?;
                        hs_orig.push(prf);
                    }
                    mk_lambda_fvars(m, hs2, mk_app_n(e.clone(), &hs_orig))
                })?
            };
            let e = mk_lambda_fvars(m, motives, e)?;
            let e = crate::meta::binding::exports::mk_lambda_fvars(
                m,
                &xs,
                e,
                true,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Default,
            )?;
            let e = m.instantiate_mvars(e);
            let e2 = e.clone();
            crate::core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
                c(of_str("complete body of partial correctness principle:"), indent_expr(&e2))
            })?;
            Ok(e)
        })
    })?;
    let e_typ = m.infer_type(e2.clone())?;
    let e_typ = crate::meta::injective::exports::elim_opt_param(m.inner_mut(), e_typ)?;
    let e_typ = crate::meta::transform::exports::beta_reduce(m.inner_mut(), e_typ)?;
    let empty = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let params =
        crate::data::util::collect_level_params::collect_level_params(empty, e_typ.clone());
    let us: Vec<Name> = info0
        .level_params()
        .iter()
        .filter(|u| params.params().iter().any(|p| p == *u))
        .cloned()
        .collect();
    let decl = Declaration::thm_decl(TheoremVal::mk(
        lean_types::lean::declaration::ConstantVal::mk(
            induct_name.clone(),
            lean_types::List::from_vec(us),
            e_typ,
        ),
        e2,
        lean_types::List::cons(induct_name.clone(), lean_types::List::nil()),
    ));
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
    Ok(())
}

/// `withLocalDeclsD decls k` (from `decls[i]` on, the variables so far in `acc`).
fn with_local_decls_d<T>(
    m: &mut MetaM<'_>,
    decls: &[(Name, Expr)],
    i: usize,
    acc: Vec<Expr>,
    k: &mut dyn FnMut(&mut MetaM<'_>, &[Expr]) -> Res<T>,
) -> Res<T> {
    match decls.get(i) {
        None => k(m, &acc),
        Some((n, ty)) => m.with_local_decl(
            n.clone(),
            lean_types::lean::expr::BinderInfo::Default,
            ty.clone(),
            |m, x| {
                let mut acc = acc;
                acc.push(x);
                with_local_decls_d(m, decls, i + 1, acc, k)
            },
        ),
    }
}

// ------------------------------------------------------------------ the fixpoint induction principles

crate::name! {
    TRACE_PF = "Elab.definition.partialFixpoint",
    LFP_MONOTONE = "Lean.Order.lfp_monotone",
    LFP_LE_OF_LE_MEET_MONOTONE = "Lean.Order.lfp_le_of_le_meet_monotone",
    LFP_LE_OF_LE_MONOTONE = "Lean.Order.lfp_le_of_le_monotone",
    FIX_STRONG_INDUCT_THM = "Lean.Order.fix_strong_induct",
    CCPO_TO_PARTIAL_ORDER = "Lean.Order.CCPO.toPartialOrder",
    ADMISSIBLE = "Lean.Order.admissible",
    OR_NAME = "Or",
    AND_NAME = "And",
    X_NAME = "x",
    APPROX_NAME = "approx",
    HLE_NAME = "hle",
    IH_NAME = "ih",
    F_PRIME_NAME = "f'",
}

/// `mkConstWithLevelParams n` in `MetaM`.
fn mk_const_with_level_params(m: &mut MetaM<'_>, n: &Name) -> Res<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::declaration::ConstantValApi;
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::level::{Level, LevelApi};
    let env = m.inner().env();
    match crate::env::environment::find_q(env, n.clone(), false)
        .get()
        .cloned()
    {
        Some(info) => {
            let cval = crate::data::vocab::declaration::to_constant_val(&info);
            let us: Vec<Level> = cval
                .level_params()
                .iter()
                .map(|u| Level::param(u.clone()))
                .collect();
            Ok(Expr::r#const(n.clone(), lean_types::List::from_vec(us)))
        }
        None => crate::core::rt::monad_env::throw_unknown_constant(m, n.clone()),
    }
}

/// `lambdaTelescope value fun ys _ => mkLambdaFVars ys (mkAppN f ys)`: `f` eta-expanded over
/// `value`'s binders.
fn eta_expand_over(m: &mut MetaM<'_>, value: Expr, f: &Expr) -> Res<Expr> {
    crate::meta::imports::lambda_telescope_imp(
        m,
        value,
        true,
        false,
        true,
        false,
        None,
        false,
        |m, ys, _| mk_lambda_fvars(m, ys, mk_app_n(f.clone(), ys)),
    )
}

/// A defined constant's name, type, level parameters and value.
struct DefInfo {
    name: Name,
    ty: Expr,
    level_params: Vec<Name>,
    value: Expr,
}

fn def_info(m: &mut MetaM<'_>, n: &Name) -> Res<DefInfo> {
    use lean_types::lean::declaration::{ConstantInfoView, ConstantValApi, DefinitionValApi};
    let info = get_const_info_defn(m, n)?;
    let cval = crate::data::vocab::declaration::to_constant_val(&info);
    let value = match info.view() {
        ConstantInfoView::DefnInfo { val } => val.value().clone(),
        _ => unreachable!("getConstInfoDefn returns a definition"),
    };
    Ok(DefInfo {
        name: cval.name().clone(),
        ty: cval.r#type().clone(),
        level_params: cval.level_params().iter().cloned().collect(),
        value,
    })
}

fn sort0() -> Expr {
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::level::{Level, LevelApi};
    Expr::sort(Level::zero())
}

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// `xs[i]!` over a slice (the inhabitant after the panic).
fn at<T: Clone>(xs: &[T], i: usize, d: impl FnOnce() -> T) -> T {
    match xs.get(i) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            d()
        }
    }
}

/// Call `deriveInduction`, delegating to v4.33/v4.34's compiled original where it is held
/// (spec 036 FR4). Kept outside `derive_induction` so `byname-check` does not see a self-delegation
/// on the default v4.36 build.
pub(crate) fn call_derive_induction(
    m: &mut MetaM<'_>,
    name: Name,
    is_mutual: bool,
    strong: bool,
) -> Res<()> {
    derive_induction(m, name, is_mutual, strong)
}

/// `deriveInduction name isMutual strong`: the (strong, mutual) fixpoint induction principle of a
/// `partial_fixpoint`, `inductive_fixpoint` or `coinductive_fixpoint` definition, realized.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.deriveInduction",
    boxed
)]
pub fn derive_induction(m: &mut MetaM<'_>, name: Name, is_mutual: bool, strong: bool) -> Res<()> {
    use lean_obj::Value;
    let post_fix = get_induction_principle_postfix(m, &name, is_mutual, strong)?;
    let induct_name = slean_init::core_data::init::prelude::name_append(name.clone(), post_fix);
    // run by realizeConst, maybe elsewhere: its Lean values are captures (spec 003 FR13)
    let caps = vec![
        name.clone().into_obj(),
        lean_obj::Obj::boxed(is_mutual as usize),
        lean_obj::Obj::boxed(strong as usize),
        induct_name.clone().into_obj(),
    ];
    let act = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        0,
        |m, caps, _| {
            let name = Name::cast_ref(&caps[0]).clone();
            let is_mutual = caps[1].unbox() == Some(1);
            let strong = caps[2].unbox() == Some(1);
            let induct_name = Name::cast_ref(&caps[3]).clone();
            let n2 = induct_name.clone();
            crate::core::rt::trace::trace(m, TRACE_PF.get(), || {
                c(
                    of_str("Called deriveInduction for "),
                    crate::data::vocab::message::message_of_name(n2),
                )
            })
            .map_err(|e| e.into_obj())?;
            let msg =
                of_str("Cannot derive fixpoint induction principle (please report this issue)");
            derive_induction_body(m, &name, is_mutual, strong, &induct_name)
                .map(|()| lean_obj::Obj::boxed(0))
                .map_err(|ex| {
                    crate::sym::elab::pre_definition::util::prepend_error(ex, msg).into_obj()
                })
        },
    );
    crate::meta::realize::exports::realize_const(m, name, induct_name, act.into_obj())?;
    Ok(())
}

fn derive_induction_body(
    m: &mut MetaM<'_>,
    name: &Name,
    is_mutual: bool,
    strong: bool,
    induct_name: &Name,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps;
    use lean_obj::Value;
    use lean_types::init::prelude::InhabitedApi;
    use lean_types::lean::declaration::{ConstantValApi, TheoremVal, TheoremValApi};
    use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPermsApi;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use lean_types::lean::util::collect_level_params::StateApi;
    use slean_rt::containers::Key;
    let env = m.inner().env();
    let Some(eqn_info) =
        crate::sym::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env, name)
    else {
        return throw(
            m,
            c(
                crate::data::vocab::message::message_of_name(name.clone()),
                of_str(" is not defined by partial_fixpoint"),
            ),
        );
    };
    let fts: Vec<u8> = eqn_info
        .fixpoint_type()
        .iter()
        .map(|b| b.get() as u8)
        .collect();
    let all_lattice = fts.iter().all(|t| *t == 1 || *t == 2);
    if strong && !all_lattice {
        return throw(
            m,
            of_str(
                "strong induction principles are only supported for inductive_fixpoint and coinductive_fixpoint",
            ),
        );
    }
    let mut infos = Vec::new();
    for n in eqn_info.decl_names().iter() {
        infos.push(def_info(m, n)?);
    }
    let n_infos = infos.len();
    let perms: Vec<LArray<lean_types::Option<Nat>>> = eqn_info
        .fixed_param_perms()
        .perms()
        .iter()
        .cloned()
        .collect();
    let perm = |i: usize| at(&perms, i, LArray::new);
    let idx_of_name = eqn_info
        .decl_names()
        .iter()
        .position(|n| n.key_eq(name))
        .unwrap_or(eqn_info.decl_names().len());
    let (info0_ty, info0_value, info0_lps) = match infos.first() {
        Some(i) => (i.ty.clone(), i.value.clone(), i.level_params.clone()),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            (sort0(), sort0(), Vec::new())
        }
    };
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        Vec::new(),
        1,
        |mm, _caps, args| {
            let xs = args.into_iter().next().expect("the fixed arguments");
            Ok(lean_types::Prod::new(mm.ctx().clone(), LArray::<Expr>::from_obj(xs)).into_obj())
        },
    );
    let r = crate::meta::fixed_params::perm_forall_telescope_impl_as::<lean_obj::Obj>(
        m,
        perm(0),
        info0_ty,
        k.into_obj(),
    )?;
    let p = lean_types::Prod::<lean_types::lean::meta::basic::Context, LArray<Expr>>::from_obj(r);
    let (ctx, xs) = (p.fst().clone(), p.snd().clone());
    let fin = |m: &mut MetaM<'_>, e: Expr, binders: &[&[Expr]], label: &str| -> Res<Expr> {
        let mut e = e;
        for bs in binders {
            e = mk_lambda_fvars(m, bs, e)?;
        }
        let e = crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &xs,
            e,
            true,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Default,
        )?;
        let e = m.instantiate_mvars(e);
        let e2 = e.clone();
        let label = label.to_string();
        crate::core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
            c(of_str(&label), indent_expr(&e2))
        })?;
        Ok(e)
    };
    let project = |m: &mut MetaM<'_>, e: Expr| -> Res<Expr> {
        if is_mutual {
            Ok(e)
        } else {
            crate::meta::prod_n::exports::proj_m(m, &nat(n_infos), &nat(idx_of_name), e)
        }
    };
    let e_final = m.with_meta_ctx(&ctx, |m| -> Res<Expr> {
        let body = crate::meta::fixed_params::perm_instantiate_lambda(
            m,
            perm(0),
            info0_value.clone(),
            xs.clone(),
        )?;
        let body2 = crate::meta::prod_n::exports::strip_projs(&crate::data::vocab::expr3::eta(
            body.clone(),
        ));
        let f_insts = |m: &mut MetaM<'_>| -> Res<Vec<Expr>> {
            let mut out = Vec::with_capacity(n_infos);
            for (i, info) in infos.iter().enumerate() {
                let f = mk_const_with_level_params(m, &info.name)?;
                let f_eta = eta_expand_over(m, info.value.clone(), &f)?;
                let f_inst = crate::meta::fixed_params::perm_instantiate_lambda(
                    m,
                    perm(i),
                    f_eta,
                    xs.clone(),
                )?;
                out.push(crate::data::vocab::expr3::eta(f_inst));
            }
            Ok(out)
        };
        if all_lattice {
            let Some(fix_app) =
                crate::meta::whnf::exports::whnf_until(m, body2.clone(), LFP_MONOTONE.get())?
                    .get()
                    .cloned()
            else {
                return throw(
                    m,
                    c(
                        c(of_str("Unexpected function body "), of_expr(&body)),
                        of_str(", could not whnfUntil lfp_monotone"),
                    ),
                );
            };
            let (h, args) = crate::sym::expr_match::safe::spine(&fix_app);
            let Some(a) = crate::sym::expr_match::safe::app_of(&h, &args, LFP_MONOTONE.get(), 4)
                .map(|a| a.to_vec())
            else {
                return throw(
                    m,
                    c(
                        c(of_str("Unexpected function body "), of_expr(&body)),
                        of_str(", not an application of lfp_monotone"),
                    ),
                );
            };
            let (alpha, inst_cl, big_f, hmono) =
                (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
            let f_insts = f_insts(m)?;
            let packed_conclusion =
                crate::meta::prod_n::exports::mk(m, lvl1(), LArray::from_vec(f_insts.clone()))?;
            let pred_types: Vec<Expr> =
                crate::meta::prod_n::exports::unpack(m, alpha.clone(), nat(n_infos))?
                    .iter()
                    .cloned()
                    .collect();
            let pred_names: Vec<Name> = number_names(&nat(n_infos), "pred")
                .iter()
                .cloned()
                .collect();
            let predicates: Vec<(Name, Expr)> = pred_names
                .into_iter()
                .zip(pred_types.iter().cloned())
                .collect();
            with_local_decls_d(m, &predicates, 0, Vec::new(), &mut |m, pred_vars| {
                let pred_var = crate::meta::prod_n::exports::mk(
                    m,
                    lvl0(),
                    LArray::from_vec(pred_vars.to_vec()),
                )?;
                if strong {
                    let mut w_components = Vec::with_capacity(pred_types.len());
                    for (i, pred_type) in pred_types.iter().enumerate() {
                        let w = m.forall_telescope_reducing(
                            pred_type.clone(),
                            false,
                            false,
                            |m, ts, _| {
                                let conn = if at(&fts, i, || 0) == 1 {
                                    OR_NAME.get()
                                } else {
                                    AND_NAME.get()
                                };
                                let pv = at(pred_vars, i, sort0);
                                let fi = at(&f_insts, i, sort0);
                                let body = mk_app_n(
                                    crate::data::vocab::expr::mk_const(
                                        conn.clone(),
                                        lean_types::List::nil(),
                                    ),
                                    &[
                                        mk_app_n(pv, ts),
                                        crate::data::vocab::expr2::beta(
                                            fi,
                                            LArray::from_vec(ts.to_vec()),
                                        ),
                                    ],
                                );
                                mk_lambda_fvars(m, ts, body)
                            },
                        )?;
                        w_components.push(w);
                    }
                    let w_packed = crate::meta::prod_n::exports::mk(
                        m,
                        lvl0(),
                        LArray::from_vec(w_components.clone()),
                    )?;
                    let hw =
                        mk_is_meet_proof(m, &pred_types, pred_vars, &w_components, &f_insts, &fts)?;
                    let e = crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        LFP_LE_OF_LE_MEET_MONOTONE.get().clone(),
                        LArray::from_vec(
                            [
                                alpha.clone(),
                                inst_cl.clone(),
                                big_f.clone(),
                                hmono.clone(),
                                pred_var.clone(),
                                w_packed,
                            ]
                            .into_iter()
                            .map(lean_types::Option::some)
                            .collect(),
                        ),
                    )?;
                    let e = mk_app_n(e, &[hw]);
                    let e_ty = m.infer_type(e.clone())?;
                    let ExprView::ForallE {
                        binder_type: premise_type,
                        ..
                    } = e_ty.view()
                    else {
                        return throw(m, of_str("Unexpected type of strong induction principle"));
                    };
                    let premise_type = premise_type.clone();
                    let premises = unfold_pred_rel_mutual(m, &eqn_info, &premise_type, true)?;
                    let mut premises2 = Vec::with_capacity(premises.len());
                    for p in premises.iter() {
                        let p = crate::meta::prod_n::exports::reduce_projs(m, p.clone())?;
                        premises2.push(crate::meta::transform::exports::beta_reduce(
                            m.inner_mut(),
                            p,
                        )?);
                    }
                    let hyp_names: Vec<Name> =
                        number_names(&nat(n_infos), "hyp").iter().cloned().collect();
                    let hyps: Vec<(Name, Expr)> = hyp_names.into_iter().zip(premises2).collect();
                    with_local_decls_d(m, &hyps, 0, Vec::new(), &mut |m, motive_vars| {
                        let packed_hyp = crate::meta::prod_n::exports::mk(
                            m,
                            lvl0(),
                            LArray::from_vec(motive_vars.to_vec()),
                        )?;
                        let e = mk_app_n(e.clone(), &[packed_hyp]);
                        let concl_type = m.infer_type(e.clone())?;
                        let (h, args) = crate::sym::expr_match::safe::spine(&concl_type);
                        let Some(a) = crate::sym::expr_match::safe::app_of(
                            &h,
                            &args,
                            PARTIAL_ORDER_REL.get(),
                            4,
                        )
                        .map(|a| a.to_vec()) else {
                            return throw(
                                m,
                                c(
                                    c(of_str("Unexpected conclusion "), of_expr(&concl_type)),
                                    of_str(", not an application of PartialOrder.rel"),
                                ),
                            );
                        };
                        let new_concl = crate::meta::app_builder::exports::mk_app_opt_m(
                            m,
                            PARTIAL_ORDER_REL.get().clone(),
                            LArray::from_vec(
                                [
                                    a[0].clone(),
                                    a[1].clone(),
                                    packed_conclusion.clone(),
                                    a[3].clone(),
                                ]
                                .into_iter()
                                .map(lean_types::Option::some)
                                .collect(),
                            ),
                        )?;
                        let unfolded = unfold_pred_rel_mutual(m, &eqn_info, &new_concl, false)?;
                        let mut unfolded2 = Vec::with_capacity(unfolded.len());
                        for u in unfolded.iter() {
                            unfolded2.push(crate::meta::transform::exports::beta_reduce(
                                m.inner_mut(),
                                u.clone(),
                            )?);
                        }
                        let packed = crate::meta::prod_n::exports::pack(
                            m,
                            lvl0(),
                            LArray::from_vec(unfolded2),
                        )?;
                        let concl_type = crate::meta::prod_n::exports::reduce_projs(m, packed)?;
                        let e = crate::meta::app_builder::exports::mk_expected_type_hint(
                            m, e, concl_type,
                        )?;
                        let e = project(m, e)?;
                        fin(
                            m,
                            e,
                            &[motive_vars, pred_vars],
                            "Complete body of strong fixpoint induction principle:",
                        )
                    })
                } else {
                    let e = crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        LFP_LE_OF_LE_MONOTONE.get().clone(),
                        LArray::from_vec(
                            [alpha.clone(), inst_cl.clone(), big_f.clone(), hmono.clone()]
                                .into_iter()
                                .map(lean_types::Option::some)
                                .collect(),
                        ),
                    )?;
                    let e_typ = m.infer_type(e.clone())?;
                    let e_typ = m.forall_telescope(e_typ, false, |m, args_, body| {
                        let (h, args) = crate::sym::expr_match::safe::spine(&body);
                        let Some(a) = crate::sym::expr_match::safe::app_of(
                            &h,
                            &args,
                            PARTIAL_ORDER_REL.get(),
                            4,
                        )
                        .map(|a| a.to_vec()) else {
                            return throw(
                                m,
                                c(
                                    c(of_str("Unexpected function type "), of_expr(&body)),
                                    of_str(", not an application of PartialOrder.rel"),
                                ),
                            );
                        };
                        let new_body = crate::meta::app_builder::exports::mk_app_opt_m(
                            m,
                            PARTIAL_ORDER_REL.get().clone(),
                            LArray::from_vec(
                                [
                                    a[0].clone(),
                                    a[1].clone(),
                                    packed_conclusion.clone(),
                                    a[3].clone(),
                                ]
                                .into_iter()
                                .map(lean_types::Option::some)
                                .collect(),
                            ),
                        )?;
                        let unfolded = unfold_pred_rel_mutual(m, &eqn_info, &new_body, false)?;
                        let mut unfolded2 = Vec::with_capacity(unfolded.len());
                        for u in unfolded.iter() {
                            unfolded2.push(crate::meta::transform::exports::beta_reduce(
                                m.inner_mut(),
                                u.clone(),
                            )?);
                        }
                        let new_body = crate::meta::prod_n::exports::pack(
                            m,
                            lvl0(),
                            LArray::from_vec(unfolded2),
                        )?;
                        mk_forall_fvars(m, args_, new_body)
                    })?;
                    let e = crate::meta::app_builder::exports::mk_expected_type_hint(
                        m,
                        e,
                        e_typ.clone(),
                    )?;
                    let motives = m.forall_telescope(e_typ.clone(), false, |m, args_, _| {
                        let a1 = at(args_, 1, sort0);
                        let a1_ty = m.infer_type(a1)?;
                        let motives = unfold_pred_rel_mutual(m, &eqn_info, &a1_ty, true)?;
                        let a0 = at(args_, 0, sort0);
                        let mut out = Vec::with_capacity(motives.len());
                        for x in motives.iter() {
                            out.push(mk_forall_fvars(m, &[a0.clone()], x.clone())?);
                        }
                        Ok(out)
                    })?;
                    let mut new_motives = Vec::with_capacity(motives.len());
                    for mt in motives.iter() {
                        let nm = crate::meta::basic_misc::exports::instantiate_forall(
                            m,
                            mt.clone(),
                            &LArray::from_vec(vec![pred_var.clone()]),
                        )?;
                        new_motives.push(crate::meta::prod_n::exports::reduce_projs(m, nm)?);
                    }
                    let hyp_names: Vec<Name> =
                        number_names(&nat(n_infos), "hyp").iter().cloned().collect();
                    let hyps: Vec<(Name, Expr)> = hyp_names.into_iter().zip(new_motives).collect();
                    with_local_decls_d(m, &hyps, 0, Vec::new(), &mut |m, motive_vars| {
                        let e = mk_app_n(e.clone(), &[pred_var.clone()]);
                        let e_typ = m.infer_type(e.clone())?;
                        let e_typ = crate::meta::prod_n::exports::reduce_projs(m, e_typ)?;
                        let e =
                            crate::meta::app_builder::exports::mk_expected_type_hint(m, e, e_typ)?;
                        let packed_premise = crate::meta::prod_n::exports::mk(
                            m,
                            lvl0(),
                            LArray::from_vec(motive_vars.to_vec()),
                        )?;
                        let e = mk_app_n(e, &[packed_premise]);
                        let e = project(m, e)?;
                        fin(
                            m,
                            e,
                            &[motive_vars, pred_vars],
                            "Complete body of fixpoint induction principle:",
                        )
                    })
                }
            })
        } else {
            let Some(fix_app) =
                crate::meta::whnf::exports::whnf_until(m, body2.clone(), LEAN_ORDER_FIX.get())?
                    .get()
                    .cloned()
            else {
                return throw(
                    m,
                    c(
                        c(of_str("Unexpected function body "), of_expr(&body)),
                        of_str(", could not whnfUntil fix"),
                    ),
                );
            };
            let (h, args) = crate::sym::expr_match::safe::spine(&fix_app);
            let Some(a) = crate::sym::expr_match::safe::app_of(&h, &args, LEAN_ORDER_FIX.get(), 4)
                .map(|a| a.to_vec())
            else {
                return throw(
                    m,
                    c(
                        c(of_str("Unexpected function body "), of_expr(&body2)),
                        of_str(", not an application of fix"),
                    ),
                );
            };
            let (alpha, inst_ccpo, big_f, hmono) =
                (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
            let inst_ccpos: Vec<Expr> = ccpo_prod_projs(&nat(n_infos), &inst_ccpo)
                .iter()
                .cloned()
                .collect();
            let mut types = Vec::with_capacity(n_infos);
            for (i, info) in infos.iter().enumerate() {
                types.push(crate::meta::fixed_params::perm_instantiate_forall(
                    m,
                    perm(i),
                    info.ty.clone(),
                    xs.clone(),
                )?);
            }
            let mut f_insts = Vec::with_capacity(n_infos);
            for (i, info) in infos.iter().enumerate() {
                let f = mk_const_with_level_params(m, &info.name)?;
                let f_eta = eta_expand_over(m, info.value.clone(), &f)?;
                let f_inst = crate::meta::fixed_params::perm_instantiate_lambda(
                    m,
                    perm(i),
                    f_eta,
                    xs.clone(),
                )?;
                f_insts.push(crate::data::vocab::expr3::eta(f_inst));
            }
            let mk_le_types = |m: &mut MetaM<'_>, approxs: &[Expr]| -> Res<Vec<Expr>> {
                let mut out = Vec::with_capacity(approxs.len());
                for (j, approx) in approxs.iter().enumerate() {
                    let tj = at(&types, j, sort0);
                    let inst = crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        CCPO_TO_PARTIAL_ORDER.get().clone(),
                        LArray::from_vec(vec![
                            lean_types::Option::some(tj.clone()),
                            lean_types::Option::some(at(&inst_ccpos, j, sort0)),
                        ]),
                    )?;
                    out.push(crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        PARTIAL_ORDER_REL.get().clone(),
                        LArray::from_vec(vec![
                            lean_types::Option::some(tj),
                            lean_types::Option::some(inst),
                            lean_types::Option::some(approx.clone()),
                            lean_types::Option::some(at(&f_insts, j, sort0)),
                        ]),
                    )?);
                }
                Ok(out)
            };
            let packed_type =
                crate::meta::prod_n::exports::pack(m, lvl0(), LArray::from_vec(types.clone()))?;
            let mut motive_types = Vec::with_capacity(types.len());
            for t in types.iter() {
                motive_types.push(crate::env::core_m_ops::mk_arrow(
                    m.inner_mut(),
                    t.clone(),
                    sort0(),
                )?);
            }
            let motive_names: Vec<Name> = number_names(&nat(motive_types.len()), "motive")
                .iter()
                .cloned()
                .collect();
            let motive_decls: Vec<(Name, Expr)> =
                motive_names.into_iter().zip(motive_types).collect();
            with_local_decls_d(m, &motive_decls, 0, Vec::new(), &mut |m, motives| {
                let n_m = motives.len();
                let x_name = crate::env::core_m_ops::mk_fresh_user_name(
                    m.inner_mut(),
                    X_NAME.get().clone(),
                )?;
                let packed_motive = m.with_local_decl(
                    x_name,
                    lean_types::lean::expr::BinderInfo::Default,
                    packed_type.clone(),
                    |m, x| {
                        let parts: Vec<Expr> = motives
                            .iter()
                            .enumerate()
                            .map(|(idx, motive)| {
                                mk_app_n(
                                    motive.clone(),
                                    &[crate::meta::prod_n::exports::proj(
                                        &nat(n_m),
                                        &nat(idx),
                                        packed_type.clone(),
                                        x.clone(),
                                    )],
                                )
                            })
                            .collect();
                        let packed =
                            crate::meta::prod_n::exports::pack(m, lvl0(), LArray::from_vec(parts))?;
                        mk_lambda_fvars(m, &[x], packed)
                    },
                )?;
                let mut adm_types = Vec::with_capacity(n_m);
                for (i, motive) in motives.iter().enumerate() {
                    adm_types.push(crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        ADMISSIBLE.get().clone(),
                        LArray::from_vec(vec![
                            lean_types::Option::some(at(&types, i, sort0)),
                            lean_types::Option::some(at(&inst_ccpos, i, sort0)),
                            lean_types::Option::some(motive.clone()),
                        ]),
                    )?);
                }
                let adm_names: Vec<Name> = number_names(&nat(adm_types.len()), "adm")
                    .iter()
                    .cloned()
                    .collect();
                let adm_decls: Vec<(Name, Expr)> = adm_names.into_iter().zip(adm_types).collect();
                with_local_decls_d(m, &adm_decls, 0, Vec::new(), &mut |m, adms| {
                    let mut adms2 = Vec::with_capacity(adms.len());
                    for (i, adm) in adms.iter().enumerate() {
                        adms2.push(mk_adm_proj(m, &inst_ccpo, &nat(n_infos), &nat(i), adm)?);
                    }
                    // `PProdN.genMk (mkAdmAnd α instCCPOα) adms'`
                    let mk = lean_obj::closure::Closure::from_monadic_fn_with::<
                        lean_types::monad::MetaFamily,
                    >(
                        vec![alpha.clone().into_obj(), inst_ccpo.clone().into_obj()],
                        2,
                        |m, caps, args| {
                            let (a, i) = (
                                Expr::cast_ref(&caps[0]).clone(),
                                Expr::cast_ref(&caps[1]).clone(),
                            );
                            let mut it = args.into_iter();
                            let a1 = Expr::from_obj(it.next().expect("an admissibility proof"));
                            let a2 = Expr::from_obj(it.next().expect("an admissibility proof"));
                            mk_adm_and(m, &a, &i, &a1, &a2)
                                .map(|e| e.into_obj())
                                .map_err(|e| e.into_obj())
                        },
                    );
                    let inh = lean_types::init::prelude::Inhabited::mk(sort0());
                    let packed_adm: Expr =
                        ::lean_obj::retype(crate::meta::prod_n::exports::gen_mk(
                            m,
                            ::lean_obj::retype_ref(&inh),
                            mk.into_obj(),
                            ::lean_obj::retype(LArray::from_vec(adms2)),
                        )?);
                    let h_names: Vec<Name> =
                        number_names(&nat(n_infos), "h").iter().cloned().collect();
                    let approx_names: Vec<Name> = infos
                        .iter()
                        .map(|info| match info.name.view() {
                            lean_types::init::prelude::NameView::Str { str: s, .. } => {
                                let mut s2 = s.as_str().to_string();
                                s2.push('\'');
                                slean_init::core_data::init::prelude::name_mk_simple(
                                    lean_obj::LString::new(&s2),
                                )
                            }
                            _ => F_PRIME_NAME.get().clone(),
                        })
                        .collect();
                    let mut h_types = Vec::with_capacity(n_infos);
                    let mut masks: Vec<LArray<lean_types::Boxed<bool>>> =
                        Vec::with_capacity(n_infos);
                    for i in 0..n_infos {
                        let approx_decls: Vec<(Name, Expr)> = approx_names
                            .iter()
                            .cloned()
                            .zip(types.iter().cloned())
                            .collect();
                        let (t, mask) = with_local_decls_d(
                            m,
                            &approx_decls,
                            0,
                            Vec::new(),
                            &mut |m, approxs| {
                                let ih_decls: Vec<(Name, Expr)> = approxs
                                    .iter()
                                    .enumerate()
                                    .map(|(j, approx)| {
                                        (
                                            IH_NAME.get().clone(),
                                            mk_app_n(at(motives, j, sort0), &[approx.clone()]),
                                        )
                                    })
                                    .collect();
                                let le_decls: Vec<(Name, Expr)> = mk_le_types(m, approxs)?
                                    .into_iter()
                                    .map(|t| (HLE_NAME.get().clone(), t))
                                    .collect();
                                with_local_decls_d(m, &le_decls, 0, Vec::new(), &mut |m, hles| {
                                    with_local_decls_d(
                                        m,
                                        &ih_decls,
                                        0,
                                        Vec::new(),
                                        &mut |m, ihs| {
                                            let f = crate::meta::prod_n::exports::mk(
                                                m,
                                                lvl0(),
                                                LArray::from_vec(approxs.to_vec()),
                                            )?;
                                            let ff = crate::data::vocab::expr2::beta(
                                                big_f.clone(),
                                                LArray::from_vec(vec![f]),
                                            );
                                            let ffi = crate::meta::prod_n::exports::proj(
                                                &nat(n_m),
                                                &nat(i),
                                                packed_type.clone(),
                                                ff,
                                            );
                                            let t = mk_app_n(at(motives, i, sort0), &[ffi]);
                                            let t =
                                                crate::meta::prod_n::exports::reduce_projs(m, t)?;
                                            let mask: Vec<lean_types::Boxed<bool>> =
                                                approxs
                                                    .iter()
                                                    .map(|a| {
                                                        use lean_types::BoxedApi;
                                                        lean_types::Boxed::new(
                                                    crate::data::vocab::expr2::contains_fvar(
                                                        &t,
                                                        &crate::data::vocab::expr::fvar_id_bang(a),
                                                    ),
                                                )
                                                    })
                                                    .collect();
                                            let mask = LArray::from_vec(mask);
                                            let mut bs: Vec<Expr> = mask_array(
                                                &mask,
                                                LArray::from_vec(approxs.to_vec()),
                                            )
                                            .iter()
                                            .cloned()
                                            .collect();
                                            bs.extend(
                                                mask_array(&mask, LArray::from_vec(hles.to_vec()))
                                                    .iter()
                                                    .cloned(),
                                            );
                                            bs.extend(
                                                mask_array(&mask, LArray::from_vec(ihs.to_vec()))
                                                    .iter()
                                                    .cloned(),
                                            );
                                            let t = mk_forall_fvars(m, &bs, t)?;
                                            Ok((t, mask))
                                        },
                                    )
                                })
                            },
                        )?;
                        h_types.push(t);
                        masks.push(mask);
                    }
                    let h_decls: Vec<(Name, Expr)> = h_names.into_iter().zip(h_types).collect();
                    with_local_decls_d(m, &h_decls, 0, Vec::new(), &mut |m, hs| {
                        let packed_h = m.with_local_decl(
                            APPROX_NAME.get().clone(),
                            lean_types::lean::expr::BinderInfo::Default,
                            packed_type.clone(),
                            |m, approx| {
                                let packed_ih_type = crate::data::vocab::expr2::beta(
                                    packed_motive.clone(),
                                    LArray::from_vec(vec![approx.clone()]),
                                );
                                let po_inst = crate::meta::app_builder::exports::mk_app_opt_m(
                                    m,
                                    CCPO_TO_PARTIAL_ORDER.get().clone(),
                                    LArray::from_vec(vec![
                                        lean_types::Option::some(alpha.clone()),
                                        lean_types::Option::some(inst_ccpo.clone()),
                                    ]),
                                )?;
                                let le_type = crate::meta::app_builder::exports::mk_app_opt_m(
                                    m,
                                    PARTIAL_ORDER_REL.get().clone(),
                                    LArray::from_vec(vec![
                                        lean_types::Option::some(alpha.clone()),
                                        lean_types::Option::some(po_inst),
                                        lean_types::Option::some(approx.clone()),
                                        lean_types::Option::some(fix_app.clone()),
                                    ]),
                                )?;
                                m.with_local_decl(
                                    HLE_NAME.get().clone(),
                                    lean_types::lean::expr::BinderInfo::Default,
                                    le_type,
                                    |m, hle| {
                                        m.with_local_decl(
                                            IH_NAME.get().clone(),
                                            lean_types::lean::expr::BinderInfo::Default,
                                            packed_ih_type.clone(),
                                            |m, ih| {
                                                let approxs = crate::meta::prod_n::exports::projs(
                                                    nat(n_m),
                                                    packed_type.clone(),
                                                    approx.clone(),
                                                );
                                                let ihs = crate::meta::prod_n::exports::projs(
                                                    nat(n_m),
                                                    packed_ih_type.clone(),
                                                    ih.clone(),
                                                );
                                                let approx_vec: Vec<Expr> =
                                                    approxs.iter().cloned().collect();
                                                let le_types = mk_le_types(m, &approx_vec)?;
                                                let packed_le_type =
                                                    crate::meta::prod_n::exports::pack(
                                                        m,
                                                        lvl0(),
                                                        LArray::from_vec(le_types),
                                                    )?;
                                                let hles = crate::meta::prod_n::exports::projs(
                                                    nat(n_m),
                                                    packed_le_type,
                                                    hle.clone(),
                                                );
                                                let parts: Vec<Expr> = hs
                                                    .iter()
                                                    .enumerate()
                                                    .map(|(i, h)| {
                                                        let mask = at(&masks, i, LArray::new);
                                                        let mut bs: Vec<Expr> =
                                                            mask_array(&mask, approxs.clone())
                                                                .iter()
                                                                .cloned()
                                                                .collect();
                                                        bs.extend(
                                                            mask_array(&mask, hles.clone())
                                                                .iter()
                                                                .cloned(),
                                                        );
                                                        bs.extend(
                                                            mask_array(&mask, ihs.clone())
                                                                .iter()
                                                                .cloned(),
                                                        );
                                                        mk_app_n(h.clone(), &bs)
                                                    })
                                                    .collect();
                                                let e = crate::meta::prod_n::exports::mk(
                                                    m,
                                                    lvl0(),
                                                    LArray::from_vec(parts),
                                                )?;
                                                mk_lambda_fvars(m, &[approx.clone(), hle, ih], e)
                                            },
                                        )
                                    },
                                )
                            },
                        )?;
                        let e = crate::meta::app_builder::exports::mk_app_opt_m(
                            m,
                            FIX_STRONG_INDUCT_THM.get().clone(),
                            LArray::from_vec(
                                [
                                    alpha.clone(),
                                    inst_ccpo.clone(),
                                    big_f.clone(),
                                    hmono.clone(),
                                    packed_motive.clone(),
                                    packed_adm.clone(),
                                    packed_h,
                                ]
                                .into_iter()
                                .map(lean_types::Option::some)
                                .collect(),
                            ),
                        )?;
                        let concls: Vec<Expr> = motives
                            .iter()
                            .enumerate()
                            .map(|(i, motive)| mk_app_n(motive.clone(), &[at(&f_insts, i, sort0)]))
                            .collect();
                        let packed_conclusion = crate::meta::prod_n::exports::pack(
                            m,
                            lvl0(),
                            LArray::from_vec(concls),
                        )?;
                        let pc = packed_conclusion.clone();
                        crate::core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
                            c(
                                c(
                                    c(of_str("packedConclusion: "), of_expr(&pc)),
                                    of_str(", index is: "),
                                ),
                                of_str(&idx_of_name.to_string()),
                            )
                        })?;
                        let e = crate::meta::app_builder::exports::mk_expected_type_hint(
                            m,
                            e,
                            packed_conclusion,
                        )?;
                        let e = project(m, e)?;
                        fin(
                            m,
                            e,
                            &[hs, adms, motives],
                            "Complete body of fixpoint induction principle:",
                        )
                    })
                })
            })
        }
    })?;
    let e_typ = m.infer_type(e_final.clone())?;
    let et = e_typ.clone();
    crate::core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
        c(of_str("eTyp last: "), of_expr(&et))
    })?;
    let e_typ = crate::meta::injective::exports::elim_opt_param(m.inner_mut(), e_typ)?;
    let empty = crate::lean_globals::lean::util::collect_level_params::INST_INHABITED_STATE
        .get()
        .default()
        .clone();
    let params =
        crate::data::util::collect_level_params::collect_level_params(empty, e_typ.clone());
    let us: Vec<Name> = info0_lps
        .iter()
        .filter(|u| params.params().iter().any(|p| p == *u))
        .cloned()
        .collect();
    let thm = TheoremVal::mk(
        lean_types::lean::declaration::ConstantVal::mk(
            induct_name.clone(),
            lean_types::List::from_vec(us),
            e_typ,
        ),
        e_final,
        lean_types::List::cons(induct_name.clone(), lean_types::List::nil()),
    );
    let env = m.inner().env();
    let decl = crate::sym::elab::pre_definition::eqns::mk_thm_or_unsafe_def(&env, thm);
    crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
    Ok(())
}

/// The level `0`.
fn lvl0() -> lean_types::lean::level::Level {
    use lean_types::lean::level::{Level, LevelApi};
    Level::zero()
}

/// The level `1` (`Level.ofNat 1`).
fn lvl1() -> lean_types::lean::level::Level {
    use lean_types::lean::level::{Level, LevelApi};
    Level::succ(Level::zero())
}
