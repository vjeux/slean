//! Port of `mkAdmAnd`, `mkAdmProj`, `CCPOProdProjs`, `unfoldPredRel`, `numberNames`,
//! `mkIsMeetProof` and `mkOptionAdm` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/PartialFixpoint/Induction.lean` (Copyright (c) 2024 Lean FRO,
//! LLC, Apache 2.0): building blocks of the fixpoint induction principles. `deriveInduction`,
//! `derivePartialCorrectness` and the reserved-name predicates stay compiled.

use crate::elab::pre_definition::structural::b_rec_on::{
    get_app, mk_app_n, mk_forall_fvars, mk_lambda_fvars,
};
use crate::elab::pre_definition::util::{Res, c, get_bang, throw};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::rt::message::{indent_expr, of_expr, of_str};
use slean_meta::basic::MetaOps;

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
    lean_calls::lean::meta::app_builder::mk_app_opt_m(m, n.clone(), LArray::from_vec(args))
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
pub fn mk_adm_proj(m: &mut MetaM<'_>, packed_inst: &Expr, i: &Nat, e: &Expr) -> Res<Expr> {
    let found =
        lean_calls::lean::meta::whnf::whnf_until(m, packed_inst.clone(), INST_CCPO_PPROD.get())?;
    if let Some(inst) = found.get().cloned() {
        let Some(a) = slean_meta::expr_match::safe::app_args(&inst, INST_CCPO_PPROD.get(), 4)
        else {
            return throw(
                m,
                c(of_str("mkAdmProj: unexpected instance "), of_expr(&inst)),
            );
        };
        let (alpha, beta, inst_a, inst_b) =
            (a[0].clone(), a[1].clone(), a[2].clone(), a[3].clone());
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
        let i1 = Nat::from_u64(i.to_u64().unwrap_or(u64::MAX).saturating_sub(1));
        let e2 = mk_adm_proj(m, &inst_b, &i1, e)?;
        return app_opt(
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
        );
    }
    if !i.is_zero() {
        crate::sym_m::lean_panic(
            "PANIC at _private.Lean.Elab.PreDefinition.PartialFixpoint.Induction.0.Lean.Elab.PartialFixpoint.mkAdmProj Lean.Elab.PreDefinition.PartialFixpoint.Induction:33:4: assertion violation: i == 0\n    ",
        );
    }
    Ok(e.clone())
}

/// `CCPOProdProjs n inst`: the component instances of a packed `CCPO` instance.
pub fn ccpo_prod_projs(n: &Nat, inst: &Expr) -> LArray<Expr> {
    let n = n
        .to_u64()
        .map_or(usize::MAX, |v| usize::try_from(v).unwrap_or(usize::MAX));
    let mut insts = vec![inst.clone()];
    while insts.len() < n {
        let last = insts.last().cloned().expect("non-empty");
        let Some(a) = slean_meta::expr_match::safe::app_args(&last, INST_CCPO_PPROD.get(), 4)
        else {
            let s = lean_calls::lean::expr::dbg_to_string(&last)
                .as_str()
                .to_string();
            crate::sym_m::lean_panic(&format!(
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
                let a = lean_calls::lean::core_m::mk_arrow(m.inner_mut(), l, r)?;
                mk_forall_fvars(m, ts, a)
            }
            1 => {
                let a = lean_calls::lean::core_m::mk_arrow(m.inner_mut(), r, l)?;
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
                crate::sym_m::lean_panic("Error: index out of bounds");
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
                lean_calls::lean::expr::beta(fi.clone(), ts_arr),
            );
            for t in ts.iter().rev() {
                let ty = m.infer_type(proof.clone())?;
                let Some(a) = slean_meta::expr_match::safe::app_args(&ty, IS_MEET.get(), 5) else {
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
            crate::sym_m::lean_panic("Error: index out of bounds");
            crate::elab::pre_definition::util::expr_default()
        }
    };
    let n = pred_types.len();
    for j in (0..n.saturating_sub(1)).rev() {
        let ty2 = m.infer_type(proof.clone())?;
        let Some(a2) = slean_meta::expr_match::safe::app_args(&ty2, IS_MEET.get(), 5) else {
            return not_meet(m, &ty2);
        };
        let cj = get_bang(&component_proofs, j);
        let ty1 = m.infer_type(cj.clone())?;
        let Some(a1) = slean_meta::expr_match::safe::app_args(&ty1, IS_MEET.get(), 5) else {
            return not_meet(m, &ty1);
        };
        let tail =
            |xs: &[Expr]| LArray::from_vec(xs.get(j..).map(|s| s.to_vec()).unwrap_or_default());
        let sub_x = lean_calls::lean::meta::p_prod_n::mk(
            m,
            lean_types::lean::level::Level::zero(),
            tail(pred_vars),
        )?;
        let sub_y = lean_calls::lean::meta::p_prod_n::mk(
            m,
            lean_types::lean::level::Level::zero(),
            tail(f_insts),
        )?;
        let sub_w = lean_calls::lean::meta::p_prod_n::mk(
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
                crate::sym_m::lean_panic("Error: index out of bounds");
                (
                    Vec::new(),
                    crate::elab::pre_definition::util::expr_default(),
                )
            }
        };
        let mut inst = lean_calls::lean::meta::app_builder::mk_app_m(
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
pub fn entry_mk_adm_and(
    m: &mut MetaM<'_>,
    alpha: Expr,
    inst: Expr,
    adm1: Expr,
    adm2: Expr,
) -> Res<Expr> {
    mk_adm_and(m, &alpha, &inst, &adm1, &adm2)
}

/// `mkAdmProj packedInst i e`.
pub fn entry_mk_adm_proj(m: &mut MetaM<'_>, packed_inst: Expr, i: &Nat, e: Expr) -> Res<Expr> {
    mk_adm_proj(m, &packed_inst, i, &e)
}

/// `CCPOProdProjs n inst`.
pub fn entry_ccpo_prod_projs(n: &Nat, inst: Expr) -> LArray<Expr> {
    ccpo_prod_projs(n, &inst)
}

/// `unfoldPredRel predType lhs rhs fixpointType reducePremise`.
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
pub fn entry_number_names(n: Nat, base: lean_obj::LString) -> LArray<Name> {
    number_names(&n, base.as_str())
}

/// `mkIsMeetProof predTypes predVars wComponents fInsts fixpointTypes`.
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
    use lean_containers::Key;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    let Some(info) = crate::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env, name)
    else {
        return throw(
            m,
            c(
                slean_core::rt::message::of_name(name),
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
                slean_core::rt::message::of_name(name),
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
            crate::sym_m::lean_panic("Error: index out of bounds");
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
            crate::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    }
}

/// `isInductName env name`: a reserved name of a (co)induction principle of a fixpoint.
pub fn is_induct_name(env: &lean_types::lean::environment::LeanEnvironment, name: &Name) -> bool {
    use lean_containers::Key;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    let NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    let find =
        || crate::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env.clone(), p);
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
    use lean_containers::Key;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    let Some(info) =
        crate::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env.clone(), name)
    else {
        return false;
    };
    if !name.key_eq(&first_decl_name(&info)) {
        return false;
    }
    let Some(defn) = lean_calls::lean::environment::environment_find_q_(
        env.clone(),
        info.decl_name_non_rec().clone(),
        false,
    )
    .get()
    .cloned() else {
        return false;
    };
    if !lean_calls::lean::declaration::has_value(&defn, false) {
        crate::sym_m::lean_panic(&format!(
            "PANIC at {IS_OPTION_FIXPOINT} Lean.Elab.PreDefinition.PartialFixpoint.Induction:430:2: assertion violation: defnInfo.hasValue\n  "
        ));
        return false;
    }
    let mut value = lean_calls::lean::declaration::value_bang(&defn, false);
    while let ExprView::Lam { body, .. } = value.view() {
        let b = body.clone();
        value = b;
    }
    let (h, xs) = crate::expr_match::safe::spine(&value);
    let Some(a) =
        crate::expr_match::safe::app_of(&h, &xs, LEAN_ORDER_FIX.get(), 4).map(|a| a.to_vec())
    else {
        let s = lean_calls::lean::expr::dbg_to_string(&value);
        crate::sym_m::lean_panic(&format!(
            "PANIC at {IS_OPTION_FIXPOINT} Lean.Elab.PreDefinition.PartialFixpoint.Induction:433:48: isOptionFixpoint: unexpected value {}",
            s.as_str()
        ));
        return false;
    };
    let insts = ccpo_prod_projs(&Nat::from_u64(info.decl_names().len() as u64), &a[1]);
    for inst in insts.iter() {
        let mut inst = inst.clone();
        while lean_calls::lean::expr::is_app_of_arity(&inst, INST_CCPO_PI.get(), Nat::small(3)) {
            let arg = lean_calls::lean::expr::app_arg_bang(&inst);
            let ExprView::Lam { body, .. } = arg.view() else {
                return false;
            };
            let b = body.clone();
            inst = b;
        }
        if !lean_calls::lean::expr::is_app_of_arity(&inst, INST_CCPO_OPTION.get(), Nat::small(1)) {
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
    use lean_containers::Key;
    use lean_types::init::prelude::NameView;
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfoApi;
    let NameView::Str { pre: p, str: s } = name.view() else {
        return false;
    };
    match s.as_str() {
        "partial_correctness" => is_option_fixpoint(env, p),
        "mutual_partial_correctness" => {
            match crate::elab::pre_definition::partial_fixpoint::eqns::eqn_info_find(env.clone(), p)
            {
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
pub fn entry_is_option_fixpoint(
    env: lean_types::lean::environment::LeanEnvironment,
    name: Name,
) -> bool {
    is_option_fixpoint(&env, &name)
}

/// `isPartialCorrectnessName env name`.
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
    use lean_types::lean::declaration::ConstantInfoView;
    use slean_core::rt::core_m::CoreOps;
    let env = m.inner().env();
    match lean_calls::lean::environment::environment_find_q_(env, n.clone(), false)
        .get()
        .cloned()
    {
        Some(info) if matches!(info.view(), ConstantInfoView::DefnInfo { .. }) => Ok(info),
        _ => throw(
            m,
            c(
                c(
                    of_str("`"),
                    lean_calls::lean::message::of_const_name(n.clone(), false),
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
    let (h, xs) = crate::expr_match::safe::spine(body);
    let Some(a) =
        crate::expr_match::safe::app_of(&h, &xs, PARTIAL_ORDER_REL.get(), 4).map(|a| a.to_vec())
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
    let pred_types = lean_calls::lean::meta::p_prod_n::unpack(m, alpha, n.clone())?;
    let pt = pred_types.clone();
    slean_core::rt::trace::trace(m, TRACE_PF_INDUCTION.get(), || {
        c(
            of_str("predTypes: "),
            slean_core::rt::message::of_array_expr(&pt),
        )
    })?;
    let mut out = Vec::with_capacity(names.len());
    for i in 0..names.len() {
        let ni = Nat::from_u64(i as u64);
        let l = lean_calls::lean::meta::p_prod_n::proj_m(m, &n, &ni, lhs.clone())?;
        let l = lean_calls::lean::meta::p_prod_n::reduce_projs(m, l)?;
        let r = lean_calls::lean::meta::p_prod_n::proj_m(m, &n, &ni, rhs.clone())?;
        let pred_type = match pred_types.get(i) {
            Some(t) => t.clone(),
            None => {
                crate::sym_m::lean_panic("Error: index out of bounds");
                lean_calls::lean::expr::INST_INHABITED_EXPR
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
pub fn entry_unfold_pred_rel_mutual(
    m: &mut MetaM<'_>,
    info: lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo,
    body: Expr,
    reduce_conclusion: bool,
) -> Res<LArray<Expr>> {
    unfold_pred_rel_mutual(m, &info, &body, reduce_conclusion)
}
