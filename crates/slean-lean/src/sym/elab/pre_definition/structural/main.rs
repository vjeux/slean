//! Port of `elimMutualRecursion`, `inferRecArgPos` and `withRecFunsAsAxioms` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/Structural/Main.lean` (Copyright (c) 2021 Microsoft
//! Corporation, Apache 2.0): a structurally recursive group compiled to `.brecOn` applications.
//! `structuralRecursion` and `reportTermMeasure` (the `TermElabM` driver, delaboration and
//! suggestions) stay Lean's.

use super::b_rec_on::{
    caught, get_app, infer_brec_on_f_types, lambda_telescope, map_m_with, mk_app_n, mk_brec_on_app,
    mk_brec_on_const, mk_brec_on_f, mk_brec_on_motive, mk_lambda_fvars, throw,
};
use super::rec_arg_info::{get_bang, indices_and_rec_arg_pos};
use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{MessageData, indent_expr, of_expr, of_str};
use crate::core::rt::trace::trace;
use crate::meta::basic::MetaOps;
use crate::meta::structural_find_rec_arg::{find_rec_arg_candidates, try_candidates};
use crate::sym::elab::pre_definition::util::{
    NatExt, array_repr, expr_default, get_const_info_induct,
};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi};
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::elab::pre_definition::structural::ind_group_info::IndGroupInstApi;
use lean_types::lean::elab::pre_definition::structural::rec_arg_info::{RecArgInfo, RecArgInfoApi};
use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    ELAB_DEFINITION_STRUCTURAL = "Elab.definition.structural",
    UNDERSCORE_F = "_f",
    FUN_TYPE = "funType",
}

fn cls() -> &'static Name {
    ELAB_DEFINITION_STRUCTURAL.get()
}

fn c(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

fn list_msg(xs: Vec<MessageData>) -> MessageData {
    let l = xs
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l));
    crate::data::vocab::message::message_of_list(l)
}

fn exprs_msg(xs: &[Expr]) -> MessageData {
    list_msg(xs.iter().map(of_expr).collect())
}

fn nat_msg(n: &Nat) -> MessageData {
    crate::sym::elab::pre_definition::util::nat_msg(n)
}

/// `toMessageData positions` (`Array (Array Nat)` as nested lists).
fn positions_msg(p: &LArray<LArray<Nat>>) -> MessageData {
    list_msg(
        p.iter()
            .map(|inner| list_msg(inner.iter().map(nat_msg).collect()))
            .collect(),
    )
}

/// `withRecFunsAsAxioms preDefs k`: `k` with the functions added as axioms, the environment
/// restored afterwards (`withoutModifyingEnv`: `withEnv (← getEnv).unlockAsync`, restoring the
/// saved environment also on errors).
pub fn with_rec_funs_as_axioms<R>(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    k: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    let env = m.inner().env();
    let unlocked = crate::env::environment::unlock_async(env.clone());
    let saved = m.inner().env();
    crate::meta::imports::meta_modify_env(m, |_| unlocked);
    let r = (|| -> Res<R> {
        for p in pre_defs {
            crate::elab::pre_definition::basic::add_as_axiom(
                m,
                slean_version::if_else_ge_4_37!({ (*p).clone() } else { p }),
            )?;
        }
        k(m)
    })();
    crate::meta::imports::meta_modify_env(m, |_| saved);
    r
}

/// `Positions.groupAndSort (·.indIdx) recArgInfos (Array.range n)`.
fn group_and_sort(infos: &[RecArgInfo], n: usize) -> LArray<LArray<Nat>> {
    let positions: Vec<Vec<usize>> = (0..n)
        .map(|y| {
            (0..infos.len())
                .filter(|&i| infos[i].ind_idx().to_usize() == Some(y))
                .collect()
        })
        .collect();
    let mut flat: Vec<usize> = positions.iter().flatten().copied().collect();
    flat.sort_unstable();
    if flat != (0..infos.len()).collect::<Vec<_>>() {
        crate::sym::sym_m::lean_panic(
            "PANIC at Lean.Elab.Structural.Positions.groupAndSort Lean.Elab.PreDefinition.Structural.Basic:63:2: assertion violation: Array.range xs.size == positions.flatten.qsort Nat.blt\n  ",
        );
    }
    LArray::from_vec(
        positions
            .into_iter()
            .map(|p| LArray::from_vec(p.into_iter().map(|i| Nat::from_u64(i as u64)).collect()))
            .collect(),
    )
}

fn perm_bang(perms: &FixedParamPerms, i: usize) -> LArray<lean_types::Option<Nat>> {
    match perms.perms().get(i) {
        Some(p) => p.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            LArray::from_vec(Vec::new())
        }
    }
}

fn pre_def_bang(pre_defs: &[PreDefinition], i: usize) -> PreDefinition {
    match pre_defs.get(i) {
        Some(p) => p.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            crate::lean_globals::lean::elab::pre_definition::basic::INST_INHABITED_PRE_DEFINITION
                .get()
                .default()
                .clone()
        }
    }
}

slean_version::if_ge_4_37! {
    lean_obj::import! {
        /// `elimMutualRecursion preDefs fixedParamPerms xs recArgInfos` (private): v4.37's compiled
        /// original (its port is held there).
        fn elim_mutual_recursion_v437(m: &mut MetaM<'_>, pre_defs0: LArray<PreDefinition>, fixed_param_perms1: FixedParamPerms, xs2: LArray<Expr>, rec_arg_infos3: LArray<RecArgInfo>) -> core::result::Result<LArray<PreDefinition>, lean_types::lean::exception::Exception> = "l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion"(pre_defs0, fixed_param_perms1, xs2, rec_arg_infos3, m..4);
    }
}

/// `elimMutualRecursion preDefs fixedParamPerms xs recArgInfos`: the functions' new, non
/// recursive values.
#[allow(unreachable_code)]
pub fn elim_mutual_recursion(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    fixed_param_perms: &FixedParamPerms,
    xs: &[Expr],
    rec_arg_infos: &[RecArgInfo],
) -> Res<Vec<PreDefinition>> {
    // spec 036 FR4: `elimMutualRecursion` is held on v4.37 (its source changed): Rust callers reach
    // the compiled original.
    slean_version::if_ge_4_37! {
        return elim_mutual_recursion_v437(
            m,
            LArray::from_vec(pre_defs.to_vec()),
            fixed_param_perms.clone(),
            LArray::from_vec(xs.to_vec()),
            LArray::from_vec(rec_arg_infos.to_vec()),
        )
        .map(|a| a.iter().cloned().collect());
    }
    let xs_arr = LArray::from_vec(xs.to_vec());
    let mut values = Vec::with_capacity(pre_defs.len());
    for (i, p) in pre_defs.iter().enumerate() {
        values.push(crate::meta::fixed_params::perm_instantiate_lambda(
            m,
            perm_bang(fixed_param_perms, i),
            p.value().clone(),
            xs_arr.clone(),
        )?);
    }
    let mut fn_types = Vec::with_capacity(pre_defs.len());
    for (i, p) in pre_defs.iter().enumerate() {
        fn_types.push(crate::meta::fixed_params::perm_instantiate_forall(
            m,
            perm_bang(fixed_param_perms, i),
            p.r#type().clone(),
            xs_arr.clone(),
        )?);
    }
    let info0 = match rec_arg_infos.first() {
        Some(r) => r.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            crate::lean_globals::lean::elab::pre_definition::structural::rec_arg_info::INST_INHABITED_REC_ARG_INFO.get().default().clone()
        }
    };
    let ind_name0 = match info0.ind_group_inst().to_ind_group_info().all().get(0) {
        Some(n) => n.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    };
    let ind_info = get_const_info_induct(m, &ind_name0)?;
    let num_type_formers = ind_info.all().len() + ind_info.num_nested().to_usize().unwrap_or(0);
    let positions = group_and_sort(rec_arg_infos, num_type_formers);
    let ind_name = ind_info.to_constant_val().name().clone();
    {
        let (n, p) = (ind_name.clone(), positions.clone());
        trace(m, cls(), || {
            c(
                c(
                    c(
                        of_str("assignments of type formers of "),
                        crate::data::vocab::message::message_of_name(n.clone()),
                    ),
                    of_str(" to functions: "),
                ),
                positions_msg(&p),
            )
        })?;
    }
    let is_ind_pred =
        crate::meta::basic_misc::exports::is_inductive_predicate(m, ind_name.clone())?;
    let body = |m: &mut MetaM<'_>,
                fun_types: Vec<Expr>,
                motives: Vec<Expr>|
     -> Res<Vec<PreDefinition>> {
        {
            let (ft, mo) = (fun_types.clone(), motives.clone());
            trace(m, cls(), || {
                c(
                    c(
                        c(of_str("funTypes: "), exprs_msg(&ft)),
                        of_str(", motives: "),
                    ),
                    exprs_msg(&mo),
                )
            })?;
        }
        let brec_on_const = mk_brec_on_const(m, rec_arg_infos, &positions, &motives, is_ind_pred)?;
        let bc = |n: &Nat| brec_on_const.get(n);
        let f_types = infer_brec_on_f_types(m, rec_arg_infos, &positions, &bc)?;
        {
            let ft = f_types.clone();
            trace(m, cls(), || c(of_str("FTypes: "), exprs_msg(&ft)))?;
        }
        let mut f_args = Vec::with_capacity(rec_arg_infos.len());
        for (idx, r) in rec_arg_infos.iter().enumerate() {
            let value = get_bang(&values, idx);
            let f_type = get_bang(&f_types, idx);
            if is_ind_pred {
                let params: Vec<Expr> = get_app(&brec_on_const.get(&Nat::small(0))).1;
                let p = with_rec_funs_as_axioms(m, pre_defs, |m| {
                    crate::elab::pre_definition::structural::ind_pred::mk_ind_pred_b_rec_on_f(
                        m,
                        LArray::from_vec(rec_arg_infos.to_vec()),
                        positions.clone(),
                        r.clone(),
                        value.clone(),
                        f_type.clone(),
                        LArray::from_vec(params),
                    )
                })?;
                let (f_arg, matchers) = (p.fst().clone(), p.snd().clone());
                // `matchers.forM (·)`: each recorded `MetaM Unit` action, in order.
                for action in matchers.iter() {
                    lean_obj::closure::Closure::from_obj(action.clone())
                        .call(m, Vec::new())
                        .map_err(Exception::from_obj)?;
                }
                f_args.push(f_arg);
            } else {
                f_args.push(with_rec_funs_as_axioms(m, pre_defs, |m| {
                    mk_brec_on_f(m, rec_arg_infos, &positions, r, &value, &f_type)
                })?);
            }
        }
        {
            let fa = f_args.clone();
            trace(m, cls(), || c(of_str("FArgs: "), exprs_msg(&fa)))?;
        }
        let f_args = if is_ind_pred {
            f_args
        } else {
            let p0 = pre_def_bang(pre_defs, 0);
            let lps: Vec<Name> = p0.level_params().iter().cloned().collect();
            let us = lps.iter().rev().fold(lean_types::List::nil(), |l, n| {
                lean_types::List::cons(lean_types::lean::level::Level::param(n.clone()), l)
            });
            let mut out = Vec::with_capacity(f_args.len());
            for (idx, f_arg) in f_args.iter().enumerate() {
                let p = pre_def_bang(pre_defs, idx);
                let f_name = slean_init::core_data::init::prelude::name_append(
                    p.decl_name().clone(),
                    UNDERSCORE_F.get().clone(),
                );
                let lam = mk_lambda_fvars(m, xs, f_arg.clone())?;
                let f_value = crate::elab::pre_definition::basic::erase_rec_app_syntax_expr(
                    m.inner_mut(),
                    lam,
                )?;
                let ty = m.infer_type(f_value.clone())?;
                let f_type = crate::meta::let_to_have::exports::let_to_have(m, ty)?;
                let env = m.inner().env();
                let f_height = crate::env::environment::get_max_height(env, f_value.clone());
                let safety = if {
                    use lean_types::lean::elab::decl_modifiers::ModifiersApi;
                    p.modifiers().is_unsafe()
                } {
                    lean_types::lean::declaration::DefinitionSafety::Unsafe
                } else {
                    lean_types::lean::declaration::DefinitionSafety::Safe
                };
                use lean_types::lean::declaration::{
                    ConstantVal, ConstantValApi, Declaration, DeclarationApi, DefinitionVal,
                    DefinitionValApi, ReducibilityHints, ReducibilityHintsApi,
                };
                let decl = Declaration::defn_decl(DefinitionVal::mk(
                    ConstantVal::mk(f_name.clone(), p.level_params().clone(), f_type),
                    f_value,
                    ReducibilityHints::abbrev(),
                    safety,
                    lean_types::List::cons(f_name.clone(), lean_types::List::nil()),
                ));
                crate::env::add_decl::add_decl(m.inner_mut(), decl, false)?;
                let (fname2, h) = (f_name.clone(), f_height);
                crate::meta::imports::meta_modify_env(m, move |e| {
                    crate::env::environment::set_def_height_override(e, fname2, h)
                });
                // `setReducibleAttribute fName` (`setReducibilityStatus fName .reducible`).
                let fname3 = f_name.clone();
                crate::meta::imports::meta_modify_env(m, move |e| {
                    crate::env::reducibility_attrs::set_reducibility_status_core(
                        e,
                        fname3,
                        lean_types::lean::reducibility_attrs::ReducibilityStatus::from_repr(0),
                        lean_types::lean::attributes::AttributeKind::from_repr(0),
                        Name::anonymous(),
                    )
                });
                out.push(mk_app_n(Expr::r#const(f_name, us.clone()), xs));
            }
            out
        };
        let brec_on = brec_on_const.get(&Nat::small(0));
        let num_indices = ind_info.num_indices().to_usize().unwrap_or(0);
        let dflt = expr_default();
        let brec_on = mk_app_n(brec_on, &vec![dflt; num_indices + 1]);
        let packed_f_types: Vec<Expr> = crate::meta::infer_type::exports::infer_argument_types_n(
            m,
            Nat::from_u64(positions.len() as u64),
            brec_on,
        )?
        .iter()
        .cloned()
        .collect();
        let packed_f_args = map_m_with(m, &positions, &packed_f_types, &f_args, |m, y, es| {
            crate::meta::prod_n::exports::mk_lambdas(m, y.clone(), LArray::from_vec(es))
        })?;
        {
            let pf = packed_f_args.clone();
            trace(m, cls(), || c(of_str("packedFArgs: "), exprs_msg(&pf)))?;
        }
        let mut values_new = Vec::with_capacity(values.len());
        for (i, (r, v)) in rec_arg_infos.iter().zip(values.iter()).enumerate() {
            values_new.push(mk_brec_on_app(
                m,
                &positions,
                i,
                &bc,
                &packed_f_args,
                &fun_types,
                r,
                v,
            )?);
        }
        let mut values_new2 = Vec::with_capacity(values_new.len());
        for (i, (value, value_new)) in values.iter().zip(values_new.iter()).enumerate() {
            let perm = perm_bang(fixed_param_perms, i);
            let vn = value_new.clone();
            values_new2.push(lambda_telescope(m, value.clone(), |m, ys, _| {
                let all = crate::meta::fixed_params::perm_build_args_as::<Expr>(
                    perm.clone(),
                    &LArray::from_vec(xs.to_vec()),
                    LArray::from_vec(ys.to_vec()),
                );
                let all: Vec<Expr> = all.iter().cloned().collect();
                let body =
                    crate::data::vocab::expr2::beta(vn.clone(), LArray::from_vec(ys.to_vec()));
                mk_lambda_fvars(m, &all, body)
            })?);
        }
        Ok(pre_defs
            .iter()
            .zip(values_new2)
            .map(|(p, v)| p.clone().with_value(v))
            .collect())
    };
    if is_ind_pred {
        let k = |m: &mut MetaM<'_>, fun_types: Vec<Expr>| -> Res<Vec<PreDefinition>> {
            let mut motives = Vec::with_capacity(rec_arg_infos.len());
            for (idx, r) in rec_arg_infos.iter().enumerate() {
                motives.push(
                    crate::elab::pre_definition::structural::ind_pred::mk_ind_pred_b_rec_on_motive(
                        m,
                        r.clone(),
                        get_bang(&values, idx),
                        get_bang(&fun_types, idx),
                    )?,
                );
            }
            body(m, fun_types, motives)
        };
        with_fun_types(m, &values, k)
    } else {
        let mut motives = Vec::with_capacity(rec_arg_infos.len());
        for (idx, r) in rec_arg_infos.iter().enumerate() {
            motives.push(mk_brec_on_motive(
                m,
                r,
                &get_bang(&values, idx),
                &get_bang(&fn_types, idx),
            )?);
        }
        body(m, Vec::new(), motives)
    }
}

/// `withFunTypes values k` (`Structural/IndPred.lean`): `k` on `let`-bound local definitions
/// `funType_i := fun xs => type` of the functions' (head-beta reduced) body types.
fn with_fun_types<R>(
    m: &mut MetaM<'_>,
    values: &[Expr],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>,
) -> Res<R> {
    fn go<R, K: FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>>(
        m: &mut MetaM<'_>,
        values: &[Expr],
        i: usize,
        mut res: Vec<Expr>,
        k: K,
    ) -> Res<R> {
        if i >= values.len() {
            return k(m, res);
        }
        lambda_telescope(m, values[i].clone(), move |m, xs, value| {
            let ty = m.infer_type(value)?;
            let ty = crate::data::vocab::expr2::head_beta(ty);
            let fun_type = mk_lambda_fvars(m, xs, ty)?;
            let name = slean_init::core_data::init::meta::defs::name_append_index_after(
                FUN_TYPE.get().clone(),
                Nat::from_u64((i + 1) as u64),
            );
            let fty = m.infer_type(fun_type.clone())?;
            m.with_let_decl(name, fty, fun_type, false, 0, move |m, ft| {
                res.push(ft);
                go(m, values, i + 1, res, k)
            })
        })
    }
    go(m, values, 0, Vec::new(), k)
}

/// `FixedParamPerm.forallTelescope perm type k` (`FixedParams.lean`'s `forallTelescopeImpl`):
/// `k` on the fixed parameters of `type`, in the order the permutation gives them.
pub(crate) fn fixed_forall_telescope<R>(
    m: &mut MetaM<'_>,
    perm: &LArray<lean_types::Option<Nat>>,
    ty: Expr,
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>,
) -> Res<R> {
    const GO: &str = "PANIC at _private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.forallTelescopeImpl.go Lean.Elab.PreDefinition.FixedParams";
    fn go<R, K: FnOnce(&mut MetaM<'_>, Vec<Expr>) -> Res<R>>(
        m: &mut MetaM<'_>,
        perm: &LArray<lean_types::Option<Nat>>,
        i: usize,
        ty: Expr,
        mut xs: Vec<Expr>,
        k: K,
    ) -> Res<R> {
        match perm.get(i).map(|o| o.get().cloned()) {
            Some(Some(fixed_param_idx)) => m.forall_telescope_reducing_aux(ty, Some(1), true, false, move |m, xs2, ty2| {
                if xs2.len() != 1 {
                    crate::sym::sym_m::lean_panic(&format!("{GO}:322:8: assertion violation: xs'.size = 1\n        "));
                }
                let x = super::rec_arg_info::get_bang(xs2, 0);
                let xt = m.infer_type(x.clone())?;
                if crate::data::vocab::expr::has_loose_bvars(&xt) {
                    crate::sym::sym_m::lean_panic(&format!(
                        "{GO}:324:8: assertion violation: !( __do_lift._@.Lean.Elab.PreDefinition.FixedParams.75993854._hygCtx._hyg.102.0 ).hasLooseBVars\n        "
                    ));
                }
                let idx = fixed_param_idx.to_usize().unwrap_or(usize::MAX);
                if idx >= xs.len() {
                    crate::sym::sym_m::lean_panic(&format!("{GO}:325:8: assertion violation: fixedParamIdx < xs.size\n        "));
                }
                // `xs.set! fixedParamIdx x`.
                match xs.get_mut(idx) {
                    Some(slot) => *slot = x,
                    None => crate::sym::sym_m::lean_panic("Error: index out of bounds"),
                }
                go(m, perm, i + 1, ty2, xs, k)
            }),
            Some(None) => {
                let ty = m.whnf(ty)?;
                if !matches!(ty.view(), ExprView::ForallE { .. }) {
                    crate::sym::sym_m::lean_panic(&format!("{GO}:329:6: assertion violation: type.isForall\n      "));
                }
                let body = crate::data::vocab::expr::binding_body_bang(&ty);
                go(m, perm, i + 1, body, xs, k)
            }
            None => k(m, xs),
        }
    }
    let num_fixed = perm.iter().filter(|o| o.get().is_some()).count();
    go(
        m,
        perm,
        0,
        ty,
        vec![Expr::sort(lean_types::lean::level::Level::zero()); num_fixed],
        k,
    )
}

/// `inferRecArgPos preDefs termMeasure?s`: the recursive argument positions, the non recursive
/// definitions and the fixed parameters.
pub fn infer_rec_arg_pos(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    term_measure_qs: &[lean_types::Option<TerminationMeasure>],
) -> Res<(Vec<Nat>, Vec<PreDefinition>, FixedParamPerms)> {
    let fn_names: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
    let num_section_vars = pre_def_bang(pre_defs, 0).num_section_vars().clone();
    let pre_defs: Vec<PreDefinition> = with_rec_funs_as_axioms(m, pre_defs, |m| {
        let mut out = Vec::with_capacity(pre_defs.len());
        for p in pre_defs {
            let v = crate::elab::pre_definition::structural::preprocess::preprocess(
                m.inner_mut(),
                p.value().clone(),
                LArray::from_vec(fn_names.clone()),
                num_section_vars.clone(),
            )?;
            out.push(p.clone().with_value(v));
        }
        Ok(out)
    })?;
    let fixed_param_perms = with_rec_funs_as_axioms(m, &pre_defs, |m| {
        crate::meta::fixed_params::get_fixed_param_perms(m, LArray::from_vec(pre_defs.clone()))
    })?;
    let p0 = pre_def_bang(&pre_defs, 0);
    let perm0 = perm_bang(&fixed_param_perms, 0);
    let pre_defs2 = pre_defs.clone();
    let fpp = fixed_param_perms.clone();
    let names2 = fn_names.clone();
    let tms: Vec<_> = term_measure_qs.to_vec();
    // `fixedParamPerms.perms[0]!.forallTelescope preDefs[0]!.type fun xs => …`.
    fixed_forall_telescope(
        m,
        &perm0,
        p0.r#type().clone(),
        move |m: &mut MetaM<'_>,
              xs: Vec<Expr>|
              -> Res<(Vec<Nat>, Vec<PreDefinition>, FixedParamPerms)> {
            let xs_arr = LArray::from_vec(xs.clone());
            let mut values = Vec::with_capacity(pre_defs2.len());
            for (i, p) in pre_defs2.iter().enumerate() {
                values.push(crate::meta::fixed_params::perm_instantiate_lambda(
                    m,
                    perm_bang(&fpp, i),
                    p.value().clone(),
                    xs_arr.clone(),
                )?);
            }
            let candidates = with_rec_funs_as_axioms(m, &pre_defs2, |m| {
                find_rec_arg_candidates(m, &names2, &fpp, &xs, &values, &tms)
            })?;
            try_candidates(m, &names2, &xs, &values, &candidates, |m, rec_arg_infos| {
                let rec_arg_poss: Vec<Nat> = rec_arg_infos
                    .iter()
                    .map(|r| r.rec_arg_pos().clone())
                    .collect();
                {
                    let rp = rec_arg_poss.clone();
                    trace(m, cls(), || {
                        c(
                            of_str("Trying argument set "),
                            list_msg(rp.iter().map(nat_msg).collect()),
                        )
                    })?;
                }
                let to_erase_pos =
                    LArray::from_vec(rec_arg_infos.iter().map(indices_and_rec_arg_pos).collect());
                let t = crate::meta::fixed_params::perms_erase(
                    fpp.clone(),
                    xs_arr.clone(),
                    to_erase_pos,
                );
                let (fpp2, rest) = (t.fst().clone(), t.snd().clone());
                let (xs2, to_erase) = (rest.fst().clone(), rest.snd().clone());
                let rec_arg_infos: Vec<RecArgInfo> = rec_arg_infos
                    .iter()
                    .enumerate()
                    .map(|(i, r)| r.clone().with_fixed_param_perm(perm_bang(&fpp2, i)))
                    .collect();
                if xs2.len() != xs.len() {
                    {
                        let (a, b, e) = (xs.clone(), xs2.clone(), to_erase.clone());
                        trace(m, cls(), || {
                            c(
                                c(
                                    c(
                                        c(
                                            c(of_str("Reduced fixed params from "), exprs_msg(&a)),
                                            of_str(" to "),
                                        ),
                                        exprs_msg(&b.iter().cloned().collect::<Vec<_>>()),
                                    ),
                                    of_str(", erasing "),
                                ),
                                exprs_msg(
                                    &e.iter().map(|f| Expr::fvar(f.clone())).collect::<Vec<_>>(),
                                ),
                            )
                        })?;
                        let infos = LArray::from_vec(rec_arg_infos.clone());
                        trace(m, cls(), || {
                            let f = array_repr(
                            infos
                                .iter()
                                .map(|r| crate::derived::lean_elab_structural_inst_repr_rec_arg_info_repr(r.clone(), &Nat::small(0)))
                                .collect(),
                        );
                            c(
                                of_str("New recArgInfos "),
                                crate::data::vocab::message::message_of_format(f),
                            )
                        })?;
                    }
                    for r in &rec_arg_infos {
                        for ind_param in r.ind_group_inst().params().iter() {
                            for y in to_erase.iter() {
                                if crate::meta::expr_def_eq::expr_depends_on(m, ind_param, y)? {
                                    let is_fvar_of = matches!(ind_param.view(), ExprView::Fvar { fvar_id } if crate::derived::lean_inst_beq_fvar_id_beq(fvar_id, y));
                                    let msg = if is_fvar_of {
                                        c(
                                            c(
                                                of_str(
                                                    "its type is an inductive datatype and the datatype parameter",
                                                ),
                                                indent_expr(ind_param),
                                            ),
                                            of_str(
                                                "\nwhich cannot be fixed as it is an index or depends on an index, and indices cannot be fixed parameters when using structural recursion.",
                                            ),
                                        )
                                    } else {
                                        c(
                                            c(
                                                c(
                                                    c(
                                                        of_str(
                                                            "its type is an inductive datatype and the datatype parameter",
                                                        ),
                                                        indent_expr(ind_param),
                                                    ),
                                                    of_str("\ndepends on the function parameter"),
                                                ),
                                                indent_expr(&Expr::fvar(y.clone())),
                                            ),
                                            of_str(
                                                "\nwhich cannot be fixed as it is an index or depends on an index, and indices cannot be fixed parameters when using structural recursion.",
                                            ),
                                        )
                                    };
                                    return throw(m, msg);
                                }
                            }
                        }
                    }
                }
                // `withErasedFVars toErase`.
                let lctx = to_erase.iter().fold(m.lctx().clone(), |l, f| {
                    crate::data::vocab::local_context::erase(l, f)
                });
                let insts = m.local_instances().clone();
                let insts: Vec<_> = insts
                    .iter()
                    .filter(|li| {
                        use lean_types::lean::metavar_context::LocalInstanceApi;
                        let fv = crate::data::vocab::expr::fvar_id_bang(li.fvar());
                        !to_erase
                            .iter()
                            .any(|f| crate::derived::lean_inst_beq_fvar_id_beq(f, &fv))
                    })
                    .cloned()
                    .collect();
                let xs2v: Vec<Expr> = xs2.iter().cloned().collect();
                m.with_local_context(lctx, LArray::from_vec(insts), |m| {
                    let non_rec =
                        elim_mutual_recursion(m, &pre_defs2, &fpp2, &xs2v, &rec_arg_infos)?;
                    Ok((rec_arg_poss.clone(), non_rec, fpp2.clone()))
                })
            })
        },
    )
}

#[allow(dead_code)]
fn _uses(_: ConstantInfoView<'_>, _: bool) {
    let _ = caught;
}

// ----- C entries (the compiled signatures' argument forms)

/// `elimMutualRecursion preDefs fixedParamPerms xs recArgInfos`.
pub fn entry_elim_mutual_recursion(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    fixed_param_perms: FixedParamPerms,
    xs: LArray<Expr>,
    rec_arg_infos: LArray<RecArgInfo>,
) -> Res<LArray<PreDefinition>> {
    let p: Vec<_> = pre_defs.iter().cloned().collect();
    let x: Vec<_> = xs.iter().cloned().collect();
    let r: Vec<_> = rec_arg_infos.iter().cloned().collect();
    Ok(LArray::from_vec(elim_mutual_recursion(
        m,
        &p,
        &fixed_param_perms,
        &x,
        &r,
    )?))
}

/// `inferRecArgPos preDefs termMeasure?s`.
pub fn entry_infer_rec_arg_pos(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    term_measure_qs: LArray<lean_types::Option<TerminationMeasure>>,
) -> Res<lean_types::Prod<LArray<Nat>, lean_types::Prod<LArray<PreDefinition>, FixedParamPerms>>> {
    let p: Vec<_> = pre_defs.iter().cloned().collect();
    let t: Vec<_> = term_measure_qs.iter().cloned().collect();
    let (a, b, f) = infer_rec_arg_pos(m, &p, &t)?;
    Ok(lean_types::Prod::new(
        LArray::from_vec(a),
        lean_types::Prod::new(LArray::from_vec(b), f),
    ))
}

/// `structuralRecursion docCtx preDefs termMeasure?s`: the recursive block compiled to
/// `.brecOn`, added with its smart unfolding definitions and equation information.
pub fn structural_recursion(
    m: &mut lean_types::monad::TermM<'_>,
    doc_ctx: &lean_types::Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_defs: &[PreDefinition],
    term_measure_qs: &[lean_types::Option<TerminationMeasure>],
) -> Res<()> {
    // spec 036 FR4: `structuralRecursion` is held on v4.37 (its smart unfolding takes every
    // function's argument position there): Rust callers reach the compiled original.
    slean_version::if_ge_4_37! {
        return lean_calls::lean::elab::pre_definition::structural::main::structural_recursion( // lean-calls: spec 036 FR4 (v4.37 held)
            m,
            doc_ctx.clone(),
            LArray::from_vec(pre_defs.to_vec()),
            LArray::from_vec(term_measure_qs.to_vec()),
        )
        .map(drop);
    }
    #[allow(unreachable_code)]
    structural_recursion_v436(m, doc_ctx, pre_defs, term_measure_qs)
}

/// `structuralRecursion` as v4.36 has it.
#[allow(dead_code)]
fn structural_recursion_v436(
    m: &mut lean_types::monad::TermM<'_>,
    doc_ctx: &lean_types::Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_defs: &[PreDefinition],
    term_measure_qs: &[lean_types::Option<TerminationMeasure>],
) -> Res<()> {
    use lean_calls::lean::elab::pre_definition::basic as pb;
    let names: Vec<Name> = pre_defs.iter().map(|p| p.decl_name().clone()).collect();
    let names_list = names.iter().rev().fold(lean_types::List::nil(), |l, n| {
        lean_types::List::cons(n.clone(), l)
    });
    let (rec_arg_poss, pre_defs_non_rec, fpp) =
        infer_rec_arg_pos(m.inner_mut(), pre_defs, term_measure_qs)?;
    for (rec_arg_pos, pre_def) in rec_arg_poss.iter().zip(pre_defs.iter()) {
        crate::sym::elab::pre_definition::structural::main::report_term_measure(
            m.inner_mut(),
            pre_def.clone(),
            rec_arg_pos.clone(),
        )?;
    }
    for p in &pre_defs_non_rec {
        let p = crate::elab::pre_definition::basic::erase_rec_app_syntax(
            m.inner_mut().inner_mut(),
            p.clone(),
        )?;
        let r = slean_version::if_else_ge_4_36!({
            pb::add_non_rec(
                m,
                doc_ctx.clone(),
                p,
                false,
                names_list.clone(),
                true,
                false,
                true,
                true,
            )
        } else {
            pb::add_non_rec(
                m,
                doc_ctx.clone(),
                p,
                false,
                names_list.clone(),
                true,
                false,
                true,
            )
        });
        if let Err(ex) = r {
            let msg = crate::core::rt::message::of_str(
                "structural recursion failed, produced type incorrect term",
            );
            return Err(crate::sym::elab::pre_definition::util::prepend_error(
                ex, msg,
            ));
        }
    }
    let mut erased = Vec::with_capacity(pre_defs.len());
    for p in pre_defs {
        erased.push(crate::elab::pre_definition::basic::erase_rec_app_syntax(
            m.inner_mut().inner_mut(),
            p.clone(),
        )?);
    }
    crate::elab::pre_definition::basic::add_and_compile_partial_rec(
        m,
        doc_ctx.clone(),
        LArray::from_vec(erased.clone()),
    )?;
    let decl_names = LArray::from_vec(erased.iter().map(|p| p.decl_name().clone()).collect());
    for (pre_def, rec_arg_pos) in erased.iter().zip(rec_arg_poss.iter()) {
        let mut pre_def = pre_def.clone();
        if pre_def.kind() as u8 != 2
            && !crate::meta::infer_type::is_prop(m.inner_mut(), pre_def.r#type())?
        {
            pre_def = crate::elab::pre_definition::basic::abstract_nested_proofs(
                m.inner_mut(),
                pre_def,
                true,
            )?;
            crate::sym::elab::pre_definition::structural::eqns::register_eqns_info(
                m.inner_mut().inner_mut(),
                &pre_def,
                &decl_names,
                rec_arg_pos,
                &fpp,
            )?;
        }
        slean_version::if_lt_4_37! {
            crate::sym::elab::pre_definition::structural::smart_unfolding::add_smart_unfolding_def(
                m,
                doc_ctx.clone(),
                pre_def,
                rec_arg_pos.clone(),
            )?;
        }
    }
    for p in &erased {
        crate::meta::eqns::exports::save_eqn_affecting_options(
            m.inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    for p in &erased {
        crate::env::core_m_ops::core_enable_realizations_for_const(
            m.inner_mut().inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    crate::elab::pre_definition::basic::apply_attributes_of(
        m,
        &LArray::from_vec(pre_defs_non_rec),
        lean_types::lean::attributes::AttributeApplicationTime::from_repr(1),
    )?;
    Ok(())
}

/// `structuralRecursion docCtx preDefs termMeasure?s`.
pub fn entry_structural_recursion(
    m: &mut lean_types::monad::TermM<'_>,
    doc_ctx: lean_types::Prod<
        lean_types::lean::local_context::LocalContext,
        LArray<lean_types::lean::metavar_context::LocalInstance>,
    >,
    pre_defs: LArray<PreDefinition>,
    term_measure_qs: LArray<lean_types::Option<TerminationMeasure>>,
) -> Res<()> {
    let p: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    let t: Vec<lean_types::Option<TerminationMeasure>> = term_measure_qs.iter().cloned().collect();
    structural_recursion(m, &doc_ctx, &p, &t)
}

crate::name! {
    TERMINATION_BY_KIND = "Lean.Parser.Termination.terminationBy",
}

/// `reportTermMeasure preDef recArgPos`: with `termination_by?`, the `termination_by structural`
/// clause of the argument found, as a "Try this:" suggestion.
pub fn report_term_measure(m: &mut MetaM<'_>, pre_def: PreDefinition, rec_arg_pos: Nat) -> Res<()> {
    use lean_types::lean::elab::pre_definition::termination_hint::TerminationHintsApi;
    use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasureApi;
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    let term = pre_def.termination().clone();
    let Some(r) = term.termination_by_q_q().get().cloned() else {
        return Ok(());
    };
    let value = pre_def.value().clone();
    let pos = rec_arg_pos.to_usize();
    let f = super::b_rec_on::lambda_telescope(m, value.clone(), |m, xs, _| {
        let x = match pos.and_then(|p| xs.get(p)) {
            Some(x) => x.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                expr_default()
            }
        };
        super::b_rec_on::mk_lambda_fvars(m, xs, x)
    })?;
    let measure = TerminationMeasure::mk(lean_types::init::prelude::Syntax::missing(), true, f);
    let arity = super::b_rec_on::lambda_telescope(m, value, |_, xs, _| Ok(xs.len()))?;
    let stx = crate::sym::elab::pre_definition::termination_measure::entry_delab(
        m,
        &Nat::from_u64(arity as u64),
        term.extra_params().clone(),
        measure,
    )
    .map(lean_obj::retype::<_, lean_types::init::prelude::TSyntax>)?;
    let s = Suggestion::mk(
        SuggestionText::tsyntax(TERMINATION_BY_KIND.get().clone(), stx),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
        m.inner_mut(),
        r,
        s,
        lean_types::Option::none(),
        lean_obj::LString::new("Try this:"),
        lean_types::Option::none(),
        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
        crate::lean_globals::lean::message::NIL.get().clone(),
    )?;
    Ok(())
}
