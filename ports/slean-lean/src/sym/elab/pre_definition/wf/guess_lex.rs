//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/PreDefinition/WF/GuessLex.lean` (Copyright (c) 2023
//! Joachim Breitner, Apache 2.0): `guessLex`, the search for a lexicographic order of termination
//! measures: the recursive calls (`withRecApps`, `collectRecCalls`), the candidate measures, the
//! evaluation of calls by the decreasing tactic, the search (`solve`), the explanations and the
//! report of the inferred measure.

use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{lambda_telescope, mk_lambda_fvars};
use crate::sym::elab::pre_definition::util::{NatExt, Res, caught};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::elab::pre_definition::termination_measure::{
    TerminationMeasure, TerminationMeasureApi,
};
use lean_types::lean::elab::pre_definition::wf::guess_lex::{
    BasicMeasure, BasicMeasureApi, GuessLexRel, MutualMeasure, MutualMeasureView,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    NAT = "Nat",
    WF_REL = "WellFoundedRelation",
    SIZE_OF = "SizeOf",
    SIZE_OF_FN = "SizeOf.sizeOf",
    SIZE_OF_WF_REL = "sizeOfWFRel",
    WF_REL_REL = "WellFoundedRelation.rel",
    NOT = "Not",
    LT = "LT.lt",
    LE = "LE.le",
    GT = "GT.gt",
    GE = "GE.ge",
    EQ = "Eq",
    INST_LT_NAT = "instLTNat",
    INST_LE_NAT = "instLENat",
    PROD_MK = "Prod.mk",
}

fn cst(n: &Name, ls: Vec<Level>) -> Expr {
    let l = ls
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
    Expr::r#const(n.clone(), l)
}

fn perm_bang(fpp: &FixedParamPerms, i: usize) -> LArray<lean_types::Option<Nat>> {
    match fpp.perms().get(i) {
        Some(p) => p.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            LArray::from_vec(Vec::new())
        }
    }
}

fn names_bang(xss: &[LArray<Name>], i: usize) -> LArray<Name> {
    match xss.get(i) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            LArray::from_vec(Vec::new())
        }
    }
}

/// `originalVarNames preDef`: the names of the outermost lambdas of the value.
pub fn original_var_names(m: &mut MetaM<'_>, pre_def: &PreDefinition) -> Res<LArray<Name>> {
    lambda_telescope(m, pre_def.value().clone(), |m, xs, _| {
        let mut ns = Vec::with_capacity(xs.len());
        for x in xs {
            ns.push(crate::meta::meta_basic::exports::fvar_id_get_user_name(
                m,
                crate::data::vocab::expr::fvar_id_bang(x),
            )?);
        }
        Ok(LArray::from_vec(ns))
    })
}

/// `ParamWFRel`: what the `WellFoundedRelation` instance of a parameter's type means for the
/// measure `x`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ParamWFRel {
    /// The instance goes via `SizeOf`, so `x` is the same measure as `sizeOf x`.
    SizeOf,
    /// The type has its own instance (e.g. `String.Pos`), so `x` is a measure of its own.
    Custom,
    /// `x` cannot be a measure: there is no instance, or the type depends on other varying
    /// parameters (so `x` cannot be a component of a lexicographic measure).
    Unusable,
}

/// `paramWFRel args x`: the `WellFoundedRelation` instance of parameter `x`'s type classified,
/// given the varying `args`.
pub fn param_wf_rel(m: &mut MetaM<'_>, args: &[Expr], x: &Expr) -> Res<ParamWFRel> {
    let t = m.infer_type(x.clone())?;
    let ids: Vec<lean_types::lean::expr::FVarId> = args
        .iter()
        .filter_map(|a| match a.view() {
            ExprView::Fvar { fvar_id } => Some(fvar_id.clone()),
            _ => None,
        })
        .collect();
    let p = crate::sym::elab::pre_definition::util::fvar_set_pred(ids, false);
    if crate::data::vocab::expr2::has_any_fvar(t.clone(), p.into_obj()) {
        return Ok(ParamWFRel::Unusable);
    }
    let r = (|| -> Res<ParamWFRel> {
        let u = crate::meta::infer_type::exports::get_level(m, t.clone())?;
        let wfi = crate::meta::synth_instance::synth_instance(
            m,
            Expr::app(cst(WF_REL.get(), vec![u.clone()]), t.clone()),
            None,
        )?;
        let soi = crate::meta::synth_instance::synth_instance(
            m,
            Expr::app(cst(SIZE_OF.get(), vec![u.clone()]), t.clone()),
            None,
        )?;
        let rhs = Expr::app(
            Expr::app(cst(SIZE_OF_WF_REL.get(), vec![u]), t.clone()),
            soi,
        );
        Ok(if m.is_def_eq(wfi, rhs)? {
            ParamWFRel::SizeOf
        } else {
            ParamWFRel::Custom
        })
    })();
    match r {
        Ok(r) => Ok(r),
        Err(ex) if !caught(&ex) => Err(ex),
        Err(_) => Ok(ParamWFRel::Unusable),
    }
}

/// `withUserNames xs ns k`: `k` with the user names of the free variables `xs` set to `ns`.
fn with_user_names<R>(
    m: &mut MetaM<'_>,
    xs: &[Expr],
    ns: &LArray<Name>,
    k: impl FnOnce(&mut MetaM<'_>) -> Res<R>,
) -> Res<R> {
    let mut lctx = m.lctx().clone();
    for (x, n) in xs.iter().zip(ns.iter()) {
        lctx = crate::data::vocab::local_context::lctx_set_user_name(
            lctx,
            crate::data::vocab::expr::fvar_id_bang(x),
            n.clone(),
        );
    }
    m.with_lctx(lctx, k)
}

/// `simpleMeasures preDefs fixedParamPerms userVarNamess`: one measure per varying parameter
/// whose size is not a literal (`sizeOf x`, or `x` when that is the same), and, in a non-mutual
/// definition, also `x` compared by its type's own `WellFoundedRelation` instance when that one
/// does not go via `sizeOf` (as for `String.Pos`).
pub fn simple_measures(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    fpp: &FixedParamPerms,
    user_var_namess: &[LArray<Name>],
) -> Res<Vec<Vec<BasicMeasure>>> {
    let is_mutual = pre_defs.len() > 1;
    let mut out = Vec::with_capacity(pre_defs.len());
    for (fun_idx, pre_def) in pre_defs.iter().enumerate() {
        let perm = perm_bang(fpp, fun_idx);
        let names = names_bang(user_var_namess, fun_idx);
        let ms = lambda_telescope(m, pre_def.value().clone(), |m, params, _| {
            let params_arr = LArray::from_vec(params.to_vec());
            let xs: Vec<Expr> = crate::meta::fixed_params::perm_pick_varying_as(&perm, &params_arr)
                .iter()
                .cloned()
                .collect();
            with_user_names(m, &xs, &names, |m| {
                let mut ret = Vec::new();
                for x in &xs {
                    let so = crate::meta::app_builder::exports::mk_app_m(
                        m,
                        SIZE_OF_FN.get().clone(),
                        LArray::from_vec(vec![x.clone()]),
                    )?;
                    let size_of = m.whnf_d(so)?;
                    if matches!(size_of.view(), ExprView::Lit { .. }) {
                        continue;
                    }
                    let so2 = crate::meta::app_builder::exports::mk_app_m(
                        m,
                        SIZE_OF_FN.get().clone(),
                        LArray::from_vec(vec![x.clone()]),
                    )?;
                    let nat_fn = mk_lambda_fvars(m, params, so2)?;
                    let x_fn = mk_lambda_fvars(m, params, x.clone())?;
                    use lean_types::lean::elab::pre_definition::wf::guess_lex::MeasureCmp;
                    let mk = |f: Expr, cmp: MeasureCmp| {
                        let tm = TerminationMeasure::mk(
                            lean_types::init::prelude::Syntax::missing(),
                            false,
                            f,
                        );
                        BasicMeasure::mk(tm, cmp)
                    };
                    if is_mutual {
                        // Measures of different functions have to line up, so `sizeOf` is only
                        // omitted for `Nat` (at reducible transparency), and other relations are
                        // not used.
                        let t = m.infer_type(x.clone())?;
                        if m.with_reducible(|m| m.is_def_eq(t, cst(NAT.get(), vec![])))? {
                            ret.push(mk(x_fn, MeasureCmp::nat(nat_fn)));
                        } else {
                            ret.push(mk(nat_fn.clone(), MeasureCmp::nat(nat_fn)));
                        }
                    } else {
                        match param_wf_rel(m, &xs, x)? {
                            ParamWFRel::SizeOf => ret.push(mk(x_fn, MeasureCmp::nat(nat_fn))),
                            ParamWFRel::Custom => {
                                ret.push(mk(nat_fn.clone(), MeasureCmp::nat(nat_fn)));
                                ret.push(mk(x_fn, MeasureCmp::wf_rel()));
                            }
                            ParamWFRel::Unusable => {
                                ret.push(mk(nat_fn.clone(), MeasureCmp::nat(nat_fn)))
                            }
                        }
                    }
                }
                Ok(ret)
            })
        })?;
        out.push(ms);
    }
    Ok(out)
}

/// `isNatCmp e`: the sides of a comparison of natural numbers (`<`, `≤`, `>`, `≥`, under `¬`
/// swapped), at reducible transparency.
pub fn is_nat_cmp(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    m.with_reducible(|m| is_nat_cmp_go(m, e))
}

fn is_nat_cmp_go(m: &mut MetaM<'_>, e: &Expr) -> Res<Option<(Expr, Expr)>> {
    use crate::meta::expr_match::safe::app_args_m;
    if let Some(a) = app_args_m(m, e, NOT.get(), 1) {
        return Ok(is_nat_cmp(m, &a[0])?.map(|(x, y)| (y, x)));
    }
    let (alpha, e1, e2) = if let Some(a) = app_args_m(m, e, LT.get(), 4) {
        (a[0].clone(), a[2].clone(), a[3].clone())
    } else if let Some(a) = app_args_m(m, e, LE.get(), 4) {
        (a[0].clone(), a[2].clone(), a[3].clone())
    } else if let Some(a) = app_args_m(m, e, GT.get(), 4) {
        (a[0].clone(), a[3].clone(), a[2].clone())
    } else if let Some(a) = app_args_m(m, e, GE.get(), 4) {
        (a[0].clone(), a[3].clone(), a[2].clone())
    } else {
        return Ok(None);
    };
    if m.is_def_eq(alpha, cst(NAT.get(), vec![]))? {
        Ok(Some((e1, e2)))
    } else {
        Ok(None)
    }
}

/// `GuessLexRel.toNatRel r`: the relation on `Nat` that `r` stands for.
pub fn to_nat_rel(r: GuessLexRel) -> Expr {
    let nat = || cst(NAT.get(), vec![]);
    match r as u8 {
        0 => Expr::app(
            Expr::app(cst(LT.get(), vec![Level::zero()]), nat()),
            cst(INST_LT_NAT.get(), vec![]),
        ),
        1 => Expr::app(cst(EQ.get(), vec![Level::succ(Level::zero())]), nat()),
        2 => Expr::app(
            Expr::app(cst(LE.get(), vec![Level::zero()]), nat()),
            cst(INST_LE_NAT.get(), vec![]),
        ),
        _ => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Elab.WF.GuessLex.GuessLexRel.toNatRel Lean.Elab.PreDefinition.WF.GuessLex:457:15: unreachable code has been reached",
            );
            crate::sym::elab::pre_definition::util::expr_default()
        }
    }
}

/// `GuessLexRel.toWFRel α r`: the binary relation on `α` that `r` stands for, `<` by the
/// `WellFoundedRelation` instance of `α` (there is no `≤` for arbitrary relations).
pub fn to_wf_rel(m: &mut MetaM<'_>, alpha: &Expr, r: GuessLexRel) -> Res<Expr> {
    match r {
        GuessLexRel::Lt => crate::meta::app_builder::mk_app_opt_m(
            m,
            WF_REL_REL.get(),
            &[Some(alpha.clone()), None],
        ),
        GuessLexRel::Eq => {
            crate::meta::app_builder::mk_app_opt_m(m, EQ.get(), &[Some(alpha.clone())])
        }
        _ => {
            use lean_types::init::prelude::InhabitedApi as _;
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Elab.WF.GuessLex.GuessLexRel.toWFRel Lean.Elab.PreDefinition.WF.GuessLex:466:20: unreachable code has been reached",
            );
            Err(
                crate::lean_globals::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone(),
            )
        }
    }
}

/// `mkProdElem xs`: the right-nested tuple of `xs`.
pub fn mk_prod_elem(m: &mut MetaM<'_>, xs: &[Expr]) -> Res<Expr> {
    match xs.len() {
        0 => Ok(crate::sym::elab::pre_definition::util::expr_default()),
        1 => Ok(xs[0].clone()),
        n => {
            let mut p = xs[n - 1].clone();
            for x in xs[..n - 1].iter().rev() {
                p = crate::meta::app_builder::exports::mk_app_m(
                    m,
                    PROD_MK.get().clone(),
                    LArray::from_vec(vec![x.clone(), p]),
                )?;
            }
            Ok(p)
        }
    }
}

/// `toTerminationMeasures preDefs fixedParamPerms userVarNamess measuress solution`: the found
/// lexicographic measure of each function.
pub fn to_termination_measures(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    fpp: &FixedParamPerms,
    user_var_namess: &[LArray<Name>],
    measuress: &[LArray<BasicMeasure>],
    solution: &[MutualMeasure],
) -> Res<LArray<TerminationMeasure>> {
    let mut out = Vec::with_capacity(pre_defs.len());
    for (fun_idx, pre_def) in pre_defs.iter().enumerate() {
        let measures = match measuress.get(fun_idx) {
            Some(x) => x.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                LArray::from_vec(Vec::new())
            }
        };
        let perm = perm_bang(fpp, fun_idx);
        let names = names_bang(user_var_namess, fun_idx);
        let tm = lambda_telescope(m, pre_def.value().clone(), |m, params, _| {
            let params_arr = LArray::from_vec(params.to_vec());
            let xs: Vec<Expr> = crate::meta::fixed_params::perm_pick_varying_as(&perm, &params_arr)
                .iter()
                .cloned()
                .collect();
            with_user_names(m, &xs, &names, |m| {
                let mut args = Vec::with_capacity(solution.len());
                for s in solution {
                    args.push(match s.view() {
                        MutualMeasureView::Args { a0: tm_idxs } => {
                            let j = match tm_idxs.get(fun_idx) {
                                Some(j) => j.to_usize().unwrap_or(usize::MAX),
                                None => {
                                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                                    0
                                }
                            };
                            let f = match measures.get(j) {
                                Some(bm) => bm.to_termination_measure().r#fn().clone(),
                                None => {
                                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                                    crate::lean_globals::lean::elab::pre_definition::wf::guess_lex::INST_INHABITED_BASIC_MEASURE.get().default().to_termination_measure().r#fn().clone()
                                }
                            };
                            crate::data::vocab::expr2::beta(f, params_arr.clone())
                        }
                        MutualMeasureView::Func { a0: f_idx } => {
                            let one = f_idx.to_usize() == Some(fun_idx);
                            crate::data::vocab::expr::mk_nat_lit(Nat::small(if one { 1 } else { 0 }))
                        }
                        MutualMeasureView::_Phantom(..) => unreachable!(),
                    });
                }
                let body = mk_prod_elem(m, &args)?;
                let f = mk_lambda_fvars(m, params, body)?;
                Ok(TerminationMeasure::mk(
                    lean_types::init::prelude::Syntax::missing(),
                    false,
                    f,
                ))
            })
        })?;
        out.push(tm);
    }
    Ok(LArray::from_vec(out))
}

// ----- C entries (the compiled signatures' argument forms)

/// `originalVarNames preDef`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.originalVarNames", boxed)]
pub fn entry_original_var_names(m: &mut MetaM<'_>, pre_def: PreDefinition) -> Res<LArray<Name>> {
    original_var_names(m, &pre_def)
}

/// `simpleMeasures preDefs fixedParamPerms userVarNamess`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.simpleMeasures", boxed)]
pub fn entry_simple_measures(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    fpp: FixedParamPerms,
    user_var_namess: LArray<LArray<Name>>,
) -> Res<LArray<LArray<BasicMeasure>>> {
    let p: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    let u: Vec<LArray<Name>> = user_var_namess.iter().cloned().collect();
    let r = simple_measures(m, &p, &fpp, &u)?;
    Ok(LArray::from_vec(
        r.into_iter().map(LArray::from_vec).collect(),
    ))
}

/// `isNatCmp e`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.isNatCmp", boxed)]
pub fn entry_is_nat_cmp(
    m: &mut MetaM<'_>,
    e: Expr,
) -> Res<lean_types::Option<lean_types::Prod<Expr, Expr>>> {
    Ok(lean_types::Option::from_option(
        is_nat_cmp(m, &e)?.map(|(a, b)| lean_types::Prod::new(a, b)),
    ))
}

/// `GuessLexRel.toNatRel r`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.GuessLexRel.toNatRel", boxed, repr(x0 = u8))]
pub fn entry_to_nat_rel(r: GuessLexRel) -> Expr {
    to_nat_rel(r)
}

/// `mkProdElem xs`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.mkProdElem", boxed)]
pub fn entry_mk_prod_elem(m: &mut MetaM<'_>, xs: LArray<Expr>) -> Res<Expr> {
    let v: Vec<Expr> = xs.iter().cloned().collect();
    mk_prod_elem(m, &v)
}

/// `toTerminationMeasures preDefs fixedParamPerms userVarNamess measuress solution`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.toTerminationMeasures", boxed)]
pub fn entry_to_termination_measures(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    fpp: FixedParamPerms,
    user_var_namess: LArray<LArray<Name>>,
    measuress: &LArray<LArray<BasicMeasure>>,
    solution: LArray<MutualMeasure>,
) -> Res<LArray<TerminationMeasure>> {
    let p: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    let u: Vec<LArray<Name>> = user_var_namess.iter().cloned().collect();
    let ms: Vec<LArray<BasicMeasure>> = measuress.iter().cloned().collect();
    let s: Vec<MutualMeasure> = solution.iter().cloned().collect();
    to_termination_measures(m, &p, &fpp, &u, &ms, &s)
}

/// `SavedLocalContext.create`: the local context, local instances and `MetaM` state.
pub fn saved_local_context_create(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::elab::pre_definition::wf::guess_lex::SavedLocalContext> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        SavedLocalContext, SavedLocalContextApi,
    };
    let lctx = m.lctx().clone();
    let insts = m.local_instances().clone();
    let st = crate::meta::basic_state::exports::save_state(m)?;
    Ok(SavedLocalContext::mk(lctx, insts, st))
}

/// `RecCallWithContext.create ref caller params callee args`.
pub fn rec_call_with_context_create(
    m: &mut MetaM<'_>,
    r: lean_types::init::prelude::Syntax,
    caller: Nat,
    params: LArray<Expr>,
    callee: Nat,
    args: LArray<Expr>,
) -> Res<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        RecCallWithContext, RecCallWithContextApi,
    };
    let ctxt = saved_local_context_create(m)?;
    Ok(RecCallWithContext::mk(
        r, caller, params, callee, args, ctxt,
    ))
}

/// `filterSubsumed rcs`: the recursive calls without the duplicates whose context is no more
/// specific than another's (`Array.filterPairsM`).
pub fn filter_subsumed(
    rcs: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext>,
) -> LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        RecCallWithContextApi, SavedLocalContextApi,
    };
    let a: Vec<_> = rcs.iter().cloned().collect();
    let n = a.len();
    let arr_eq = |x: &LArray<Expr>, y: &LArray<Expr>| {
        x.len() == y.len()
            && x.iter()
                .zip(y.iter())
                .all(|(p, q)| slean_leanobj::expr_eq::expr_eqv(p, q))
    };
    let mut removed = vec![false; n];
    let empty = LArray::from_vec(Vec::new());
    for i in 0..n {
        for j in i + 1..n {
            if removed[i] || removed[j] {
                continue;
            }
            let (ri, rj) = (&a[i], &a[j]);
            let (mut keep_i, mut keep_j) = (true, true);
            if ri.caller() == rj.caller()
                && ri.callee() == rj.callee()
                && arr_eq(ri.params(), rj.params())
                && arr_eq(ri.args(), rj.args())
            {
                let lci = ri.ctxt().saved_local_context();
                let lcj = rj.ctxt().saved_local_context();
                if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                    lci, lcj, &empty,
                ) {
                    keep_j = false;
                } else if crate::data::vocab::local_context::odb_entries::is_sub_prefix_of(
                    lcj, lci, &empty,
                ) {
                    keep_i = false;
                }
            }
            if !keep_i {
                removed[i] = true;
            }
            if !keep_j {
                removed[j] = true;
            }
        }
    }
    LArray::from_vec(
        a.into_iter()
            .zip(removed)
            .filter(|(_, r)| !r)
            .map(|(x, _)| x)
            .collect(),
    )
}

/// `SavedLocalContext.create`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.SavedLocalContext.create", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn entry_saved_local_context_create(
    m: &mut MetaM<'_>,
) -> Res<lean_types::lean::elab::pre_definition::wf::guess_lex::SavedLocalContext> {
    saved_local_context_create(m)
}

/// `RecCallWithContext.create ref caller params callee args`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.RecCallWithContext.create", boxed, red_arg(x0, x1, x2, x3, x4, x5 borrowed, x6 borrowed, x8 borrowed, void), red_arg_boxed)]
pub fn entry_rec_call_with_context_create(
    m: &mut MetaM<'_>,
    r: lean_types::init::prelude::Syntax,
    caller: Nat,
    params: LArray<Expr>,
    callee: Nat,
    args: LArray<Expr>,
) -> Res<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext> {
    rec_call_with_context_create(m, r, caller, params, callee, args)
}

/// `filterSubsumed rcs`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.filterSubsumed", boxed)]
pub fn entry_filter_subsumed(
    rcs: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext>,
) -> LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext> {
    filter_subsumed(rcs)
}

/// `formatTable xss`: the rows aligned in columns, the first left-aligned, the others
/// right-aligned, one space apart.
pub fn format_table(xss: &[Vec<String>]) -> String {
    let len = |s: &str| s.chars().count();
    let mut col_widths: Vec<usize> = match xss.first() {
        Some(r) => vec![0; r.len()],
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Vec::new()
        }
    };
    let width = |w: &[usize], j: usize| -> usize {
        match w.get(j) {
            Some(v) => *v,
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                0
            }
        }
    };
    for row in xss {
        for (j, s) in row.iter().enumerate() {
            if len(s) > width(&col_widths, j) {
                if j < col_widths.len() {
                    col_widths[j] = len(s);
                } else {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                }
            }
        }
    }
    let mut out = String::new();
    for (i, row) in xss.iter().enumerate() {
        for (j, s) in row.iter().enumerate() {
            let pad = width(&col_widths, j).saturating_sub(len(s));
            if j > 0 {
                out.extend(std::iter::repeat_n(' ', pad));
            }
            out.push_str(s);
            if j == 0 {
                out.extend(std::iter::repeat_n(' ', pad));
            }
            if j + 1 < row.len() {
                out.push(' ');
            }
        }
        if i + 1 < xss.len() {
            out.push('\n');
        }
    }
    out
}

/// `RecCallWithContext.posString rcc`: `line:col-endcol` (or `-endline:endcol`) of the call.
pub fn pos_string(
    m: &mut MetaM<'_>,
    rcc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
) -> Res<String> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContextApi;
    let file_map = {
        use lean_types::lean::core_m::{ColdApi, ContextApi};
        m.inner().ctx().to_cold().file_map().clone()
    };
    let r = rcc.r#ref();
    let Some(pos) = slean_init::core_data::init::prelude::syntax_get_pos_q(r, false)
        .get()
        .cloned()
    else {
        return Ok(String::new());
    };
    let position = crate::data::data::position::to_position(file_map.clone(), &pos);
    let end = match slean_init::core_data::init::prelude::syntax_get_tail_pos_q(r, false)
        .get()
        .cloned()
    {
        Some(end_pos) => {
            let ep = crate::data::data::position::to_position(file_map.clone(), &end_pos);
            if ep.line() == position.line() {
                format!("-{}", ep.column())
            } else {
                format!("-{}:{}", ep.line(), ep.column())
            }
        }
        None => String::new(),
    };
    Ok(format!("{}:{}{}", position.line(), position.column(), end))
}

/// `measureHeader measure` with its state `(i, footer)`: the measure's text, abbreviated to
/// `#i` with a footer line when longer than five characters.
fn measure_header(
    m: &mut MetaM<'_>,
    measure: &BasicMeasure,
    st: &mut (u64, String),
) -> Res<String> {
    let s = basic_measure_to_string(m, measure)?;
    if s.chars().count() > 5 {
        st.0 += 1;
        st.1.push_str(&format!("#{}: {}\n", st.0, s));
        Ok(format!("#{}", st.0))
    } else {
        Ok(s)
    }
}

fn ftext(s: &str) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Format::text(lean_obj::LString::new(s))
}

fn fappend(
    a: lean_types::init::data::format::basic::Format,
    b: lean_types::init::data::format::basic::Format,
) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Format::append(a, b)
}

/// `explainNonMutualFailure measures rcs`: the table of the calls' relations (one function).
pub fn explain_non_mutual_failure(
    m: &mut MetaM<'_>,
    measures: &[BasicMeasure],
    rcs: &[lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache],
) -> Res<lean_types::init::data::format::basic::Format> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCacheApi;
    let mut st = (0u64, String::new());
    let mut header = vec![String::new()];
    for ms in measures {
        header.push(measure_header(m, ms, &mut st)?);
    }
    let mut table = vec![header];
    for (i, rc) in rcs.iter().enumerate() {
        let mut row = vec![format!("{}) {}", i + 1, pos_string(m, rc.rcc())?)];
        for arg_idx in 0..measures.len() {
            let k = Nat::from_u64(arg_idx as u64);
            row.push(
                crate::sym::elab::pre_definition::wf::guess_lex::entry_pretty_entry(m, rc, &k, &k)?
                    .as_str()
                    .to_string(),
            );
        }
        table.push(row);
    }
    let out = format_table(&table);
    if st.1.is_empty() {
        Ok(ftext(&out))
    } else {
        Ok(ftext(&format!("{out}\n\n{}", st.1)))
    }
}

/// `explainMutualFailure declNames measuress rcs`: one table per call (a mutual block).
pub fn explain_mutual_failure(
    m: &mut MetaM<'_>,
    decl_names: &[Name],
    measuress: &[LArray<BasicMeasure>],
    rcs: &[lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache],
) -> Res<lean_types::init::data::format::basic::Format> {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        RecCallCacheApi, RecCallWithContextApi,
    };
    let mut st = (0u64, String::new());
    let mut headerss: Vec<Vec<String>> = Vec::with_capacity(measuress.len());
    for ms in measuress {
        let mut hs = Vec::with_capacity(ms.len());
        for x in ms.iter() {
            hs.push(measure_header(m, x, &mut st)?);
        }
        headerss.push(hs);
    }
    let name_at = |j: usize| match decl_names.get(j) {
        Some(n) => n.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Name::anonymous()
        }
    };
    let fmt_name = |n: &Name| {
        ftext(
            slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
                .as_str(),
        )
    };
    let len_at = |j: usize| match measuress.get(j) {
        Some(x) => x.len(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            0
        }
    };
    let headers_at = |j: usize| match headerss.get(j) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            Vec::new()
        }
    };
    let mut r = Format::nil();
    for rc in rcs {
        let caller = rc.rcc().caller().to_usize().unwrap_or(usize::MAX);
        let callee = rc.rcc().callee().to_usize().unwrap_or(usize::MAX);
        let f1 = fappend(
            fappend(
                fappend(
                    fappend(ftext("Call from "), fmt_name(&name_at(caller))),
                    ftext(" to "),
                ),
                fmt_name(&name_at(callee)),
            ),
            ftext(" "),
        );
        let p = pos_string(m, rc.rcc())?;
        let f2 = fappend(fappend(ftext("at "), ftext(&p)), ftext(":\n"));
        r = fappend(fappend(r, f1), f2);
        let mut first = vec![String::new()];
        first.extend(headers_at(caller));
        let mut table = vec![first];
        if caller == callee {
            let mut row = vec![String::new()];
            for arg_idx in 0..len_at(caller) {
                let k = Nat::from_u64(arg_idx as u64);
                row.push(
                    crate::sym::elab::pre_definition::wf::guess_lex::entry_pretty_entry(
                        m, rc, &k, &k,
                    )?
                    .as_str()
                    .to_string(),
                );
            }
            table.push(row);
        } else {
            for arg_idx in 0..len_at(callee) {
                let hs = headers_at(callee);
                let h = match hs.get(arg_idx) {
                    Some(h) => h.clone(),
                    None => {
                        crate::sym::sym_m::lean_panic("Error: index out of bounds");
                        String::new()
                    }
                };
                let mut row = vec![h];
                for param_idx in 0..len_at(caller) {
                    let (pk, ak) = (
                        Nat::from_u64(param_idx as u64),
                        Nat::from_u64(arg_idx as u64),
                    );
                    row.push(
                        crate::sym::elab::pre_definition::wf::guess_lex::entry_pretty_entry(
                            m, rc, &pk, &ak,
                        )?
                        .as_str()
                        .to_string(),
                    );
                }
                table.push(row);
            }
        }
        r = fappend(fappend(r, ftext(&format_table(&table))), ftext("\n"));
    }
    if !st.1.is_empty() {
        r = fappend(fappend(r, ftext("\n\n")), ftext(&st.1));
    }
    Ok(r)
}

/// `explainFailure declNames measuress rcs`.
pub fn explain_failure(
    m: &mut MetaM<'_>,
    decl_names: &[Name],
    measuress: &[LArray<BasicMeasure>],
    rcs: &[lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache],
) -> Res<lean_types::init::data::format::basic::Format> {
    let mut r = ftext(
        "The basic measures relate at each recursive call as follows:\n(<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)\n",
    );
    if decl_names.len() == 1 {
        let ms: Vec<BasicMeasure> = match measuress.first() {
            Some(x) => x.iter().cloned().collect(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                Vec::new()
            }
        };
        r = fappend(r, explain_non_mutual_failure(m, &ms, rcs)?);
    } else {
        r = fappend(r, explain_mutual_failure(m, decl_names, measuress, rcs)?);
    }
    Ok(r)
}

/// `formatTable xss`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.formatTable", boxed)]
pub fn entry_format_table(xss: &LArray<LArray<lean_obj::LString>>) -> lean_obj::LString {
    let rows: Vec<Vec<String>> = xss
        .iter()
        .map(|r| r.iter().map(|s| s.as_str().to_string()).collect())
        .collect();
    lean_obj::LString::new(&format_table(&rows))
}

/// `RecCallWithContext.posString rcc`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.RecCallWithContext.posString", boxed, red_arg(x0 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn entry_pos_string(
    m: &mut MetaM<'_>,
    rcc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
) -> Res<lean_obj::LString> {
    Ok(lean_obj::LString::new(&pos_string(m, rcc)?))
}

/// `explainNonMutualFailure measures rcs`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.explainNonMutualFailure", boxed)]
pub fn entry_explain_non_mutual_failure(
    m: &mut MetaM<'_>,
    measures: LArray<BasicMeasure>,
    rcs: LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache>,
) -> Res<lean_types::init::data::format::basic::Format> {
    let ms: Vec<BasicMeasure> = measures.iter().cloned().collect();
    let r: Vec<_> = rcs.iter().cloned().collect();
    explain_non_mutual_failure(m, &ms, &r)
}

/// `explainMutualFailure declNames measuress rcs`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.explainMutualFailure", boxed)]
pub fn entry_explain_mutual_failure(
    m: &mut MetaM<'_>,
    decl_names: &LArray<Name>,
    measuress: LArray<LArray<BasicMeasure>>,
    rcs: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache>,
) -> Res<lean_types::init::data::format::basic::Format> {
    let d: Vec<Name> = decl_names.iter().cloned().collect();
    let ms: Vec<LArray<BasicMeasure>> = measuress.iter().cloned().collect();
    let r: Vec<_> = rcs.iter().cloned().collect();
    explain_mutual_failure(m, &d, &ms, &r)
}

/// `explainFailure declNames measuress rcs`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.explainFailure", boxed)]
pub fn entry_explain_failure(
    m: &mut MetaM<'_>,
    decl_names: &LArray<Name>,
    measuress: LArray<LArray<BasicMeasure>>,
    rcs: LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache>,
) -> Res<lean_types::init::data::format::basic::Format> {
    let d: Vec<Name> = decl_names.iter().cloned().collect();
    let ms: Vec<LArray<BasicMeasure>> = measuress.iter().cloned().collect();
    let r: Vec<_> = rcs.iter().cloned().collect();
    explain_failure(m, &d, &ms, &r)
}

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get_gl(r: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_get";
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_gl(r: &lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put_gl(r: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj = "lean_st_ref_put";
}

type CacheRows = LArray<LArray<lean_types::Option<lean_types::Boxed<GuessLexRel>>>>;

/// `cache[i]![j]!` on the memo table.
fn cache_entry(rows: &CacheRows, i: &Nat, j: &Nat) -> Option<GuessLexRel> {
    let oob = || crate::sym::sym_m::lean_panic("Error: index out of bounds");
    let row = match i.to_usize().and_then(|i| rows.get(i)) {
        Some(r) => r.clone(),
        None => {
            oob();
            LArray::from_vec(Vec::new())
        }
    };
    match j.to_usize().and_then(|j| row.get(j)) {
        Some(c) => c.get().map(|b| b.get()),
        None => {
            oob();
            None
        }
    }
}

fn rel_string(r: GuessLexRel) -> &'static str {
    match r as u8 {
        0 => "<",
        1 => "=",
        2 => "≤",
        _ => "?",
    }
}

/// `RecCallCache.prettyEntry rcc callerMeasureIdx calleeMeasureIdx`: the memoized relation,
/// `_` when not computed.
pub fn pretty_entry(
    rcc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    i: &Nat,
    j: &Nat,
) -> String {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCacheApi;
    let rows = CacheRows::from_obj(st_ref_get_gl(rcc.cache()));
    match cache_entry(&rows, i, j) {
        Some(r) => rel_string(r).to_string(),
        None => "_".to_string(),
    }
}

/// `RecCallCache.eval rc callerMeasureIdx calleeMeasureIdx`: `evalRecCall`, memoized.
pub fn rec_call_cache_eval(
    m: &mut MetaM<'_>,
    rc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    i: &Nat,
    j: &Nat,
) -> Res<GuessLexRel> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCacheApi;
    let rows = CacheRows::from_obj(st_ref_get_gl(rc.cache()));
    if let Some(r) = cache_entry(&rows, i, j) {
        return Ok(r);
    }
    drop(rows);
    let res = crate::sym::elab::pre_definition::wf::guess_lex::entry_eval_rec_call(
        m,
        rc.caller_name().clone(),
        rc.decr_tactic_q().clone(),
        rc.caller_measures(),
        rc.callee_measures(),
        rc.rcc().clone(),
        i,
        j,
    )?;
    // `rc.cache.modify (·.modify i (·.set! j res))`.
    let rows = CacheRows::from_obj(st_ref_take_gl(rc.cache()));
    let mut v: Vec<_> = rows.iter().cloned().collect();
    if let Some(row) = i.to_usize().and_then(|i| v.get_mut(i)) {
        let mut cells: Vec<_> = row.iter().cloned().collect();
        match j.to_usize().filter(|&j| j < cells.len()) {
            Some(j) => cells[j] = lean_types::Option::some(lean_types::Boxed::new(res)),
            None => crate::sym::sym_m::lean_panic("Error: index out of bounds"),
        }
        *row = LArray::from_vec(cells);
    }
    let _ = st_ref_put_gl(rc.cache(), LArray::from_vec(v).into_obj());
    Ok(res)
}

/// `inspectCall rc m`: the relation of the call at the mutual measure `m`.
pub fn inspect_call(
    m: &mut MetaM<'_>,
    rc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    measure: &MutualMeasure,
) -> Res<GuessLexRel> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        RecCallCacheApi, RecCallWithContextApi,
    };
    let caller = rc.rcc().caller().clone();
    let callee = rc.rcc().callee().clone();
    match measure.view() {
        MutualMeasureView::Args { a0: tm_idxs } => {
            let at = |k: &Nat| match k.to_usize().and_then(|k| tm_idxs.get(k)) {
                Some(x) => x.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    Nat::small(0)
                }
            };
            let (ci, ce) = (at(&caller), at(&callee));
            rec_call_cache_eval(m, rc, &ci, &ce)
        }
        MutualMeasureView::Func { a0: fun_idx } => {
            if &caller == fun_idx && &callee != fun_idx {
                return Ok(GuessLexRel::Lt);
            }
            if &caller != fun_idx && &callee == fun_idx {
                Ok(GuessLexRel::NoIdea)
            } else {
                Ok(GuessLexRel::Eq)
            }
        }
        MutualMeasureView::_Phantom(..) => unreachable!(),
    }
}

/// `RecCallCache.prettyEntry rcc callerMeasureIdx calleeMeasureIdx`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.RecCallCache.prettyEntry", boxed, red_arg(x0 borrowed, x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn entry_pretty_entry(
    _m: &mut MetaM<'_>,
    rcc: &lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    i: &Nat,
    j: &Nat,
) -> Res<lean_obj::LString> {
    Ok(lean_obj::LString::new(&pretty_entry(rcc, i, j)))
}

/// `RecCallCache.eval rc callerMeasureIdx calleeMeasureIdx`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.RecCallCache.eval", boxed, ret_repr = u8)]
pub fn entry_rec_call_cache_eval(
    m: &mut MetaM<'_>,
    rc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    i: &Nat,
    j: &Nat,
) -> Res<GuessLexRel> {
    rec_call_cache_eval(m, &rc, i, j)
}

/// `inspectCall rc m`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.inspectCall", boxed, ret_repr = u8)]
pub fn entry_inspect_call(
    m: &mut MetaM<'_>,
    rc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache,
    measure: MutualMeasure,
) -> Res<GuessLexRel> {
    inspect_call(m, &rc, &measure)
}

/// `measure.toString`: the measure's body, pretty-printed.
pub fn basic_measure_to_string(m: &mut MetaM<'_>, measure: &BasicMeasure) -> Res<String> {
    let f = measure.to_termination_measure().r#fn().clone();
    crate::sym::elab::pre_definition::structural::b_rec_on::lambda_telescope(m, f, |m, _xs, e| {
        let fmt = crate::meta::basic_misc::exports::pp_expr(m, e)?;
        let w = slean_init::lean_globals::init::data::format::basic::DEF_WIDTH
            .get()
            .clone();
        let s = slean_init::core_data::init::data::format::basic::pretty(
            fmt,
            &w,
            Nat::small(0),
            Nat::small(0),
        );
        Ok(s.as_str().to_string())
    })
}

/// `measure.toString`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.BasicMeasure.toString", boxed)]
pub fn entry_basic_measure_to_string(
    m: &mut MetaM<'_>,
    measure: BasicMeasure,
) -> Res<lean_obj::LString> {
    Ok(lean_obj::LString::new(&basic_measure_to_string(
        m, &measure,
    )?))
}

/// `generateCombinations? numMeasures threshold`: the uniform combinations, then the others,
/// stopping after the one that exceeds `threshold` (the compiled function returns what it
/// collected, also when the enumeration stopped).
pub fn generate_combinations_q(num_measures: &[usize], threshold: usize) -> Vec<Vec<usize>> {
    fn go(
        nm: &[usize],
        threshold: usize,
        fidx: usize,
        comb: &mut Vec<usize>,
        st: &mut Vec<Vec<usize>>,
    ) -> bool {
        if fidx < nm.len() {
            for idx in 0..nm[fidx] {
                comb.push(idx);
                let ok = go(nm, threshold, fidx + 1, comb, st);
                comb.pop();
                if !ok {
                    return false;
                }
            }
            true
        } else {
            if !comb.iter().all(|&x| x == comb[0]) {
                st.push(comb.clone());
            }
            st.len() <= threshold
        }
    }
    let mut st: Vec<Vec<usize>> = Vec::new();
    let mut idx = 0usize;
    while num_measures.iter().all(|&n| idx < n) {
        st.push(vec![idx; num_measures.len()]);
        idx += 1;
    }
    let mut comb = Vec::new();
    go(num_measures, threshold, 0, &mut comb, &mut st);
    st
}

fn nat_to_usize(n: &Nat) -> usize {
    n.to_usize().unwrap_or(usize::MAX)
}

fn nats(xs: &[usize]) -> LArray<Nat> {
    LArray::from_vec(xs.iter().map(|&x| Nat::from_u64(x as u64)).collect())
}

/// `generateMeasures numMeasures`: every combination of argument measures, then (for mutual
/// definitions) the function orderings.
pub fn generate_measures(num_measures: &[usize]) -> Vec<MutualMeasure> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::MutualMeasureApi;
    let combs = generate_combinations_q(num_measures, 32);
    let mut out: Vec<MutualMeasure> = combs.iter().map(|c| MutualMeasure::args(nats(c))).collect();
    if num_measures.len() > 1 {
        out.extend((0..num_measures.len()).map(|i| MutualMeasure::func(Nat::from_u64(i as u64))));
    }
    out
}

/// `generateCombinations? numMeasures threshold`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.generateCombinations?", boxed)]
pub fn entry_generate_combinations_q(
    num_measures: &LArray<Nat>,
    threshold: &Nat,
) -> lean_types::Option<LArray<LArray<Nat>>> {
    let nm: Vec<usize> = num_measures.iter().map(nat_to_usize).collect();
    let r = generate_combinations_q(&nm, nat_to_usize(threshold));
    lean_types::Option::some(LArray::from_vec(r.iter().map(|c| nats(c)).collect()))
}

/// `generateMeasures numMeasures`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.generateMeasures", boxed)]
pub fn entry_generate_measures(
    _m: &mut MetaM<'_>,
    num_measures: &LArray<Nat>,
) -> Res<LArray<MutualMeasure>> {
    let nm: Vec<usize> = num_measures.iter().map(nat_to_usize).collect();
    Ok(LArray::from_vec(generate_measures(&nm)))
}

lean_obj::import! {
    /// `ST.Prim.mkRef` (`BaseIO`: the reference itself).
    fn st_mk_ref_gl(a: lean_obj::Obj) -> lean_obj::Obj = "lean_st_mk_ref";
}

/// `xs[i]!` with the default on an out-of-bounds index.
fn get_or_default<T: Value + Clone>(xs: &LArray<T>, i: &Nat, default: impl FnOnce() -> T) -> T {
    match i.to_usize().and_then(|i| xs.get(i)) {
        Some(x) => x.clone(),
        None => {
            crate::sym::sym_m::lean_panic("Error: index out of bounds");
            default()
        }
    }
}

/// `RecCallCache.mk funNames decrTactics measuress rcc`: the call's memo table, all entries
/// unknown.
pub fn rec_call_cache_mk(
    fun_names: &LArray<Name>,
    decr_tactics: &LArray<
        lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    >,
    measuress: &LArray<LArray<BasicMeasure>>,
    rcc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
) -> lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        RecCallCacheApi, RecCallWithContextApi,
    };
    let caller = rcc.caller().clone();
    let callee = rcc.callee().clone();
    let caller_name = get_or_default(fun_names, &caller, Name::anonymous);
    let decr = get_or_default(decr_tactics, &caller, lean_types::Option::none);
    let caller_measures = get_or_default(measuress, &caller, || LArray::from_vec(Vec::new()));
    let callee_measures = get_or_default(measuress, &callee, || LArray::from_vec(Vec::new()));
    let row: LArray<lean_types::Option<lean_types::Boxed<GuessLexRel>>> =
        LArray::from_vec(vec![lean_types::Option::none(); callee_measures.len()]);
    let rows: CacheRows = LArray::from_vec(vec![row; caller_measures.len()]);
    let cache = st_mk_ref_gl(rows.into_obj());
    lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache::mk(
        caller_name,
        decr,
        caller_measures,
        callee_measures,
        rcc,
        cache,
    )
}

/// `RecCallCache.mk funNames decrTactics measuress rcc`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.RecCallCache.mk", world, boxed)]
pub fn entry_rec_call_cache_mk(
    fun_names: &LArray<Name>,
    decr_tactics: &LArray<
        lean_types::Option<lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy>,
    >,
    measuress: &LArray<LArray<BasicMeasure>>,
    rcc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
) -> lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache {
    rec_call_cache_mk(fun_names, decr_tactics, measuress, rcc)
}

// ------------------------------------------------------------------ names and relations

/// `naryVarNames xs`: the user's names, those with macro scopes replaced by `x1`, `x2`, …
/// (freshened against the earlier ones and the global names).
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.naryVarNames", boxed)]
pub fn nary_var_names(m: &mut MetaM<'_>, xs: &LArray<Name>) -> Res<LArray<Name>> {
    let mut ns: Vec<Name> = Vec::with_capacity(xs.len());
    for (i, n) in xs.iter().enumerate() {
        let n = if slean_init::core_data::init::prelude::name_has_macro_scopes(n) {
            let simple = slean_init::core_data::init::prelude::name_mk_str1(
                lean_obj::LString::new(&format!("x{}", i + 1)),
            );
            nary_var_names_freshen(m, &LArray::from_vec(ns.clone()), simple)?
        } else {
            n.clone()
        };
        ns.push(n);
    }
    Ok(LArray::from_vec(ns))
}

/// `naryVarNames.freshen ns n`: `n` primed until it is neither in `ns` nor a global name (the
/// global names are resolved first, as the `do`-lifted `resolveGlobalName` runs either way).
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.GuessLex.0.Lean.Elab.WF.GuessLex.naryVarNames.freshen",
    boxed
)]
pub fn nary_var_names_freshen(m: &mut MetaM<'_>, ns: &LArray<Name>, n: Name) -> Res<Name> {
    use lean_types::ListApi;
    let mut n = n;
    loop {
        let resolved = crate::env::resolve_name::direct::resolve_global_name(m, &n, true)?;
        let elem = ns
            .iter()
            .any(|x| lean_types::externs::init::prelude::name_beq(x, &n));
        if !elem && resolved.iter().next().is_none() {
            return Ok(n);
        }
        n = slean_init::core_data::init::meta::defs::name_append_after(
            n,
            lean_obj::LString::new("'"),
        );
    }
}

fn guess_lex_rel_of_tag(r: u8) -> GuessLexRel {
    match r {
        0 => GuessLexRel::Lt,
        1 => GuessLexRel::Eq,
        2 => GuessLexRel::Le,
        _ => GuessLexRel::NoIdea,
    }
}

/// `instToStringGuessLexRel`'s function.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.instToStringGuessLexRel._lam_0", boxed)]
pub fn inst_to_string_guess_lex_rel_lam_0(r: u8) -> lean_obj::Obj {
    lean_obj::LString::new(rel_string(guess_lex_rel_of_tag(r))).into_obj()
}

/// `instToFormatGuessLexRel`'s function: `toString r` as text.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.instToFormatGuessLexRel._lam_0", boxed)]
pub fn inst_to_format_guess_lex_rel_lam_0(r: u8) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    Format::text(lean_obj::LString::new(rel_string(guess_lex_rel_of_tag(r)))).into_obj()
}

lean_obj::import! {
    pap fn inst_to_string_guess_lex_rel_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_WF_GuessLex_instToStringGuessLexRel___lam__0___boxed" / 1;
    pap fn inst_to_format_guess_lex_rel_pap() -> lean_obj::closure::Closure =
        "l_Lean_Elab_WF_GuessLex_instToFormatGuessLexRel___lam__0___boxed" / 1;
}

static INST_TO_STRING_GUESS_LEX_REL: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| inst_to_string_guess_lex_rel_pap().into_obj());
static INST_TO_FORMAT_GUESS_LEX_REL: lean_obj::LeanLazy<lean_obj::Obj> =
    lean_obj::LeanLazy::new(|| inst_to_format_guess_lex_rel_pap().into_obj());

/// `instToStringGuessLexRel`: its function as a closure.
#[lean_obj::lean_export(
    "Lean.Elab.WF.GuessLex.instToStringGuessLexRel",
    module = "Lean.Elab.PreDefinition.WF.GuessLex"
)]
pub fn inst_to_string_guess_lex_rel() -> lean_obj::Obj {
    INST_TO_STRING_GUESS_LEX_REL.get().clone()
}

/// `instToFormatGuessLexRel`: its function as a closure.
#[lean_obj::lean_export(
    "Lean.Elab.WF.GuessLex.instToFormatGuessLexRel",
    module = "Lean.Elab.PreDefinition.WF.GuessLex"
)]
pub fn inst_to_format_guess_lex_rel() -> lean_obj::Obj {
    INST_TO_FORMAT_GUESS_LEX_REL.get().clone()
}

/// `SavedLocalContext.run slc k`: `k` in the saved local context and state, the current state
/// restored afterwards (`withoutModifyingState`).
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.SavedLocalContext.run", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn saved_local_context_run(
    m: &mut MetaM<'_>,
    slc: lean_types::lean::elab::pre_definition::wf::guess_lex::SavedLocalContext,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    saved_local_context_run_with(m, &slc, |m| {
        lean_obj::closure::Closure::from_obj(k)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `SavedLocalContext.run slc k` for a Rust `k`.
fn saved_local_context_run_with<T>(
    m: &mut MetaM<'_>,
    slc: &lean_types::lean::elab::pre_definition::wf::guess_lex::SavedLocalContext,
    k: impl FnOnce(&mut MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::SavedLocalContextApi;
    let s = crate::meta::basic_state::exports::save_state(m)?;
    let r = m.with_local_context(
        slc.saved_local_context().clone(),
        slc.saved_local_instances().clone(),
        |m| -> Res<T> {
            crate::meta::basic_state::exports::saved_state_restore(m, slc.saved_state().clone())?;
            k(m)
        },
    );
    crate::meta::basic_state::exports::saved_state_restore(m, s)?;
    r
}

/// `collectHeaders a`: `a` run from `(0, "")`, its result and the footer it built.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.collectHeaders", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
pub fn collect_headers(
    m: &mut MetaM<'_>,
    a: lean_obj::Obj,
) -> Res<lean_types::Prod<lean_obj::Obj, lean_obj::LString>> {
    use lean_types::{Prod, ProdApi};
    let init = Prod::new(Nat::small(0), lean_obj::LString::new(""));
    let r = lean_obj::closure::Closure::from_obj(a)
        .call(m, vec![init.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let r = Prod::<lean_obj::Obj, Prod<Nat, lean_obj::LString>>::from_obj(r);
    Ok(Prod::new(r.fst().clone(), r.snd().snd().clone()))
}

crate::name! {
    SHOW_INFERRED_TERMINATION_BY = "showInferredTerminationBy",
    TERMINATION_BY_KIND = "Lean.Parser.Termination.terminationBy",
}

/// `reportTerminationMeasures preDefs termMeasures`: the inferred measure shown (under
/// `showInferredTerminationBy`) and suggested at a `termination_by?`. Each use delaborates the
/// measure afresh, its arity from a `lambdaTelescope`, as the `do` block `stx` runs per use.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.reportTerminationMeasures", boxed)]
pub fn report_termination_measures(
    m: &mut MetaM<'_>,
    pre_defs: &LArray<PreDefinition>,
    term_measures: LArray<TerminationMeasure>,
) -> Res<()> {
    use lean_types::lean::elab::pre_definition::termination_hint::TerminationHintsApi;
    use lean_types::lean::message::{MessageData, MessageDataApi};
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    for (pre_def, tm) in pre_defs.iter().zip(term_measures.iter()) {
        let stx = |m: &mut MetaM<'_>| -> Res<lean_types::init::prelude::TSyntax> {
            let arity = lambda_telescope(m, pre_def.value().clone(), |_, xs, _| Ok(xs.len()))?;
            ::lean_obj::retype_result(
                crate::sym::elab::pre_definition::termination_measure::entry_delab(
                    m,
                    &Nat::from_u64(arity as u64),
                    pre_def.termination().extra_params().clone(),
                    tm.clone(),
                ),
            )
        };
        let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
        if crate::data::data::options::get_bool(&opts, SHOW_INFERRED_TERMINATION_BY.get(), false) {
            let s = stx(m)?;
            let msg = MessageData::compose(
                crate::core::rt::message::of_str("Inferred termination measure:\n"),
                crate::data::vocab::message_format::of_syntax(
                    lean_types::init::prelude::Syntax::from_obj(s.into_obj()),
                ),
            );
            crate::core::rt::log::log_at(
                m,
                pre_def.r#ref(),
                msg,
                lean_types::lean::message::MessageSeverity::Information,
                false,
            )?;
        }
        if let Some(r) = pre_def.termination().termination_by_q_q().get().cloned() {
            let s = stx(m)?;
            let suggestion = Suggestion::mk(
                SuggestionText::tsyntax(TERMINATION_BY_KIND.get().clone(), s),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
                lean_types::Option::none(),
            );
            crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                m.inner_mut(),
                r,
                suggestion,
                lean_types::Option::none(),
                lean_obj::LString::new("Try this:"),
                lean_types::Option::none(),
                lean_types::lean::meta::hint::DiffGranularity::None,
                crate::lean_globals::lean::message::NIL.get().clone(),
            )?;
        }
    }
    Ok(())
}

/// `e.hasAnyFVar (ids.contains ·)` (`(! ids.contains ·)` when `negate`).
fn has_any_fvar(e: &Expr, ids: Vec<lean_types::lean::expr::FVarId>, negate: bool) -> bool {
    let p = crate::sym::elab::pre_definition::util::fvar_set_pred(ids, negate);
    crate::data::vocab::expr2::has_any_fvar(e.clone(), p.into_obj())
}

/// `complexMeasures preDefs fixedParamPerms userVarNamess recCalls`: per function, the
/// `e₂ - e₁` (or `e₂`) of each `e₁ < e₂`-like hypothesis in scope at its recursive calls, over
/// its own parameters only, without simple measures and duplicates.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.complexMeasures", boxed)]
pub fn complex_measures(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    fixed_param_perms: &FixedParamPerms,
    user_var_namess: &LArray<LArray<Name>>,
    rec_calls: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext>,
) -> Res<LArray<LArray<BasicMeasure>>> {
    use crate::core::rt::message::of_str;
    use crate::sym::elab::pre_definition::util::{exprs_msg, nat_msg};
    use lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContextApi;
    let names: Vec<LArray<Name>> = user_var_namess.iter().cloned().collect();
    let mut result = Vec::with_capacity(pre_defs.len());
    for fun_idx in 0..pre_defs.len() {
        let mut measures: Vec<BasicMeasure> = Vec::new();
        for rc in rec_calls.iter() {
            // only the calls from the current function
            if rc.caller().to_u64() != Some(fun_idx as u64) {
                continue;
            }
            // only the calls where the parameters have not been refined
            if !rc
                .params()
                .iter()
                .all(|p| matches!(p.view(), ExprView::Fvar { .. }))
            {
                continue;
            }
            let varying_params = crate::meta::fixed_params::perm_pick_varying_as(
                &perm_bang(fixed_param_perms, fun_idx),
                rc.params(),
            );
            let varying_fvars: Vec<lean_types::lean::expr::FVarId> = varying_params
                .iter()
                .map(crate::data::vocab::expr::fvar_id_bang)
                .collect();
            let params: Vec<lean_types::lean::expr::FVarId> = rc
                .params()
                .iter()
                .map(crate::data::vocab::expr::fvar_id_bang)
                .collect();
            let varying: Vec<Expr> = varying_params.iter().cloned().collect();
            let user_names = names_bang(&names, fun_idx);
            let current = std::mem::take(&mut measures);
            measures = saved_local_context_run_with(m, rc.ctxt(), |m| {
                with_user_names(m, &varying, &user_names, |m| {
                    crate::core::rt::trace::trace(m, WF_TRACE_CLS.get(), || {
                        crate::sym::elab::pre_definition::util::c(
                            crate::sym::elab::pre_definition::util::c(
                                crate::sym::elab::pre_definition::util::c(
                                    crate::sym::elab::pre_definition::util::c(
                                        crate::sym::elab::pre_definition::util::c(
                                            crate::sym::elab::pre_definition::util::c(
                                                crate::sym::elab::pre_definition::util::c(
                                                    crate::sym::elab::pre_definition::util::c(
                                                        of_str("rc: "),
                                                        nat_msg(rc.caller()),
                                                    ),
                                                    of_str(" ("),
                                                ),
                                                exprs_msg(
                                                    &rc.params()
                                                        .iter()
                                                        .cloned()
                                                        .collect::<Vec<_>>(),
                                                ),
                                            ),
                                            of_str(") → "),
                                        ),
                                        nat_msg(rc.callee()),
                                    ),
                                    of_str(" ("),
                                ),
                                exprs_msg(&rc.args().iter().cloned().collect::<Vec<_>>()),
                            ),
                            of_str(")"),
                        )
                    })?;
                    let mut measures = current;
                    let decls = crate::sym::elab::pre_definition::eqns::lctx_decls_pub(m.lctx());
                    for ldecl in decls {
                        let ty = crate::data::vocab::local_context::ty(&ldecl);
                        let Some((e1, e2)) = is_nat_cmp(m, &ty)? else {
                            continue;
                        };
                        // only expressions over the function's immediate arguments
                        if has_any_fvar(&e1, params.clone(), true) {
                            continue;
                        }
                        if has_any_fvar(&e2, params.clone(), true) {
                            continue;
                        }
                        // `e₁` over no varying parameter is ignored
                        let e1_is_const = !has_any_fvar(&e1, varying_fvars.clone(), false);
                        let body = if e1_is_const {
                            e2
                        } else {
                            crate::data::vocab::expr3::mk_nat_sub(e2, e1)
                        };
                        // no simple measures
                        if matches!(body.view(), ExprView::Fvar { .. }) {
                            continue;
                        }
                        let ps: Vec<Expr> = rc.params().iter().cloned().collect();
                        let f = mk_lambda_fvars(m, &ps, body)?;
                        // no duplicates
                        let mut dup = false;
                        for meas in &measures {
                            use lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasureApi;
                            let mf = meas.to_termination_measure().r#fn().clone();
                            if m.is_def_eq(mf, f.clone())? {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            use lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasureApi;
                            let tm = TerminationMeasure::mk(
                                lean_types::init::prelude::Syntax::missing(),
                                false,
                                f.clone(),
                            );
                            measures.push(BasicMeasure::mk(
                                tm,
                                lean_types::lean::elab::pre_definition::wf::guess_lex::MeasureCmp::nat(f),
                            ));
                        }
                    }
                    Ok(measures)
                })
            })?;
        }
        result.push(LArray::from_vec(measures));
    }
    Ok(LArray::from_vec(result))
}

crate::name! {
    WF_TRACE_CLS = "Elab.definition.wf",
}

// ------------------------------------------------------------------ recursive calls

/// `withRecApps`' traversal state: the `HasConstCache` and the continuation's results.
struct RecApps<'a, T> {
    rec_fn_name: &'a Name,
    fixed_prefix_size: usize,
    has_const: crate::sym::elab::pre_definition::structural::b_rec_on::HasConst<'a>,
    out: Vec<T>,
    k: &'a mut dyn FnMut(&mut MetaM<'_>, Expr, LArray<Expr>) -> Res<T>,
}

impl<T> RecApps<'_, T> {
    /// `withRecApps.processRec param e`: a saturated call goes to `k`, an unsaturated one is
    /// eta-expanded first.
    fn process_rec(&mut self, m: &mut MetaM<'_>, param: &Expr, e: &Expr) -> Res<()> {
        let n = crate::data::vocab::expr::get_app_num_args(e);
        if n.to_u64()
            .map(|n| (n as usize) < self.fixed_prefix_size + 1)
            .unwrap_or(false)
        {
            let e2 = crate::meta::basic_misc::exports::eta_expand(m, e.clone())?;
            return self.r#loop(m, param, &e2);
        }
        let args =
            LArray::from_vec(crate::sym::elab::pre_definition::structural::b_rec_on::get_app(e).1);
        let a = (self.k)(m, param.clone(), args)?;
        self.out.push(a);
        Ok(())
    }

    /// `withRecApps.processApp param e`.
    fn process_app(&mut self, m: &mut MetaM<'_>, param: &Expr, e: &Expr) -> Res<()> {
        let (f, args) = crate::sym::elab::pre_definition::structural::b_rec_on::get_app(e);
        for a in &args {
            self.r#loop(m, param, a)?;
        }
        if crate::data::vocab::expr::is_const_of(&f, self.rec_fn_name) {
            self.process_rec(m, param, e)
        } else {
            self.r#loop(m, param, &f)
        }
    }

    /// `withRecApps.loop param e`.
    fn r#loop(&mut self, m: &mut MetaM<'_>, param: &Expr, e: &Expr) -> Res<()> {
        use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
        if !self.has_const.contains(e) {
            return Ok(());
        }
        match e.view() {
            ExprView::Lam {
                binder_name,
                binder_type,
                body,
                binder_info,
            }
            | ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => {
                let (n, d, b, bi) = (
                    binder_name.clone(),
                    binder_type.clone(),
                    body.clone(),
                    binder_info,
                );
                self.r#loop(m, param, &d)?;
                m.with_local_decl(n, bi, d, |m, x| {
                    let b = slean_leanobj::instantiate::instantiate1(&b, &x);
                    self.r#loop(m, param, &b)
                })
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let (n, t, v, b, nd) = (
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    body.clone(),
                    nondep,
                );
                self.r#loop(m, param, &t)?;
                self.r#loop(m, param, &v)?;
                m.with_let_decl(n, t, v, nd, 0, |m, x| {
                    let b = slean_leanobj::instantiate::instantiate1(&b, &x);
                    self.r#loop(m, param, &b)
                })
            }
            ExprView::Mdata { expr, .. } => {
                let b = expr.clone();
                if let Some(stx) = crate::elab::rec_app_syntax::get_rec_app_syntax_entry(e)
                    .get()
                    .cloned()
                {
                    crate::sym::elab::pre_definition::structural::b_rec_on::with_ref(m, &stx, |m| {
                        self.r#loop(m, param, &b)
                    })
                } else {
                    self.r#loop(m, param, &b)
                }
            }
            ExprView::Proj { r#struct, .. } => {
                let x = r#struct.clone();
                self.r#loop(m, param, &x)
            }
            ExprView::Const { .. } => {
                if crate::data::vocab::expr::is_const_of(e, self.rec_fn_name) {
                    self.process_rec(m, param, e)
                } else {
                    Ok(())
                }
            }
            ExprView::App { .. } => {
                let matcher =
                    crate::meta_match::match_::matcher_app::basic::match_matcher_app_q_opt(
                        m,
                        e.clone(),
                        true,
                    )?;
                let Some(matcher_app) = matcher.get().cloned() else {
                    return self.process_app(m, param, e);
                };
                let refined =
                    crate::meta_match::match_::matcher_app::transform::exports::refine_through_q(
                        m,
                        matcher_app.clone(),
                        param.clone(),
                    )?;
                let Some(alt_params) = refined.get().cloned() else {
                    return self.process_app(m, param, e);
                };
                for d in matcher_app.discrs().iter() {
                    self.r#loop(m, param, d)?;
                }
                let alts: Vec<Expr> = matcher_app.alts().iter().cloned().collect();
                let nums: Vec<Nat> =
                    crate::meta_match::match_::matcher_info::exports::alt_num_params(
                        matcher_app.to_matcher_info().clone(),
                    )
                    .iter()
                    .cloned()
                    .collect();
                let aps: Vec<Expr> = alt_params.iter().cloned().collect();
                for ((alt, num), alt_param) in alts.iter().zip(nums.iter()).zip(aps.iter()) {
                    let num_u = num.to_u64().unwrap_or(u64::MAX) as usize;
                    crate::sym::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
                        m,
                        alt_param.clone(),
                        num_u,
                        |m, xs, alt_param2| {
                            if num.to_u64() != Some(xs.len() as u64) {
                                let msg = crate::sym::elab::pre_definition::util::c(
                                    crate::sym::elab::pre_definition::util::c(
                                        crate::sym::elab::pre_definition::util::c(
                                            crate::core::rt::message::of_str(
                                                "unexpected `casesOn` application alternative",
                                            ),
                                            crate::core::rt::message::indent_expr(alt),
                                        ),
                                        crate::core::rt::message::of_str("\nat application"),
                                    ),
                                    crate::core::rt::message::indent_expr(e),
                                );
                                return crate::sym::elab::pre_definition::util::throw(m, msg);
                            }
                            let alt_body = crate::data::vocab::expr2::beta(
                                alt.clone(),
                                LArray::from_vec(xs.to_vec()),
                            );
                            self.r#loop(m, &alt_param2, &alt_body)
                        },
                    )?;
                }
                for r in matcher_app.remaining().iter() {
                    self.r#loop(m, param, r)?;
                }
                Ok(())
            }
            _ => {
                crate::elab::pre_definition::basic::ensure_no_rec_fn(
                    m,
                    LArray::from_vec(vec![self.rec_fn_name.clone()]),
                    e.clone(),
                )?;
                Ok(())
            }
        }
    }
}

/// `withRecApps recFnName fixedPrefixSize param e k` for a Rust `k`: `k param args` at every
/// saturated call of `recFnName`, `param` refined under matchers and `casesOn`.
fn with_rec_apps_with<T>(
    m: &mut MetaM<'_>,
    rec_fn_name: &Name,
    fixed_prefix_size: usize,
    param: Expr,
    e: Expr,
    k: &mut dyn FnMut(&mut MetaM<'_>, Expr, LArray<Expr>) -> Res<T>,
) -> Res<Vec<T>> {
    use crate::core::rt::message::{indent_expr, of_expr, of_str};
    use crate::sym::elab::pre_definition::util::c;
    crate::core::rt::trace::trace(m, WF_TRACE_CLS.get(), || {
        c(
            c(
                c(of_str("withRecApps (param "), of_expr(&param)),
                of_str("): "),
            ),
            indent_expr(&e),
        )
    })?;
    let names = [rec_fn_name.clone()];
    let mut st = RecApps {
        rec_fn_name,
        fixed_prefix_size,
        has_const: crate::sym::elab::pre_definition::structural::b_rec_on::HasConst {
            names: &names,
            cache: std::collections::HashMap::new(),
        },
        out: Vec::new(),
        k,
    };
    st.r#loop(m, &param, &e)?;
    Ok(st.out)
}

/// `withRecApps recFnName fixedPrefixSize param e k`.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.withRecApps", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
pub fn with_rec_apps(
    m: &mut MetaM<'_>,
    rec_fn_name: Name,
    fixed_prefix_size: Nat,
    param: Expr,
    e: Expr,
    k: lean_obj::Obj,
) -> Res<LArray<lean_obj::Obj>> {
    let k = lean_obj::closure::Closure::from_obj(k);
    let n = fixed_prefix_size.to_u64().unwrap_or(u64::MAX) as usize;
    let out = with_rec_apps_with(m, &rec_fn_name, n, param, e, &mut |m, p, args| {
        k.call(m, vec![p.into_obj(), args.into_obj()])
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })?;
    Ok(LArray::from_vec(out))
}

/// `collectRecCalls unaryPreDef fixedParamPerms argsPacker`: each recursive call of the unary
/// function with its saved context (state left unchanged).
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.collectRecCalls", boxed)]
pub fn collect_rec_calls(
    m: &mut MetaM<'_>,
    unary_pre_def: PreDefinition,
    fixed_param_perms: FixedParamPerms,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
) -> Res<LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext>> {
    use crate::core::rt::message::{indent_expr, of_expr, of_str};
    use crate::sym::elab::pre_definition::util::c;
    let s = crate::meta::basic_state::exports::save_state(m)?;
    let r = (|| -> Res<LArray<_>> {
        crate::elab::pre_definition::basic::add_as_axiom(m, unary_pre_def.clone())?;
        let num_fixed = fixed_param_perms.num_fixed().to_u64().unwrap_or(u64::MAX) as usize;
        crate::sym::elab::pre_definition::structural::b_rec_on::lambda_bounded_telescope(
            m,
            unary_pre_def.value().clone(),
            num_fixed.saturating_add(1),
            |m, xs, body| {
                if xs.len() != num_fixed + 1 {
                    return crate::sym::elab::pre_definition::util::throw(
                        m,
                        of_str("Unexpected number of lambdas in unary pre-definition"),
                    );
                }
                let ys = LArray::from_vec(xs[..num_fixed].to_vec());
                let param = xs[num_fixed].clone();
                let name = unary_pre_def.decl_name().clone();
                let calls =
                    with_rec_apps_with(m, &name, num_fixed, param, body, &mut |m, param, args| {
                        if args.len() < num_fixed + 1 {
                            return crate::sym::elab::pre_definition::util::throw(
                                m,
                                of_str("Insufficient arguments in recursive call"),
                            );
                        }
                        let arg = args.get(num_fixed).cloned().expect("checked");
                        crate::core::rt::trace::trace(m, WF_TRACE_CLS.get(), || {
                            let n = crate::data::vocab::message::message_of_name(name.clone());
                            c(
                                c(
                                    c(
                                        c(
                                            c(
                                                c(
                                                    c(of_str("collectRecCalls: "), n.clone()),
                                                    of_str(" ("),
                                                ),
                                                of_expr(&param),
                                            ),
                                            of_str(") → "),
                                        ),
                                        n,
                                    ),
                                    c(of_str(" ("), of_expr(&arg)),
                                ),
                                of_str(")"),
                            )
                        })?;
                        let Some(unpacked) =
                            crate::meta::args_packer::exports::unpack(&args_packer, param.clone())
                                .get()
                                .cloned()
                        else {
                            return crate::sym::elab::pre_definition::util::throw(
                                m,
                                c(
                                    of_str("Cannot unpack param, unexpected expression:"),
                                    indent_expr(&param),
                                ),
                            );
                        };
                        let Some(unpacked_arg) =
                            crate::meta::args_packer::exports::unpack(&args_packer, arg.clone())
                                .get()
                                .cloned()
                        else {
                            return crate::sym::elab::pre_definition::util::throw(
                                m,
                                c(
                                    of_str("Cannot unpack arg, unexpected expression:"),
                                    indent_expr(&arg),
                                ),
                            );
                        };
                        use lean_types::ProdApi;
                        let (caller, params) = (unpacked.fst().clone(), unpacked.snd().clone());
                        let (callee, cargs) =
                            (unpacked_arg.fst().clone(), unpacked_arg.snd().clone());
                        let caller_params = crate::meta::fixed_params::perm_build_args_as::<Expr>(
                            perm_bang(
                                &fixed_param_perms,
                                caller.to_u64().unwrap_or(u64::MAX) as usize,
                            ),
                            &ys,
                            params,
                        );
                        let callee_args = crate::meta::fixed_params::perm_build_args_as::<Expr>(
                            perm_bang(
                                &fixed_param_perms,
                                callee.to_u64().unwrap_or(u64::MAX) as usize,
                            ),
                            &ys,
                            cargs,
                        );
                        use lean_types::lean::core_m::ContextApi;
                        let r = m.inner().ctx().r#ref().clone();
                        rec_call_with_context_create(
                            m,
                            r,
                            caller,
                            caller_params,
                            callee,
                            callee_args,
                        )
                    })?;
                Ok(LArray::from_vec(calls))
            },
        )
    })();
    crate::meta::basic_state::exports::saved_state_restore(m, s)?;
    r
}

/// `solve measures calls` (its `go`): the first measure each remaining call decreases strictly
/// or keeps, with at least one strict decrease, repeatedly; `None` when none is left.
fn solve(
    m: &mut MetaM<'_>,
    measures: Vec<MutualMeasure>,
    calls: Vec<usize>,
    call: &mut dyn FnMut(&mut MetaM<'_>, usize, &MutualMeasure) -> Res<GuessLexRel>,
) -> Res<Option<Vec<MutualMeasure>>> {
    let mut measures = measures;
    let mut calls = calls;
    let mut acc: Vec<MutualMeasure> = Vec::new();
    'go: loop {
        if calls.is_empty() {
            return Ok(Some(acc));
        }
        for measure_idx in 0..measures.len() {
            let measure = measures[measure_idx].clone();
            let mut has_lt = false;
            let mut all_le = true;
            let mut todo: Vec<usize> = Vec::new();
            for &c in &calls {
                let entry = call(m, c, &measure)?;
                if entry == GuessLexRel::Lt {
                    has_lt = true;
                } else {
                    todo.push(c);
                    if entry != GuessLexRel::Le && entry != GuessLexRel::Eq {
                        all_le = false;
                        break;
                    }
                }
            }
            // no progress: the next measure
            if !(has_lt && all_le) {
                continue;
            }
            measures.remove(measure_idx);
            calls = todo;
            acc.push(measure);
            continue 'go;
        }
        return Ok(None);
    }
}

/// `guessLex preDefs unaryPreDef fixedParamPerms argsPacker`: a lexicographic order of basic
/// measures every recursive call decreases, reported to the user, or the failure explained.
#[lean_obj::lean_export("Lean.Elab.WF.guessLex", boxed)]
pub fn guess_lex(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    unary_pre_def: PreDefinition,
    fixed_param_perms: FixedParamPerms,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
) -> Res<LArray<TerminationMeasure>> {
    use crate::core::rt::message::{of_str, of_text};
    use crate::sym::elab::pre_definition::util::c;
    use lean_types::lean::meta::args_packer::basic::ArgsPackerApi;
    let mut user_var_namess: Vec<LArray<Name>> = Vec::new();
    for names in args_packer.var_namess().iter() {
        user_var_namess.push(nary_var_names(m, names)?);
    }
    crate::core::rt::trace::trace(m, WF_TRACE_CLS.get(), || {
        // `toMessageData (Array (Array Name))`: nested lists of names
        use crate::sym::elab::pre_definition::util::list_msg;
        let inner: Vec<lean_types::lean::message::MessageData> = user_var_namess
            .iter()
            .map(|ns| {
                list_msg(
                    ns.iter()
                        .map(|n| crate::data::vocab::message::message_of_name(n.clone()))
                        .collect(),
                )
            })
            .collect();
        c(of_str("varNames is: "), list_msg(inner))
    })?;
    // the recursive calls and their contexts
    let rec_calls = collect_rec_calls(m, unary_pre_def, fixed_param_perms.clone(), args_packer)?;
    let rec_calls = filter_subsumed(&rec_calls);
    // per function, the measures to use (one per non-forbidden argument)
    let pre_defs_v: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    let basic1 = simple_measures(m, &pre_defs_v, &fixed_param_perms, &user_var_namess)?;
    let basic2 = complex_measures(
        m,
        pre_defs.clone(),
        &fixed_param_perms,
        &LArray::from_vec(user_var_namess.clone()),
        &rec_calls,
    )?;
    let basic: Vec<LArray<BasicMeasure>> = basic1
        .into_iter()
        .zip(basic2.iter())
        .map(|(a, b)| {
            let mut v = a;
            v.extend(b.iter().cloned());
            LArray::from_vec(v)
        })
        .collect();
    // the measures, the function-ordering ones last
    let sizes: Vec<usize> = basic.iter().map(|b| b.len()).collect();
    let mutual_measures = generate_measures(&sizes);
    // only one plausible measure: that one
    if mutual_measures.len() == 1 {
        let tms = to_termination_measures(
            m,
            &pre_defs_v,
            &fixed_param_perms,
            &user_var_namess,
            &basic,
            &mutual_measures,
        )?;
        report_termination_measures(m, &pre_defs, tms.clone())?;
        return Ok(tms);
    }
    use lean_types::lean::elab::pre_definition::termination_hint::TerminationHintsApi;
    let fun_names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    let decr = LArray::from_vec(
        pre_defs
            .iter()
            .map(|p| p.termination().decreasing_by_q().clone())
            .collect(),
    );
    let basic_arr = LArray::from_vec(basic.clone());
    let rcs: Vec<lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallCache> = rec_calls
        .iter()
        .map(|rc| rec_call_cache_mk(&fun_names, &decr, &basic_arr, rc.clone()))
        .collect();
    let calls: Vec<usize> = (0..rcs.len()).collect();
    let solution = solve(m, mutual_measures, calls, &mut |m, i, measure| {
        inspect_call(m, &rcs[i], measure)
    })?;
    match solution {
        Some(solution) => {
            let tms = to_termination_measures(
                m,
                &pre_defs_v,
                &fixed_param_perms,
                &user_var_namess,
                &basic,
                &solution,
            )?;
            report_termination_measures(m, &pre_defs, tms.clone())?;
            Ok(tms)
        }
        None => {
            let names: Vec<Name> = fun_names.iter().cloned().collect();
            let explanation = explain_failure(m, &names, &basic, &rcs)?;
            let msg = c(
                c(
                    c(
                        of_text("Could not find a decreasing measure.\n"),
                        crate::data::vocab::message::message_of_format(explanation),
                    ),
                    of_text("\n"),
                ),
                of_text("Please use `termination_by` to specify a decreasing measure."),
            );
            crate::sym::elab::pre_definition::util::throw(m, msg)
        }
    }
}

// ------------------------------------------------------------------ `evalRecCall`

crate::name! {
    ELAB_DEFINITION_WF_TRACE = "Elab.definition.wf",
    TACTIC_DECREASING_TACTIC_KIND = "tacticDecreasing_tactic",
}

/// `withoutErrToSorry x`.
fn without_err_to_sorry_t<R>(
    t: &mut lean_types::monad::TermM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> R,
) -> R {
    use lean_types::lean::elab::term::term_elab_m::ContextApi;
    let ctx = t.ctx().clone().with_err_to_sorry(false);
    t.with_ctx(&ctx, x)
}

/// `evalRecCall`'s tactic block: `withoutRecover do applyCleanWfTactic; evalTactic tacticStx`
/// (`decreasing_by`'s tactic, else `decreasing_tactic`).
fn eval_rec_call_tactic(
    t: &mut lean_types::monad::TacticM<'_>,
    decr_tactic_q: &lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
    >,
) -> Res<()> {
    use lean_types::init::prelude::{Syntax, SyntaxApi};
    use lean_types::lean::core_m::ContextApi as _;
    use lean_types::lean::elab::pre_definition::termination_hint::DecreasingByApi;
    use lean_types::lean::elab::tactic::basic::ContextApi as _;
    let ctx = t.ctx().clone().with_recover(false);
    t.with_ctx(&ctx, |t| {
        crate::sym::elab::pre_definition::wf::basic::apply_clean_wf_tactic(t)?;
        let stx = match decr_tactic_q.get() {
            None => {
                let r = t.inner().inner().inner().ctx().r#ref().clone();
                let info = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
                slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    TACTIC_DECREASING_TACTIC_KIND.get().clone(),
                    Syntax::atom(info, lean_obj::LString::new("decreasing_tactic")),
                )
            }
            Some(d) => {
                let raw = Syntax::from_obj(d.tactic().clone().into_obj());
                let raw2 = raw.clone();
                crate::core::rt::trace::trace(
                    t.inner_mut().inner_mut(),
                    ELAB_DEFINITION_WF_TRACE.get(),
                    || {
                        crate::sym::elab::pre_definition::util::c(
                            crate::core::rt::message::of_str("Using tactic "),
                            crate::data::vocab::message_format::of_syntax(raw2),
                        )
                    },
                )?;
                raw
            }
        };
        crate::tactic::elab::tactic::basic::exports::eval_tactic_export(t, stx)?;
        Ok(())
    })
}

/// `evalRecCall callerName decrTactic? callerMeasures calleeMeasures rcc callerMeasureIdx
/// calleeMeasureIdx`: in the call's saved context, the first of `=` (by `rfl`), `<` and `≤`
/// (by the termination tactic) proven between the callee's measure on the call's arguments and
/// the caller's on its parameters, else `?`.
#[allow(clippy::too_many_arguments)]
pub fn eval_rec_call(
    m: &mut MetaM<'_>,
    caller_name: Name,
    decr_tactic_q: lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
    >,
    caller_measures: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure>,
    callee_measures: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure>,
    rcc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
    caller_measure_idx: &Nat,
    callee_measure_idx: &Nat,
) -> Res<GuessLexRel> {
    use crate::core::rt::message::{of_expr, of_str};
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        BasicMeasure, BasicMeasureApi, RecCallWithContextApi,
    };
    let pick = |ms: &LArray<BasicMeasure>, i: &Nat| -> BasicMeasure {
        match i.to_usize().and_then(|i| ms.get(i)) {
            Some(x) => x.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                crate::lean_globals::lean::elab::pre_definition::wf::guess_lex::DEFAULT
                    .get()
                    .clone()
            }
        }
    };
    let caller_measure = pick(caller_measures, caller_measure_idx);
    let callee_measure = pick(callee_measures, callee_measure_idx);
    let ctxt = rcc.ctxt().clone();
    saved_local_context_run_with(m, &ctxt, |m| {
        use lean_types::lean::elab::pre_definition::wf::guess_lex::MeasureCmpView;
        // `None`: compared as natural numbers; `Some α`: by the `WellFoundedRelation` of `α`.
        let (param, arg, wf_type) = match (caller_measure.cmp().view(), callee_measure.cmp().view())
        {
            (
                MeasureCmpView::Nat { nat_fn: caller_fn },
                MeasureCmpView::Nat { nat_fn: callee_fn },
            ) => (
                crate::data::vocab::expr2::beta(caller_fn.clone(), rcc.params().clone()),
                crate::data::vocab::expr2::beta(callee_fn.clone(), rcc.args().clone()),
                None,
            ),
            (MeasureCmpView::WfRel, MeasureCmpView::WfRel) => {
                let arg = crate::data::vocab::expr2::beta(
                    callee_measure.to_termination_measure().r#fn().clone(),
                    rcc.args().clone(),
                );
                let alpha = m.infer_type(arg.clone())?;
                let param = crate::data::vocab::expr2::beta(
                    caller_measure.to_termination_measure().r#fn().clone(),
                    rcc.params().clone(),
                );
                (param, arg, Some(alpha))
            }
            _ => {
                return crate::sym::elab::pre_definition::util::throw(
                    m,
                    of_str("evalRecCall: measures of caller and callee are compared differently"),
                );
            }
        };
        let rels: &[GuessLexRel] = if wf_type.is_some() {
            &[GuessLexRel::Eq, GuessLexRel::Lt]
        } else {
            &[GuessLexRel::Eq, GuessLexRel::Lt, GuessLexRel::Le]
        };
        {
            let (caller, callee, p, a) = (
                rcc.caller().clone(),
                rcc.callee().clone(),
                param.clone(),
                arg.clone(),
            );
            crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF_TRACE.get(), || {
                let nat = |n: &Nat| {
                    crate::data::vocab::message::message_of_format(
                        lean_types::init::data::format::basic::Format::text(
                            lean_obj::LString::new(&n.to_string()),
                        ),
                    )
                };
                crate::sym::elab::pre_definition::util::c(
                    crate::sym::elab::pre_definition::util::c(
                        crate::sym::elab::pre_definition::util::c(
                            crate::sym::elab::pre_definition::util::c(
                                crate::sym::elab::pre_definition::util::c(
                                    crate::sym::elab::pre_definition::util::c(
                                        crate::sym::elab::pre_definition::util::c(
                                            crate::sym::elab::pre_definition::util::c(
                                                of_str("inspectRecCall: "),
                                                nat(&caller),
                                            ),
                                            of_str(" ("),
                                        ),
                                        of_expr(&p),
                                    ),
                                    of_str(") → "),
                                ),
                                nat(&callee),
                            ),
                            of_str(" ("),
                        ),
                        of_expr(&a),
                    ),
                    of_str(")"),
                )
            })?;
        }
        for &rel in rels {
            let rel_expr = match &wf_type {
                None => to_nat_rel(rel),
                Some(alpha) => to_wf_rel(m, alpha, rel)?,
            };
            let goal_expr = crate::data::vocab::expr::mk_app_n(
                rel_expr,
                &LArray::from_vec(vec![arg.clone(), param.clone()]),
            );
            {
                let g = goal_expr.clone();
                crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF_TRACE.get(), || {
                    crate::sym::elab::pre_definition::util::c(
                        crate::sym::elab::pre_definition::util::c(
                            crate::sym::elab::pre_definition::util::c(
                                of_str("Goal for "),
                                crate::data::vocab::message::message_of_format(
                                    lean_types::init::data::format::basic::Format::text(
                                        lean_obj::LString::new(rel_string(rel)),
                                    ),
                                ),
                            ),
                            of_str(": "),
                        ),
                        of_expr(&g),
                    )
                })?;
            }
            crate::meta::check::exports::check(
                m,
                goal_expr.clone(),
                lean_types::init::meta_types::TransparencyMode::from_repr(0),
            )?;
            let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
                m,
                Some(goal_expr),
                2,
                Name::anonymous(),
            );
            let mvar_id = crate::data::vocab::expr::mvar_id_bang(&mvar);
            let mvar_id = crate::tactic::meta::tactic::cleanup::exports::cleanup_core(
                m,
                mvar_id,
                LArray::new(),
                true,
            )?;
            let attempt = (|| -> Res<()> {
                if rel == GuessLexRel::Eq {
                    crate::meta::meta_tactic::refl::exports::refl(m, mvar_id.clone(), true)?;
                } else {
                    let caller_name = caller_name.clone();
                    let d = decr_tactic_q.clone();
                    let goal = mvar_id.clone();
                    crate::sym::elab::pre_definition::wf::fix::term_elab_run_default(m, |t| {
                        // `Term.withDeclName callerName do …`: its Lean values are captures
                        let caps = vec![goal.into_obj(), d.into_obj()];
                        let body = lean_obj::closure::Closure::from_monadic_fn_with::<
                            lean_types::monad::TermFamily,
                        >(caps, 0, |t, caps, _| {
                            let goal = lean_types::lean::expr::MVarId::cast_ref(&caps[0]).clone();
                            let d = lean_types::Option::<
                                lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
                            >::cast_ref(&caps[1])
                            .clone();
                            without_err_to_sorry_t(t, |t| -> Res<()> {
                                let tac = lean_obj::closure::Closure::from_monadic_fn_with::<
                                    lean_types::monad::TacticFamily,
                                >(vec![d.into_obj()], 0, |t, caps, _| {
                                    let d = lean_types::Option::<
                                        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
                                    >::cast_ref(&caps[0])
                                    .clone();
                                    eval_rec_call_tactic(t, &d)
                                        .map(|()| lean_obj::Obj::boxed(0))
                                        .map_err(|e| e.into_obj())
                                });
                                let remaining =
                                    crate::tactic::elab::tactic::basic::exports::tactic_run(t, goal, tac.into_obj())?;
                                for _ in remaining.iter() {
                                    return crate::sym::elab::pre_definition::util::throw(
                                        t.inner_mut(),
                                        of_str("goal not solved"),
                                    );
                                }
                                Ok(())
                            })
                            .map(|()| lean_obj::Obj::boxed(0))
                            .map_err(|e| e.into_obj())
                        });
                        crate::elab::term::term_elab_m::with_decl_name(
                            t,
                            caller_name,
                            body.into_obj(),
                        )?;
                        Ok(())
                    })?;
                }
                crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF_TRACE.get(), || {
                    of_str("inspectRecCall: success!")
                })?;
                Ok(())
            })();
            match attempt {
                Ok(()) => return Ok(rel),
                Err(e) if caught(&e) => {
                    let g = mvar_id.clone();
                    crate::core::rt::trace::trace(m, ELAB_DEFINITION_WF_TRACE.get(), || {
                        crate::sym::elab::pre_definition::util::c(
                            crate::sym::elab::pre_definition::util::c(
                                crate::sym::elab::pre_definition::util::c(
                                    crate::sym::elab::pre_definition::util::c(
                                        crate::sym::elab::pre_definition::util::c(
                                            of_str("Did not find "),
                                            crate::data::vocab::message::message_of_format(
                                                lean_types::init::data::format::basic::Format::text(
                                                    lean_obj::LString::new(rel_string(rel)),
                                                ),
                                            ),
                                        ),
                                        of_str(" proof. Goal:"),
                                    ),
                                    crate::tactic::elab::tactic::basic::exports::goals_to_message_data(
                                        lean_types::List::from_vec(vec![g]),
                                    ),
                                ),
                                of_str("\nError:"),
                            ),
                            crate::data::vocab::message::indent_d(
                                crate::env::exception::to_message_data(e),
                            ),
                        )
                    })?;
                }
                Err(e) => return Err(e),
            }
        }
        Ok(GuessLexRel::NoIdea)
    })
}

/// `evalRecCall`'s entry.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.evalRecCall", boxed, ret_repr = u8)]
pub fn entry_eval_rec_call(
    m: &mut MetaM<'_>,
    caller_name: Name,
    decr_tactic_q: lean_types::Option<
        lean_types::lean::elab::pre_definition::termination_hint::DecreasingBy,
    >,
    caller_measures: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure>,
    callee_measures: &LArray<lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure>,
    rcc: lean_types::lean::elab::pre_definition::wf::guess_lex::RecCallWithContext,
    caller_measure_idx: &Nat,
    callee_measure_idx: &Nat,
) -> Res<GuessLexRel> {
    eval_rec_call(
        m,
        caller_name,
        decr_tactic_q,
        caller_measures,
        callee_measures,
        rcc,
        caller_measure_idx,
        callee_measure_idx,
    )
}

/// `measureHeader measure` (`StateT (Nat × String) MetaM`)'s entry.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.measureHeader", boxed)]
pub fn entry_measure_header(
    m: &mut MetaM<'_>,
    measure: BasicMeasure,
    st: lean_types::Prod<Nat, lean_obj::LString>,
) -> Res<lean_types::Prod<lean_obj::LString, lean_types::Prod<Nat, lean_obj::LString>>> {
    let i = st.fst().clone();
    let footer = st.snd().clone();
    let s = basic_measure_to_string(m, &measure)?;
    if s.chars().count() > 5 {
        let i = i.add(&Nat::small(1));
        let footer = lean_obj::LString::new(&format!("{}#{}: {}\n", footer.as_str(), i, s));
        let r = lean_obj::LString::new(&format!("#{i}"));
        Ok(lean_types::Prod::new(r, lean_types::Prod::new(i, footer)))
    } else {
        Ok(lean_types::Prod::new(
            lean_obj::LString::new(&s),
            lean_types::Prod::new(i, footer),
        ))
    }
}

/// `withUserNames xs ns k`'s entry, `k` a Lean `MetaM` action.
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.withUserNames", erased = [0], boxed, red_arg(x1 borrowed, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
pub fn entry_with_user_names(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    ns: LArray<Name>,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let xs: Vec<Expr> = xs.iter().cloned().collect();
    with_user_names(m, &xs, &ns, |m| {
        lean_obj::closure::Closure::from_obj(k)
            .call(m, Vec::new())
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

// ----- `solve` and its `go`, monad-generic (`[Monad m]`: each call's relation comes from `m`)

/// `x >>= k` through a `Monad m` dictionary, `k` a Rust continuation over `caps`.
fn solve_bind(
    inst: &lean_obj::Obj,
    x: lean_obj::Obj,
    caps: Vec<lean_obj::Obj>,
    k: impl Fn(&[lean_obj::Obj], lean_obj::Obj) -> lean_obj::Obj + Send + Sync + 'static,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{BindApi as _, MonadApi as _};
    let monad = lean_types::init::prelude::Monad::<lean_obj::Obj>::cast_ref(inst);
    let k =
        lean_obj::closure::Closure::from_fn_with(caps, 1, move |c, mut args| k(c, args.remove(0)));
    lean_obj::closure::Closure::cast_ref(monad.to_bind().bind()).apply4(
        lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0),
        x,
        k.into_obj(),
    )
}

/// `pure a` through a `Monad m` dictionary.
fn solve_pure(inst: &lean_obj::Obj, a: lean_obj::Obj) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{ApplicativeApi as _, MonadApi as _, PureApi as _};
    let monad = lean_types::init::prelude::Monad::<lean_obj::Obj>::cast_ref(inst);
    lean_obj::closure::Closure::cast_ref(monad.to_applicative().to_pure().pure())
        .apply2(lean_obj::Obj::boxed(0), a)
}

fn solve_usize(o: &lean_obj::Obj) -> usize {
    o.unbox().unwrap_or(usize::MAX)
}

/// `go`'s body from the measure at `idx` on (the outer `for`; `none` past the last one). The
/// captures are `[inst, measures, calls, acc]`.
fn solve_measures(st: [lean_obj::Obj; 4], idx: usize) -> lean_obj::Obj {
    let measures = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&st[1]);
    if idx >= measures.len() {
        return solve_pure(
            &st[0],
            lean_obj::Value::into_obj(lean_types::Option::<lean_obj::Obj>::none()),
        );
    }
    solve_calls(st, idx, 0, false, true, lean_obj::LArray::new())
}

/// The inner `for` over the calls at measure `idx`, from call `j` on.
fn solve_calls(
    st: [lean_obj::Obj; 4],
    idx: usize,
    j: usize,
    has_lt: bool,
    all_le: bool,
    todo: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let calls = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&st[2]);
    let Some(call) = calls.get(j).cloned() else {
        return solve_after_calls(st, idx, has_lt, all_le, todo);
    };
    let measure = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&st[1])
        .get(idx)
        .cloned()
        .expect("the measure index is in range");
    let x = lean_obj::closure::Closure::cast_ref(&call).apply1(measure);
    let inst = st[0].clone();
    let mut caps: Vec<lean_obj::Obj> = st.to_vec();
    caps.extend([
        lean_obj::Obj::boxed(idx),
        lean_obj::Obj::boxed(j),
        lean_obj::Obj::boxed(has_lt as usize),
        lean_obj::Obj::boxed(all_le as usize),
        todo.into_obj(),
    ]);
    solve_bind(&inst, x, caps, |c, entry| {
        let st = [c[0].clone(), c[1].clone(), c[2].clone(), c[3].clone()];
        let (idx, j) = (solve_usize(&c[4]), solve_usize(&c[5]));
        let (has_lt, all_le) = (solve_usize(&c[6]) == 1, solve_usize(&c[7]) == 1);
        let todo = lean_obj::LArray::<lean_obj::Obj>::from_obj(c[8].clone());
        // `GuessLexRel`: `lt`, `eq`, `le`, `no_idea`, compiled as its constructor index
        let entry = entry.unbox().unwrap_or(usize::MAX);
        if entry == 0 {
            return solve_calls(st, idx, j + 1, true, all_le, todo);
        }
        let call = lean_obj::LArray::<lean_obj::Obj>::cast_ref(&st[2])
            .get(j)
            .cloned()
            .expect("the call index is in range");
        let todo = todo.push(call);
        if entry != 2 && entry != 1 {
            // `break`
            return solve_after_calls(st, idx, has_lt, false, todo);
        }
        solve_calls(st, idx, j + 1, has_lt, all_le, todo)
    })
}

/// After the inner `for`: the next measure (`continue`) unless this one decreases one call
/// strictly and the others not at all, else `go` on without it.
fn solve_after_calls(
    st: [lean_obj::Obj; 4],
    idx: usize,
    has_lt: bool,
    all_le: bool,
    todo: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    if !(has_lt && all_le) {
        return solve_measures(st, idx + 1);
    }
    let [inst, measures, _, acc] = st;
    let measures = lean_obj::LArray::<lean_obj::Obj>::from_obj(measures);
    let measure = measures
        .get(idx)
        .cloned()
        .expect("the measure index is in range");
    let measures2 = slean_init::core_data::init::data::array::basic::array_erase_idx_if_in_bounds(
        measures,
        lean_obj::Nat::from_u64(idx as u64),
    );
    let acc = lean_obj::LArray::<lean_obj::Obj>::from_obj(acc).push(measure);
    solve_go(inst, measures2, todo, acc)
}

/// `solve.go measures calls acc`.
fn solve_go(
    inst: lean_obj::Obj,
    measures: lean_obj::LArray<lean_obj::Obj>,
    calls: lean_obj::LArray<lean_obj::Obj>,
    acc: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    if calls.is_empty() {
        return solve_pure(&inst, lean_types::Option::some(acc.into_obj()).into_obj());
    }
    solve_measures(
        [inst, measures.into_obj(), calls.into_obj(), acc.into_obj()],
        0,
    )
}

/// `solve measures calls` in any `[Monad m]`: the measures, in order, that make every call
/// decrease (`go measures calls #[]`).
#[lean_obj::lean_export("Lean.Elab.WF.GuessLex.solve", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn entry_solve_generic(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    measures: lean_obj::LArray<lean_obj::Obj>,
    calls: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    solve_go(inst.into_obj(), measures, calls, lean_obj::LArray::new())
}

/// `solve.go measures calls acc` in any `[Monad m]`.
#[lean_obj::lean_export("_private.Lean.Elab.PreDefinition.WF.GuessLex.0.Lean.Elab.WF.GuessLex.solve.go", erased = [0, 1], red_arg(x2, x3, x4, x5))]
pub fn entry_solve_go_generic(
    inst: lean_types::init::prelude::Monad<lean_obj::Obj>,
    measures: lean_obj::LArray<lean_obj::Obj>,
    calls: lean_obj::LArray<lean_obj::Obj>,
    acc: lean_obj::LArray<lean_obj::Obj>,
) -> lean_obj::Obj {
    solve_go(inst.into_obj(), measures, calls, acc)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "guess_lex/derived.rs"]
pub mod derived;
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::import! {
        fn f_l_lean_expr_const_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp", module = "Lean.Elab.PreDefinition.WF.GuessLex")] pub c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp" = {
        let x_1 = c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default", module = "Lean.Elab.PreDefinition.WF.GuessLex")] pub c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default" = {
        let x_1 = c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_3();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_0 "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default._closed_0" = {
        let x_1 = s("_inhabitedExprDummy");
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_1 "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default._closed_1" = {
        let x_1 = c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_0();
        let x_2 = f_l_lean_name_mkstr1(x_1.clone());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_2 "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default._closed_2" = {
        let x_1 = boxed(0);
        let x_2 = c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_1();
        let x_3 = f_l_lean_expr_const_override(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_3 "Lean.Elab.WF.GuessLex.instInhabitedMeasureCmp.default._closed_3" = {
        let x_1 = c_l_lean_elab_wf_guesslex_instinhabitedmeasurecmp_default_closed_2();
        let x_2 = ctor(0, [x_1.clone()], 0).finish();
        x_2
    } }
}
