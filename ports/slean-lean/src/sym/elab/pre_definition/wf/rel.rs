//! Port of `checkCodomains` from Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/Rel.lean`
//! (Copyright (c) 2021 Microsoft Corporation, Apache 2.0): the termination measures' codomains,
//! which must not depend on the varying parameters and must agree across a mutual block.
//! `elabWFRel` (its continuation under `withDeclName`) stays compiled.

use crate::core::rt::message::{indent_expr, of_str};
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::with_ref;
use crate::sym::elab::pre_definition::util::{NatExt, Res, c, throw};
use lean_obj::{LArray, Nat, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::elab::pre_definition::termination_measure::{
    TerminationMeasure, TerminationMeasureApi,
};
use lean_types::lean::expr::Expr;
use lean_types::monad::{MetaM, TermM};
use lean_types::prelude::*;

const ASSERT: &str = "PANIC at Lean.Elab.WF.checkCodomains Lean.Elab.PreDefinition.WF.Rel:33:6: assertion violation: xs.size = arity\n      ";

/// `checkCodomains names fixedParamPerms fixedArgs arities termMeasures`: the common codomain
/// of the termination measures.
pub fn check_codomains(
    m: &mut MetaM<'_>,
    names: &[Name],
    fpp: &FixedParamPerms,
    fixed_args: &LArray<Expr>,
    arities: &[Nat],
    term_measures: &[TerminationMeasure],
) -> Res<Expr> {
    let mut codomains: Vec<Expr> = Vec::new();
    let n = names.len().min(arities.len()).min(term_measures.len());
    for fun_idx in 0..n {
        let (name, arity, tm) = (&names[fun_idx], &arities[fun_idx], &term_measures[fun_idx]);
        let measure_type = m.infer_type(tm.r#fn().clone())?;
        let perm = match fpp.perms().get(fun_idx) {
            Some(p) => p.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                LArray::from_vec(Vec::new())
            }
        };
        let measure_type = crate::meta::fixed_params::perm_instantiate_forall(
            m,
            perm,
            measure_type,
            fixed_args.clone(),
        )?;
        let arity_n = arity.to_usize().unwrap_or(usize::MAX);
        let mt = measure_type.clone();
        let codomain = m.forall_telescope_reducing_aux(
            measure_type,
            Some(arity_n),
            false,
            false,
            |m, xs, codomain| {
                if xs.len() != arity_n {
                    return crate::core::rt::monad_env::panic_throw_default(
                        lean_obj::LString::new(ASSERT),
                    );
                }
                let fvars: Vec<lean_types::lean::expr::FVarId> = xs
                    .iter()
                    .map(crate::data::vocab::expr::fvar_id_bang)
                    .collect();
                let p = crate::sym::elab::pre_definition::util::fvar_set_pred(fvars, false);
                if crate::data::vocab::expr2::has_any_fvar(codomain.clone(), p.into_obj()) {
                    let msg = c(
                        c(
                            of_str("The termination measure's type must not depend on the "),
                            c(
                                c(
                                    c(
                                        of_str("function's varying parameters, but "),
                                        crate::data::vocab::message::message_of_name(name.clone()),
                                    ),
                                    of_str("'s termination measure does:"),
                                ),
                                c(indent_expr(&mt), of_str("\n")),
                            ),
                        ),
                        of_str("Try using `sizeOf` explicitly"),
                    );
                    return with_ref(m, tm.r#ref(), |m| throw(m, msg));
                }
                Ok(codomain)
            },
        )?;
        codomains.push(codomain);
    }
    let codomain0 = crate::sym::elab::pre_definition::util::get_bang(&codomains, 0);
    for i in 1..codomains.len() {
        if !crate::meta::basic_misc::exports::is_def_eq_guarded(
            m,
            codomain0.clone(),
            codomains[i].clone(),
        )? {
            let name_at = |j: usize| match names.get(j) {
                Some(n) => n.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    Name::anonymous()
                }
            };
            let msg = c(
                c(
                    c(
                        c(
                            of_str("The termination measures of mutually recursive functions "),
                            c(
                                c(
                                    of_str(
                                        "must have the same return type, but the termination measure of ",
                                    ),
                                    crate::data::vocab::message::message_of_name(name_at(0)),
                                ),
                                of_str(" has type"),
                            ),
                        ),
                        c(indent_expr(&codomain0), of_str("\n")),
                    ),
                    c(
                        c(
                            c(
                                of_str("while the termination measure of "),
                                crate::data::vocab::message::message_of_name(name_at(i)),
                            ),
                            of_str(" has type"),
                        ),
                        c(indent_expr(&codomains[i]), of_str("\n")),
                    ),
                ),
                of_str("Try using `sizeOf` explicitly"),
            );
            let r = match term_measures.get(i) {
                Some(t) => t.r#ref().clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    crate::lean_globals::lean::elab::pre_definition::termination_measure::INST_INHABITED_TERMINATION_MEASURE.get().default().r#ref().clone()
                }
            };
            return with_ref(m, &r, |m| throw(m, msg));
        }
    }
    Ok(codomain0)
}

// ----- C entries (the compiled signatures' argument forms)

/// `checkCodomains names fixedParamPerms fixedArgs arities termMeasures`.
#[lean_obj::lean_export("Lean.Elab.WF.checkCodomains", boxed)]
pub fn entry_check_codomains(
    m: &mut TermM<'_>,
    names: &LArray<Name>,
    fpp: &FixedParamPerms,
    fixed_args: LArray<Expr>,
    arities: LArray<Nat>,
    term_measures: LArray<TerminationMeasure>,
) -> Res<Expr> {
    let names: Vec<Name> = names.iter().cloned().collect();
    let arities: Vec<Nat> = arities.iter().cloned().collect();
    let tms: Vec<TerminationMeasure> = term_measures.iter().cloned().collect();
    check_codomains(m.inner_mut(), &names, fpp, &fixed_args, &arities, &tms)
}

crate::name! {
    WELL_FOUNDED_RELATION = "WellFoundedRelation",
    INV_IMAGE = "invImage",
}

/// `elabWFRel declNames unaryPreDefName fixedParamPerms fixedArgs argsPacker argType termMeasures k`:
/// the well-founded relation `invImage (packed measures) (WellFoundedRelation β)` for the
/// measures' common codomain `β`, given to `k`, under `withDeclName unaryPreDefName`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.WF.elabWFRel", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, void), red_arg_boxed)]
pub fn elab_wf_rel(
    m: &mut TermM<'_>,
    decl_names: LArray<Name>,
    unary_pre_def_name: Name,
    fixed_param_perms: FixedParamPerms,
    fixed_args: LArray<Expr>,
    args_packer: lean_types::lean::meta::args_packer::basic::ArgsPacker,
    arg_type: Expr,
    term_measures: LArray<TerminationMeasure>,
    k: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    // run by `withDeclName`: its Lean values are the closure's captures (spec 003 FR13)
    let caps = vec![
        decl_names.into_obj(),
        fixed_param_perms.into_obj(),
        fixed_args.into_obj(),
        args_packer.into_obj(),
        arg_type.into_obj(),
        term_measures.into_obj(),
        k,
    ];
    let body = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        caps,
        0,
        |m, caps, _| {
            elab_wf_rel_body(
                m,
                LArray::<Name>::cast_ref(&caps[0]),
                FixedParamPerms::cast_ref(&caps[1]),
                LArray::<Expr>::cast_ref(&caps[2]),
                lean_types::lean::meta::args_packer::basic::ArgsPacker::cast_ref(&caps[3]),
                Expr::cast_ref(&caps[4]),
                LArray::<TerminationMeasure>::cast_ref(&caps[5]),
                &caps[6],
            )
            .map_err(|e| e.into_obj())
        },
    );
    crate::elab::term::term_elab_m::with_decl_name(m, unary_pre_def_name, body.into_obj())
}

#[allow(clippy::too_many_arguments)]
fn elab_wf_rel_body(
    m: &mut TermM<'_>,
    decl_names: &LArray<Name>,
    fixed_param_perms: &FixedParamPerms,
    fixed_args: &LArray<Expr>,
    args_packer: &lean_types::lean::meta::args_packer::basic::ArgsPacker,
    arg_type: &Expr,
    term_measures: &LArray<TerminationMeasure>,
    k: &lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasureApi;
    use lean_types::lean::expr::ExprApi;
    use lean_types::lean::meta::args_packer::basic::ArgsPackerApi;
    let alpha = arg_type.clone();
    let u = crate::meta::infer_type::exports::get_level(m.inner_mut(), alpha.clone())?;
    let names: Vec<Name> = decl_names.iter().cloned().collect();
    let var_namess: Vec<Vec<Name>> = args_packer
        .var_namess()
        .iter()
        .map(|ns| ns.iter().cloned().collect())
        .collect();
    let arities: Vec<Nat> = var_namess
        .iter()
        .map(|ns| Nat::from_u64(ns.len() as u64))
        .collect();
    let tms: Vec<TerminationMeasure> = term_measures.iter().cloned().collect();
    let beta = check_codomains(
        m.inner_mut(),
        &names,
        fixed_param_perms,
        fixed_args,
        &arities,
        &tms,
    )?;
    let v = crate::meta::infer_type::exports::get_level(m.inner_mut(), beta.clone())?;
    let perms: Vec<LArray<lean_types::Option<Nat>>> =
        fixed_param_perms.perms().iter().cloned().collect();
    let mut fns = Vec::with_capacity(tms.len());
    for (i, measure) in tms.iter().enumerate() {
        let perm = match perms.get(i) {
            Some(p) => p.clone(),
            None => {
                crate::sym::sym_m::lean_panic("Error: index out of bounds");
                LArray::new()
            }
        };
        fns.push(crate::meta::fixed_params::perm_instantiate_lambda(
            m.inner_mut(),
            perm,
            measure.r#fn().clone(),
            fixed_args.clone(),
        )?);
    }
    let packed_f = crate::meta::args_packer::uncurry_nd(m.inner_mut(), &var_namess, &fns)?;
    let wf_ty = Expr::app(
        Expr::r#const(
            WELL_FOUNDED_RELATION.get().clone(),
            lean_types::List::from_vec(vec![v.clone()]),
        ),
        beta.clone(),
    );
    let inst = crate::meta::synth_instance::synth_instance(m.inner_mut(), wf_ty, None)?;
    let rel = crate::data::vocab::expr::mk_app_n(
        Expr::r#const(
            INV_IMAGE.get().clone(),
            lean_types::List::from_vec(vec![u, v]),
        ),
        &LArray::from_vec(vec![alpha, beta, packed_f, inst]),
    );
    let rel = m.inner_mut().instantiate_mvars(rel);
    lean_obj::closure::Closure::from_obj(k.clone())
        .into_call(m, vec![rel.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}
