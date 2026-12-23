//! Port of `mutualName`, `packMutual`, `varyingVarNames` and `preDefsFromUnaryNonRec` from Lean
//! v4.37.0's `src/Lean/Elab/PreDefinition/WF/PackMutual.lean` (Copyright (c) 2021 Microsoft
//! Corporation, Apache 2.0): the mutual block of a well-founded definition packed into one unary
//! function, and the original functions recovered from it. `packCalls` (a `Meta.transform`
//! pass) and `withAppN` stay compiled.

use crate::core::rt::message::of_expr;
use crate::meta::basic::MetaOps;
use crate::sym::elab::pre_definition::structural::b_rec_on::{
    lambda_telescope, mk_app_n, mk_forall_fvars, mk_lambda_fvars,
};
use crate::sym::elab::pre_definition::structural::main::fixed_forall_telescope;
use crate::sym::elab::pre_definition::util::{NatExt, Res, c};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::{FixedParamPerms, FixedParamPermsApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::args_packer::basic::ArgsPacker;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::name! {
    WF_CLS = "Elab.definition.wf",
    MUTUAL = "_mutual",
    UNARY = "_unary",
}

type Perm = LArray<lean_types::Option<Nat>>;

fn panic_default<T: Clone>(msg: &str, d: T) -> T {
    crate::sym::sym_m::lean_panic(msg);
    d
}

/// `fixedParamPerms.perms[i]!`.
fn perm_bang(fpp: &FixedParamPerms, i: usize) -> Perm {
    match fpp.perms().get(i) {
        Some(p) => p.clone(),
        None => panic_default("Error: index out of bounds", LArray::from_vec(Vec::new())),
    }
}

/// `preDefs[i]!`.
fn pre_def_bang(pre_defs: &LArray<PreDefinition>, i: usize) -> PreDefinition {
    match pre_defs.get(i) {
        Some(p) => p.clone(),
        None => panic_default(
            "Error: index out of bounds",
            crate::lean_globals::lean::elab::pre_definition::basic::INST_INHABITED_PRE_DEFINITION
                .get()
                .default()
                .clone(),
        ),
    }
}

/// `mutualName fixedParamPerms argsPacker preDefs`: the name of the packed function.
pub fn mutual_name(
    fpp: &FixedParamPerms,
    args_packer: &ArgsPacker,
    pre_defs: &LArray<PreDefinition>,
) -> Name {
    let first = pre_def_bang(pre_defs, 0).decl_name().clone();
    if crate::meta::fixed_params::perms_fixed_are_prefix(fpp.clone())
        && crate::meta::args_packer::exports::only_one_unary(args_packer)
    {
        return first;
    }
    let n = crate::meta::args_packer::exports::num_funcs(args_packer);
    if n.to_usize().is_none_or(|n| n > 1) {
        slean_init::core_data::init::prelude::name_append(first, MUTUAL.get().clone())
    } else {
        slean_init::core_data::init::prelude::name_append(first, UNARY.get().clone())
    }
}

/// `packMutual fixedParamPerms argsPacker preDefs`: one unary function for the whole block,
/// added as an axiom, its body's recursive calls packed.
pub fn pack_mutual(
    m: &mut MetaM<'_>,
    fpp: &FixedParamPerms,
    args_packer: &ArgsPacker,
    pre_defs: &LArray<PreDefinition>,
) -> Res<PreDefinition> {
    let new_fn = mutual_name(fpp, args_packer, pre_defs);
    let first = pre_def_bang(pre_defs, 0);
    if lean_types::externs::init::prelude::name_beq(&new_fn, first.decl_name()) {
        return Ok(first);
    }
    let perm0 = perm_bang(fpp, 0);
    fixed_forall_telescope(m, &perm0, first.r#type().clone(), |m, ys| {
        let ys_arr = LArray::from_vec(ys.clone());
        let mut types = Vec::with_capacity(pre_defs.len());
        for (i, p) in pre_defs.iter().enumerate() {
            let perm = perm_bang(fpp, i);
            types.push(crate::meta::fixed_params::perm_instantiate_forall(
                m,
                perm,
                p.r#type().clone(),
                ys_arr.clone(),
            )?);
        }
        let mut vals = Vec::with_capacity(pre_defs.len());
        for (i, p) in pre_defs.iter().enumerate() {
            let perm = perm_bang(fpp, i);
            vals.push(crate::meta::fixed_params::perm_instantiate_lambda(
                m,
                perm,
                p.value().clone(),
                ys_arr.clone(),
            )?);
        }
        let ty = crate::meta::args_packer::exports::uncurry_type(
            m,
            args_packer,
            &LArray::from_vec(types),
        )?;
        let ty = mk_forall_fvars(m, &ys, ty)?;
        let pre_def_new = first.clone().with_decl_name(new_fn.clone()).with_type(ty);
        crate::elab::pre_definition::basic::add_as_axiom(m, pre_def_new.clone())?;
        let us = first
            .level_params()
            .iter()
            .cloned()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, n| {
                lean_types::List::cons(lean_types::lean::level::Level::param(n.clone()), l)
            });
        let f = mk_app_n(Expr::r#const(new_fn.clone(), us), &ys);
        let value =
            crate::meta::args_packer::exports::uncurry(m, args_packer, &LArray::from_vec(vals))?;
        let names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
        let value = crate::sym::elab::pre_definition::wf::pack_mutual::entry_pack_calls(
            m,
            fpp.clone(),
            args_packer.clone(),
            names,
            f,
            value,
        )?;
        let value = mk_lambda_fvars(m, &ys, value)?;
        Ok(pre_def_new.with_value(value))
    })
}

const VARYING: &str = "PANIC at Lean.Elab.WF.varyingVarNames Lean.Elab.PreDefinition.WF.PackMutual";

/// `varyingVarNames fixedParamPerms preDefIdx preDef`: the names of the varying parameters
/// (from the type, for the arity of the value).
pub fn varying_var_names(
    m: &mut MetaM<'_>,
    fpp: &FixedParamPerms,
    pre_def_idx: &Nat,
    pre_def: &PreDefinition,
) -> Res<LArray<Name>> {
    let arity = lambda_telescope(m, pre_def.value().clone(), |_, xs, _| Ok(xs.len()))?;
    let idx = pre_def_idx.to_usize().unwrap_or(usize::MAX);
    m.forall_telescope_reducing_aux(pre_def.r#type().clone(), Some(arity), false, false, |m, xs, _| {
        if xs.len() != arity {
            return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(&format!("{VARYING}:119:4: assertion violation: xs.size = arity\n    ")));
        }
        let perm = perm_bang(fpp, idx);
        if perm.len() != arity {
            return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(&format!(
                "{VARYING}:120:4: assertion violation: fixedParamPerms.perms[preDefIdx]!.size = arity\n    "
            )));
        }
        let mut ns = Vec::new();
        for (x, info) in xs.iter().zip(perm.iter()) {
            if info.get().is_some() {
                continue;
            }
            let id = crate::data::vocab::expr::fvar_id_bang(x);
            ns.push(crate::meta::meta_basic::exports::fvar_id_get_user_name(m, id)?);
        }
        Ok(LArray::from_vec(ns))
    })
}

const UNARY_NON_REC: &str =
    "PANIC at Lean.Elab.WF.preDefsFromUnaryNonRec Lean.Elab.PreDefinition.WF.PackMutual";

/// `preDefsFromUnaryNonRec fixedParamPerms argsPacker preDefs unaryPreDefNonRec`: the original
/// functions as projections of the (non-recursive) packed one, which is added as an axiom
/// meanwhile.
pub fn pre_defs_from_unary_non_rec(
    m: &mut MetaM<'_>,
    fpp: &FixedParamPerms,
    args_packer: &ArgsPacker,
    pre_defs: &LArray<PreDefinition>,
    unary: &PreDefinition,
) -> Res<LArray<PreDefinition>> {
    crate::env::monad_env::without_modifying_env(m, |m| {
        let us = unary
            .level_params()
            .iter()
            .cloned()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, n| {
                lean_types::List::cons(lean_types::lean::level::Level::param(n.clone()), l)
            });
        crate::elab::pre_definition::basic::add_as_axiom(m, (*unary).clone())?;
        let mut out = Vec::with_capacity(pre_defs.len());
        for (fidx, pre_def) in pre_defs.iter().enumerate() {
            let perm = perm_bang(fpp, fidx);
            let arity = perm.len();
            let us2 = us.clone();
            let value = m.forall_telescope_reducing_aux(pre_def.r#type().clone(), Some(arity), false, false, |m, params, _| {
                if arity != params.len() {
                    return crate::core::rt::monad_env::panic_throw_default(lean_obj::LString::new(&format!("{UNARY_NON_REC}:135:8: assertion violation: arity = params.size\n        ")));
                }
                let params_arr = LArray::from_vec(params.to_vec());
                let xs = crate::meta::fixed_params::perm_pick_fixed_as(&perm, &params_arr);
                let ys = ::lean_obj::retype(crate::meta::fixed_params::perm_pick_varying(&perm, ::lean_obj::retype_ref(&params_arr)));
                let xs: Vec<Expr> = xs.iter().cloned().collect();
                let value = mk_app_n(Expr::r#const(unary.decl_name().clone(), us2), &xs);
                let value = crate::meta::args_packer::exports::curry_proj(m, args_packer, value, Nat::from_u64(fidx as u64))?;
                let value = crate::data::vocab::expr2::beta(value, ys);
                mk_lambda_fvars(m, params, value)
            })?;
            {
                let (n, v) = (pre_def.decl_name().clone(), value.clone());
                crate::core::rt::trace::trace(m, WF_CLS.get(), || {
                    c(
                        c(
                            crate::data::vocab::message::message_of_name(n.clone()),
                            crate::core::rt::message::of_str(" := "),
                        ),
                        of_expr(&v),
                    )
                })?;
            }
            out.push(pre_def.clone().with_value(value));
        }
        Ok(LArray::from_vec(out))
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `mutualName fixedParamPerms argsPacker preDefs`.
#[lean_obj::lean_export("Lean.Elab.WF.mutualName", boxed)]
pub fn entry_mutual_name(
    fpp: FixedParamPerms,
    args_packer: &ArgsPacker,
    pre_defs: &LArray<PreDefinition>,
) -> Name {
    mutual_name(&fpp, args_packer, pre_defs)
}

/// `packMutual fixedParamPerms argsPacker preDefs`.
#[lean_obj::lean_export("Lean.Elab.WF.packMutual", boxed)]
pub fn entry_pack_mutual(
    m: &mut MetaM<'_>,
    fpp: FixedParamPerms,
    args_packer: ArgsPacker,
    pre_defs: LArray<PreDefinition>,
) -> Res<PreDefinition> {
    pack_mutual(m, &fpp, &args_packer, &pre_defs)
}

/// `varyingVarNames fixedParamPerms preDefIdx preDef`.
#[lean_obj::lean_export("Lean.Elab.WF.varyingVarNames", boxed)]
pub fn entry_varying_var_names(
    m: &mut MetaM<'_>,
    fpp: FixedParamPerms,
    pre_def_idx: Nat,
    pre_def: PreDefinition,
) -> Res<LArray<Name>> {
    varying_var_names(m, &fpp, &pre_def_idx, &pre_def)
}

/// `preDefsFromUnaryNonRec fixedParamPerms argsPacker preDefs unaryPreDefNonRec`.
#[lean_obj::lean_export("Lean.Elab.WF.preDefsFromUnaryNonRec", boxed)]
pub fn entry_pre_defs_from_unary_non_rec(
    m: &mut MetaM<'_>,
    fpp: FixedParamPerms,
    args_packer: ArgsPacker,
    pre_defs: LArray<PreDefinition>,
    unary: PreDefinition,
) -> Res<LArray<PreDefinition>> {
    pre_defs_from_unary_non_rec(m, &fpp, &args_packer, &pre_defs, &unary)
}

/// `withAppN n e k`: `k` on `e`'s first `n` arguments, re-applied to the rest; with fewer than `n`
/// arguments, `e` eta-expanded by the missing ones (an error when its type has too few binders).
pub fn with_app_n(
    m: &mut MetaM<'_>,
    n: usize,
    e: &Expr,
    k: impl FnOnce(&mut MetaM<'_>, LArray<Expr>) -> Res<Expr>,
) -> Res<Expr> {
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    if n <= args.len() {
        let first = LArray::from_vec(args.iter().take(n).cloned().collect());
        let e2 = k(m, first)?;
        let rest = LArray::from_vec(args.iter().skip(n).cloned().collect());
        return Ok(crate::data::vocab::expr::mk_app_n(e2, &rest));
    }
    let missing = n - args.len();
    let ty = crate::meta::infer_type::exports::infer_type_imp(m, e.clone())?;
    m.forall_telescope_reducing_aux(ty, Some(missing), false, false, |m, xs, _| {
        if xs.len() < missing {
            let msg = crate::core::rt::message::of_str("Failed to eta-expand partial application");
            return crate::meta::imports::throw_error_meta(m, msg);
        }
        let mut all: Vec<Expr> = args.iter().cloned().collect();
        all.extend(xs.iter().cloned());
        let e2 = k(m, LArray::from_vec(all))?;
        crate::meta::binding::exports::mk_lambda_fvars(
            m,
            &LArray::from_vec(xs.to_vec()),
            e2,
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

/// `withAppN` as an entry (`k` a compiled closure).
#[lean_obj::lean_export("Lean.Elab.WF.withAppN", boxed)]
pub fn entry_with_app_n(m: &mut MetaM<'_>, n: Nat, e: Expr, k: lean_obj::Obj) -> Res<Expr> {
    use lean_obj::Value as _;
    let n = n.to_small().unwrap_or(usize::MAX);
    with_app_n(m, n, &e, |m, args| {
        lean_obj::closure::Closure::from_obj(k)
            .into_call(m, vec![args.into_obj()])
            .map(Expr::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
    })
}

/// `packCalls fixedParamPerms argsPacker funNames newF e`: the calls to the functions replaced by
/// calls of `newF` on their varying arguments packed (`transform` with `skipConstInApp`; an error
/// when `newF`'s type is not a function type).
pub fn pack_calls(
    m: &mut MetaM<'_>,
    fixed_param_perms: &FixedParamPerms,
    args_packer: &ArgsPacker,
    fun_names: &LArray<Name>,
    new_f: &Expr,
    e: &Expr,
) -> Res<Expr> {
    use crate::meta::transform::Step;
    use lean_types::lean::expr::ExprView;
    let f_type = crate::meta::infer_type::exports::infer_type_imp(m, new_f.clone())?;
    let ExprView::ForallE {
        binder_type: domain,
        ..
    } = f_type.view()
    else {
        let msg = crate::m!("Not a forall: ", of_expr(new_f), " : ", of_expr(&f_type));
        return crate::meta::imports::throw_error_meta(m, msg);
    };
    let domain = domain.clone();
    let mut pre = crate::meta::transform::meta_continue;
    let mut post = |m: &mut MetaM<'_>, e: &Expr| -> Res<Step> {
        let f = crate::data::vocab::expr::get_app_fn(e);
        let ExprView::Const { decl_name, .. } = f.view() else {
            return Ok(Step::Done(e.clone()));
        };
        let Some(fidx) = fun_names
            .iter()
            .position(|n| lean_types::externs::init::prelude::name_beq(n, decl_name))
        else {
            return Ok(Step::Done(e.clone()));
        };
        if fidx >= fixed_param_perms.perms().len() {
            return crate::meta::imports::panic_meta(
                m,
                "Lean.Elab.WF.packCalls",
                "Lean.Elab.PreDefinition.WF.PackMutual",
                55,
                6,
                "assertion violation: fidx < fixedParamPerms.perms.size\n      ",
            );
        }
        let perm = perm_bang(fixed_param_perms, fidx);
        let arity = perm.len();
        let e2 = with_app_n(m, arity, e, |m, args| {
            let varying = crate::meta::fixed_params::perm_pick_varying_as(&perm, &args);
            let packed = crate::meta::args_packer::exports::pack(
                m,
                args_packer,
                domain.clone(),
                Nat::from_u64(fidx as u64),
                &varying,
            )?;
            Ok(crate::data::vocab::expr::mk_app(new_f.clone(), packed))
        })?;
        Ok(Step::Done(e2))
    };
    crate::meta::transform::transform(m, e, &mut pre, &mut post, false, true)
}

/// `packCalls` as an entry.
#[lean_obj::lean_export("Lean.Elab.WF.packCalls", boxed)]
pub fn entry_pack_calls(
    m: &mut MetaM<'_>,
    fixed_param_perms: FixedParamPerms,
    args_packer: ArgsPacker,
    fun_names: LArray<Name>,
    new_f: Expr,
    e: Expr,
) -> Res<Expr> {
    pack_calls(m, &fixed_param_perms, &args_packer, &fun_names, &new_f, &e)
}
