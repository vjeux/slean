//! Port of `registerEqnsInfo` from Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/Eqns.lean`
//! (Copyright (c) 2022 Microsoft Corporation, Apache 2.0): the equation information of a
//! well-founded definition recorded in `eqnInfoExt`, and `copyPrivateUnfoldTheorem`.

use crate::sym::elab::pre_definition::util::Res;
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::pre_definition::basic::{PreDefinition, PreDefinitionApi};
use lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms;
use lean_types::lean::elab::pre_definition::wf::eqns::{EqnInfo, EqnInfoApi};
use lean_types::lean::meta::args_packer::basic::ArgsPacker;
use lean_types::monad::MetaM;

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms argsPacker`.
pub fn register_eqns_info(
    m: &mut MetaM<'_>,
    pre_defs: &[PreDefinition],
    decl_name_non_rec: &Name,
    fpp: &FixedParamPerms,
    args_packer: &ArgsPacker,
) -> Res<()> {
    for p in pre_defs {
        crate::meta::eqns::exports::ensure_eqn_reserved_names_available(
            m.inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    if pre_defs.iter().all(|p| p.kind() as u8 == 2) {
        return Ok(());
    }
    let mut all_prop = true;
    for p in pre_defs {
        if !crate::meta::infer_type::is_prop(m, p.r#type())? {
            all_prop = false;
            break;
        }
    }
    if all_prop {
        return Ok(());
    }
    let decl_names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    let ext = crate::lean_globals::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT
        .get()
        .clone();
    let infos: Vec<(Name, EqnInfo)> = pre_defs
        .iter()
        .map(|p| {
            (
                p.decl_name().clone(),
                EqnInfo::mk(
                    p.decl_name().clone(),
                    p.level_params().clone(),
                    p.r#type().clone(),
                    p.value().clone(),
                    decl_names.clone(),
                    decl_name_non_rec.clone(),
                    args_packer.clone(),
                    fpp.clone(),
                ),
            )
        })
        .collect();
    crate::meta::imports::meta_modify_env(m, move |env| {
        infos.into_iter().fold(env, |env, (n, info)| {
            crate::core::rt::compat::map_ext_insert(ext.clone(), env, n, info, false)
        })
    });
    Ok(())
}

// ----- C entries (the compiled signatures' argument forms)

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms argsPacker`.
#[lean_obj::lean_export("Lean.Elab.WF.registerEqnsInfo", boxed)]
pub fn entry_register_eqns_info(
    m: &mut MetaM<'_>,
    pre_defs: LArray<PreDefinition>,
    decl_name_non_rec: Name,
    fpp: FixedParamPerms,
    args_packer: ArgsPacker,
) -> Res<()> {
    let p: Vec<PreDefinition> = pre_defs.iter().cloned().collect();
    register_eqns_info(m, &p, &decl_name_non_rec, &fpp, &args_packer)
}

lean_obj::import! {
    /// `copyPrivateUnfoldTheorem`'s realization (`_lam_0`): `addDecl decl forceExpose`.
    pap fn copy_unfold_realize_pap(decl: lean_obj::Obj, force_expose: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l___private_Lean_Elab_PreDefinition_WF_Eqns_0__Lean_Elab_WF_copyPrivateUnfoldTheorem___lam__0___boxed" / 7;
}

crate::name! {
    RESERVED_NAME_ACTION = "ReservedNameAction",
}

/// `copyPrivateUnfoldTheorem declName` (a `GetUnfoldEqnFn`): when `declName` comes from another
/// module whose private unfold theorem (`eq_def`) exists, that theorem aliased under this
/// module's unfold-theorem name for `declName` (realized: `realizeConst declName name do addDecl
/// …`), under a `ReservedNameAction` trace node.
pub fn copy_private_unfold_theorem(m: &mut MetaM<'_>, decl_name: Name) -> Res<Option<Name>> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_obj::Value as _;
    use lean_types::lean::declaration::{
        ConstantInfoView, ConstantValApi as _, Declaration, TheoremVal, TheoremValApi as _,
    };
    use lean_types::lean::expr::Expr;
    use lean_types::prelude::*;
    let dn = decl_name.clone();
    crate::core::rt::trace::with_trace_node(
        m,
        RESERVED_NAME_ACTION.get(),
        crate::core::rt::trace::default_trace_result,
        move |_, _| {
            Ok(crate::m!(
                "copyPrivateUnfoldTheorem running for ",
                crate::core::rt::message::of_name(&dn)
            ))
        },
        |m| {
            let env = m.inner().env();
            let name = crate::meta::eqns::mk_eq_like_name_for(&env, &decl_name, "eq_def");
            // `findModuleOf? declName`: the declaration must exist
            crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
            let env = m.inner().env();
            let Some(idx) = crate::env::environment::get_module_idx_for_q(&env, &decl_name)
                .get()
                .cloned()
            else {
                return Ok(None);
            };
            let names = crate::env::environment::all_imported_module_names(&env);
            let module = match idx.to_small().and_then(|i| names.get(i)) {
                Some(n) => n.clone(),
                None => lean_types::externs::init::prelude::panic_core(
                    &lean_types::init::prelude::Inhabited::from_obj(Name::anonymous().into_obj()),
                    lean_obj::LString::new("Error: index out of bounds"),
                ),
            };
            let unfold_name = crate::core::private_name::mk_private_name_core(
                module,
                Name::str(
                    crate::core::private_name::private_to_user_name(decl_name.clone()),
                    lean_obj::LString::new("eq_def"),
                ),
            );
            let found = crate::env::environment::find_q(env, unfold_name.clone(), false);
            let Some(ci) = found.get().cloned() else {
                return Ok(None);
            };
            let ConstantInfoView::ThmInfo { val: info } = ci.view() else {
                return Ok(None);
            };
            let cval = info.to_constant_val().clone();
            let lps = cval.level_params().clone();
            let us = lean_types::List::from_vec(
                lps.iter()
                    .map(|n| crate::data::vocab::level::mk_level_param(n.clone()))
                    .collect(),
            );
            let decl = Declaration::thm_decl(TheoremVal::mk(
                cval.with_name(name.clone()),
                Expr::r#const(unfold_name, us),
                lean_types::List::from_vec(vec![name.clone()]),
            ));
            crate::meta::realize::realize_const(
                m,
                decl_name.clone(),
                name.clone(),
                copy_unfold_realize_pap(decl.into_obj(), lean_obj::Obj::boxed(0)).into_obj(),
            )?;
            Ok(Some(name))
        },
        true,
        "",
    )
}

/// `copyPrivateUnfoldTheorem declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Eqns.0.Lean.Elab.WF.copyPrivateUnfoldTheorem",
    boxed
)]
pub fn entry_copy_private_unfold_theorem(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Name>> {
    use lean_types::OptionApi as _;
    Ok(lean_types::Option::from_option(
        copy_private_unfold_theorem(m, decl_name)?,
    ))
}

/// `copyPrivateUnfoldTheorem`'s realization (`_lam_0`): `addDecl decl forceExpose`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.PreDefinition.WF.Eqns.0.Lean.Elab.WF.copyPrivateUnfoldTheorem._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn copy_unfold_realize_l(
    m: &mut MetaM<'_>,
    decl: lean_obj::Obj,
    force_expose: u8,
) -> Res<lean_obj::Obj> {
    crate::env::add_decl::add_decl(
        m.inner_mut(),
        lean_types::lean::declaration::Declaration::from_obj(decl),
        force_expose != 0,
    )
}
