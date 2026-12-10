//! Port of `registerEqnsInfo` from Lean v4.36.0's `src/Lean/Elab/PreDefinition/WF/Eqns.lean`
//! (Copyright (c) 2022 Microsoft Corporation, Apache 2.0): the equation information of a
//! well-founded definition recorded in `eqnInfoExt`. `copyPrivateUnfoldTheorem` stays compiled.

use crate::elab::pre_definition::util::Res;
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
        lean_calls::lean::meta::eqns::ensure_eqn_reserved_names_available(
            m.inner_mut(),
            p.decl_name().clone(),
        )?;
    }
    if pre_defs.iter().all(|p| p.kind() as u8 == 2) {
        return Ok(());
    }
    let mut all_prop = true;
    for p in pre_defs {
        if !slean_meta::infer_type::is_prop(m, p.r#type())? {
            all_prop = false;
            break;
        }
    }
    if all_prop {
        return Ok(());
    }
    let decl_names = LArray::from_vec(pre_defs.iter().map(|p| p.decl_name().clone()).collect());
    let ext = lean_calls::lean::elab::pre_definition::wf::eqns::EQN_INFO_EXT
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
    slean_meta::imports::meta_modify_env(m, move |env| {
        infos.into_iter().fold(env, |env, (n, info)| {
            lean_calls::lean::env_extension::insert(ext.clone(), env, n, info, false)
        })
    });
    Ok(())
}

// ----- C entries (the compiled signatures' argument forms)

/// `registerEqnsInfo preDefs declNameNonRec fixedParamPerms argsPacker`.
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
