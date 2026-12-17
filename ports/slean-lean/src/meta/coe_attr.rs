//! Port of Lean v4.36.0's `src/Lean/Meta/CoeAttr.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: the coercion functions' delaboration data (`getCoeFnInfo?`,
//! `registerCoercion`). The extension and the `@[coe]` attribute stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreResult};
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{Nat, Obj};
use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
use lean_types::lean::meta::coe_attr::{CoeFnInfo, CoeFnInfoApi as _, CoeFnType};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
use slean_rt::containers::TreeMapExt as _;

type CoeMap = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, CoeFnInfo>;

/// `coeExt.getState env`.
fn coe_state(env: Environment) -> CoeMap {
    let ext: ScopedEnvExtension<Obj, Obj, CoeMap> = ScopedEnvExtension::from_obj(
        crate::lean_globals::lean::meta::coe_attr::COE_EXT
            .get()
            .clone(),
    );
    let inh = lean_types::init::prelude::Inhabited::mk(CoeMap::empty());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    crate::core::rt::compat::scoped_ext_get_state(&inh, &ext, env, &mode, false)
}

/// `getCoeFnInfo? fn`.
pub fn get_coe_fn_info_q(m: &CoreM<'_>, f: &Name) -> Option<CoeFnInfo> {
    let env = m.with_state(|s| lean_types::lean::core_m::StateApi::env(s).clone());
    coe_state(env)
        .get(slean_rt::containers::name::quick_cmp, f)
        .cloned()
}

/// `registerCoercion name info`.
pub fn register_coercion(
    m: &mut MetaM<'_>,
    name: &Name,
    info: Option<CoeFnInfo>,
) -> MetaResult<()> {
    let info = match info {
        Some(i) => i,
        None => {
            let c = crate::meta::diagnostics::mk_const_with_level_params(m, name)?;
            let fn_info = crate::meta::fun_info::get_fun_info(m, &c, None)?;
            let coercee = fn_info
                .param_info()
                .iter()
                .position(|p| p.binder_info() == BinderInfo::Default);
            let Some(coercee) = coercee else {
                let msg = crate::m!(
                    crate::core::rt::message::of_name(name),
                    " has no explicit arguments"
                );
                return crate::meta::imports::throw_error_meta(m, msg);
            };
            CoeFnInfo::mk(Nat::small(coercee + 1), Nat::small(coercee), CoeFnType::Coe)
        }
    };
    let entry = lean_types::Prod::new(name.clone(), info);
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::scoped_env_extension::add_entry(
            ScopedEnvExtension::<Obj, Obj, Obj>::from_obj(
                crate::lean_globals::lean::meta::coe_attr::COE_EXT
                    .get()
                    .clone(),
            ),
            env,
            entry.into_obj(),
        )
    });
    Ok(())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getCoeFnInfo?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_coe_fn_info_q(
        m: &mut CoreM<'_>,
        f: &Name,
    ) -> CoreResult<lean_types::Option<CoeFnInfo>> {
        Ok(lean_types::Option::from_option(super::get_coe_fn_info_q(
            m, f,
        )))
    }
    #[lean_obj::lean_export("Lean.Meta.registerCoercion", boxed)]
    pub fn register_coercion(
        m: &mut MetaM<'_>,
        name: Name,
        info: lean_types::Option<CoeFnInfo>,
    ) -> MetaResult<()> {
        super::register_coercion(m, &name, info.get().cloned())
    }
}

#[allow(dead_code)]
fn _unused(m: &mut MetaM<'_>) -> Environment {
    m.env()
}
